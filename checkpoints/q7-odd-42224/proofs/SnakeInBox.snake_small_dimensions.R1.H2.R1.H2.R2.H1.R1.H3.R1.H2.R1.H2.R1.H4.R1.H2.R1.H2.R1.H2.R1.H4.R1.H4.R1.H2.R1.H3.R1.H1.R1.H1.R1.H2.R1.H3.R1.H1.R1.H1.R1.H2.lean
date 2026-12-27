import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2172414 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132506789404841) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 990879889489035404) (lf 15436144742) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16040452267) (lf 16107044943) (lf 16040452267) (lf 16040452267)) (lf 1695943)) (node (node (lf 1630343) (lf 62129386946608) (lf 1630343) (lf 1630343)) (node (lf 123708011454621) (lf 16107405424) (lf 123708011454621) (lf 123708011454621)) (node (lf 12282282134) (lf 16107110512) (lf 12282282134) (lf 12282282134)) (lf 123709622509769)) (node (node (lf 11879456905) (lf 3211535) (lf 11879456905) (lf 11879456905)) (node (lf 30239321546787) (lf 12214796342) (lf 30239321546787) (lf 30239321546787)) (lf 565315) (lf 6510215200)) (node (node (lf 118208171548823) (lf 11274616839) (lf 118208171548823) (lf 118208171548823)) (node (lf 792726454291169416) (lf 15436611686) (lf 792726454291169416) (lf 792726454291169416)) (lf 1646665) (lf 1908841))) (node (node (node (lf 1335443) (lf 16040943787) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 92369177608216) (lf 10671579287) (lf 10671579287)) (node (lf 106114751783081) (lf 15033172052) (lf 106114751783081) (lf 106114751783081)) (lf 62128917192777)) (node (node (lf 79791760605864921497911300) (lf 17181958382) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11476967587) (lf 11274838056) (lf 11476967587) (lf 11476967587)) (lf 66524279136281) (lf 123159866572952)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (node (lf 96218610196643) (lf 1523796) (lf 96218610196643) (lf 96218610196643)) (lf 5167980613) (lf 852036)) (node (node (lf 252219172996694036) (lf 1572871) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 1044931881915957384) (lf 15033172035) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 8560262142083443769480) (lf 7047274537))) (node (node (node (lf 1105927) (lf 132507192058031) (lf 1105927) (lf 1105927)) (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (node (lf 132504104607913) (lf 123159664394326) (lf 132504104607913) (lf 132504104607913)) (lf 696340)) (node (node (lf 86321394720901) (lf 141304358904001) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751766563) (lf 131952670539816) (lf 2751766563) (lf 2751766563)) (lf 12550750362) (lf 123160135155916)) (node (node (lf 10537345173) (lf 3195211) (lf 10537345173) (lf 10537345173)) (node (lf 127005875314855) (lf 1523832) (lf 127005875314855) (lf 127005875314855)) (lf 97926090784102505085681668) (lf 1892455)) (node (node (lf 972865490711134356) (lf 13422878792) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1053944579064422562) (lf 2080963) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1925339) (lf 7584161833))) (node (node (node (lf 581639) (lf 8855513644349823500462) (lf 581639) (lf 581639)) (node (lf 123708011454623) (lf 1597596) (lf 123708011454623) (lf 123708011454623)) (node (lf 1343636) (lf 17047486560) (lf 1343636) (lf 1343636)) (lf 6308945942)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 303109) (lf 13893025846) (lf 303109) (lf 303109)) (lf 17181450416) (lf 8265145767599913156766)) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (node (lf 3837174991453258285064) (lf 13423345736) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 1106004) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243495) (lf 688207) (lf 4228243495) (lf 4228243495)) (lf 663631) (lf 66528037642281)))) (node (node (node (node (lf 1106053) (lf 128108608430249) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 16107233392) (lf 1302559) (lf 1302559)) (node (lf 1450033) (lf 983119) (lf 1450033) (lf 1450033)) (lf 1827023)) (node (node (lf 1122313) (lf 9445818464107210014928) (lf 1122313) (lf 1122313)) (node (lf 123705863905425) (lf 1278072) (lf 123705863905425) (lf 123705863905425)) (node (lf 1499302) (lf 17047617648) (lf 1499302) (lf 1499302)) (lf 123709622509721)) (node (node (lf 14295127719955) (lf 3244303) (lf 14295127719955) (lf 14295127719955)) (node (lf 30239724216359) (lf 17047142454) (lf 30239724216359) (lf 30239724216359)) (lf 581699) (lf 141302345490649)) (node (node (lf 118209782145171) (lf 11275395112) (lf 118209782145171) (lf 118209782145171)) (node (lf 1044931881915957412) (lf 16107700336) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 40136939708425) (lf 7584161895))) (node (node (node (lf 873787397950718084) (lf 62129856897071) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966579355) (lf 12886147096) (lf 14966579355) (lf 14966579355)) (node (lf 132503030849705) (lf 15435874388) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192721)) (node (node (lf 92919001391241) (lf 17181958366) (lf 92919001391241) (lf 92919001391241)) (node (lf 11476983971) (lf 11274977320) (lf 11476983971) (lf 11476983971)) (lf 66524279021593) (lf 14967070875)) (node (node (lf 46730922074117) (lf 3227973) (lf 46730922074117) (lf 46730922074117)) (node (lf 100616656707747) (lf 15033909344) (lf 100616656707747) (lf 100616656707747)) (lf 5704851525) (lf 852004)) (node (node (lf 252215324504653832) (lf 1572999) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 1044931881915941000) (lf 15033983072) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 181424653697090) (lf 66527500754985))) (node (node (node (lf 73735) (lf 140203907735727) (lf 73735) (lf 73735)) (node (lf 53328528744465) (lf 10201530392) (lf 53328528744465) (lf 53328528744465)) (node (lf 132503030800529) (lf 14362280022) (lf 132503030800529) (lf 132503030800529)) (lf 5704810516)) (node (node (lf 9961593105864873607174) (lf 141304358772929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 303139) (lf 11275272232) (lf 303139) (lf 303139)) (lf 12550750362) (lf 1826911)) (node (node (lf 10268876933) (lf 3244363) (lf 10268876933) (lf 10268876933)) (node (lf 127005875298467) (lf 2080954) (lf 127005875298467) (lf 127005875298467)) (lf 112163609419970) (lf 60480119693382)) (node (node (lf 972861642219094152) (lf 1105999) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 401445) (lf 13422420040) (lf 401445) (lf 401445)) (lf 1053962173398220994) (lf 8121032777))) (node (node (node (lf 1122439) (lf 62129789796432) (lf 1122439) (lf 1122439)) (node (lf 106113677893785) (lf 1278036) (lf 106113677893785) (lf 106113677893785)) (node (lf 34088619008038) (lf 131956831289446) (lf 34088619008038) (lf 34088619008038)) (lf 5839044630)) (node (node (lf 1433735) (lf 3178761) (lf 1433735) (lf 1433735)) (node (lf 11342749859) (lf 12214501430) (lf 11342749859) (lf 11342749859)) (lf 17181450400) (lf 1843297)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (node (lf 3837174995301750325256) (lf 1572948) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (node (lf 7449468967) (lf 1695828) (lf 7449468967) (lf 7449468967)) (lf 647239) (lf 62129453998121)))) (node (node (node (node (lf 1204359) (lf 132506789159081) (lf 1204359) (lf 1204359)) (node (lf 6375858207) (lf 1106040) (lf 6375858207) (lf 6375858207)) (node (lf 7583703081) (lf 2080847) (lf 7583703081) (lf 7583703081)) (lf 1958095)) (node (node (lf 22541666230281) (lf 9445818464106941382832) (lf 22541666230281) (lf 22541666230281)) (node (lf 123708011454609) (lf 2080924) (lf 123708011454609) (lf 123708011454609)) (node (lf 1499286) (lf 2080888) (lf 1499286) (lf 1499286)) (lf 123709622395033)) (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 56628540153895) (lf 1573050) (lf 56628540153895) (lf 56628540153895)) (lf 1614019) (lf 9445746397716005126304)) (node (node (lf 7895918115861830975622) (lf 12214919222) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8560081976655523119240) (lf 1572984) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 468418346611163204) (lf 8121032807))) (node (node (node (lf 4630585349) (lf 132507192090855) (lf 4630585349) (lf 4630585349)) (node (lf 14966579351) (lf 13087473688) (lf 14966579351) (lf 14966579351)) (node (lf 132504104607919) (lf 983124) (lf 132504104607919) (lf 132504104607919)) (lf 132506252353737)) (node (node (lf 110512261177481) (lf 17114710238) (lf 110512261177481) (lf 110512261177481)) (node (lf 93469629776035) (lf 123156577386536) (lf 93469629776035) (lf 93469629776035)) (lf 1532074) (lf 123709890977949)) (node (node (lf 10268876947) (lf 3211591) (lf 10268876947) (lf 10268876947)) (node (lf 127004935774371) (lf 15436562534) (lf 127004935774371) (lf 127004935774371)) (lf 5704884293) (lf 6979878948)) (node (node (lf 252219172996694024) (lf 1105987) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 102816082649251) (lf 15436636262) (lf 102816082649251) (lf 102816082649251)) (lf 1925325) (lf 8121098345))) (node (node (node (lf 188423) (lf 140203773485287) (lf 188423) (lf 188423)) (node (lf 106113677910173) (lf 12215091254) (lf 106113677910173) (lf 106113677910173)) (node (lf 132504104607889) (lf 131956428636256) (lf 132504104607889) (lf 132504104607889)) (lf 1761367)) (node (node (lf 1187975) (lf 141303419248833) (lf 1187975) (lf 1187975)) (node (lf 335909) (lf 17047027752) (lf 335909) (lf 335909)) (lf 174826577051678) (lf 140202833862871)) (node (node (lf 10537312389) (lf 3285391) (lf 10537312389) (lf 10537312389)) (node (lf 6715398561535624495238) (lf 1572931) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 112163408068740) (lf 60480119693350)) (node (node (lf 972865490711117960) (lf 1695879) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228259887) (lf 123158724870216) (lf 4228259887) (lf 4228259887)) (lf 5436448837) (lf 8121032745))) (node (node (node (lf 1237127) (lf 62129789796400) (lf 1237127) (lf 1237127)) (node (lf 123705863938201) (lf 15033663584) (lf 123705863938201) (lf 123705863938201)) (node (lf 34088619008022) (lf 15436021862) (lf 34088619008022) (lf 34088619008022)) (lf 118761685827734)) (node (node (lf 1433759) (lf 3211529) (lf 1433759) (lf 1433759)) (node (lf 11342749829) (lf 123157516910646) (lf 11342749829) (lf 11342749829)) (lf 140750441808032) (lf 6510329936)) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (node (lf 3837174995301750308872) (lf 14362869846) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7896134315035445444742) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11879702699) (lf 14362001487) (lf 11879702699) (lf 11879702699)) (lf 778319) (lf 66527500509225)))) (node (node (node (node (lf 1335431) (lf 131957033582792) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 2080903) (lf 10805829783) (lf 10805829783)) (node (lf 7583703057) (lf 2080975) (lf 7583703057) (lf 7583703057)) (lf 62128917192781)) (node (node (lf 40134926082057) (lf 141304358887647) (lf 40134926082057) (lf 40134926082057)) (node (lf 1335331) (lf 12886278184) (lf 1335331) (lf 1335331)) (lf 31339772715033) (lf 123159866687640)) (node (node (lf 1220629) (lf 3277119) (lf 1220629) (lf 1220629)) (node (lf 56628540203047) (lf 1695930) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 9445746397715736690848)) (node (node (lf 18143619768329) (lf 1523847) (lf 18143619768329) (lf 18143619768329)) (node (lf 1044928033423917192) (lf 1597524) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8560262142083443769540) (lf 7047274569))) (node (node (node (lf 13221568645) (lf 140203907735783) (lf 13221568645) (lf 13221568645)) (node (lf 1318945) (lf 10201235480) (lf 1318945) (lf 1318945)) (node (lf 106114751733905) (lf 2080852) (lf 106114751733905) (lf 106114751733905)) (lf 696388)) (node (node (lf 110512261243017) (lf 141304358904033) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351717) (lf 126455112319016) (lf 1351717) (lf 1351717)) (lf 1532058) (lf 123709890863261)) (node (node (lf 10537312403) (lf 3227975) (lf 10537312403) (lf 10537312403)) (node (lf 100617059377319) (lf 16107651184) (lf 100617059377319) (lf 100617059377319)) (lf 5704818693) (lf 6979878948)) (node (node (lf 720660063086346376) (lf 1597575) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 128654538793122) (lf 1597560) (lf 128654538793122) (lf 128654538793122)) (lf 1925315) (lf 7584161865))) (node (node (node (lf 319495) (lf 140203773452463) (lf 319495) (lf 319495)) (node (lf 123705863954585) (lf 1573020) (lf 123705863954585) (lf 123705863954585)) (node (lf 1080961229026295952) (lf 15033368672) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6308945990)) (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 2751766533) (lf 12886392886) (lf 2751766533) (lf 2751766533)) (lf 12953452704) (lf 140202833862815)) (node (node (lf 30238247673875) (lf 3252619) (lf 30238247673875) (lf 30238247673875)) (node (lf 1384489) (lf 1597632) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 57181517430822)) (node (node (lf 1269787) (lf 688135) (lf 1269787) (lf 1269787)) (node (lf 7449485359) (lf 13422755912) (lf 7449485359) (lf 7449485359)) (lf 15906480325) (lf 66528037642313))) (node (node (node (lf 1368199) (lf 508967238012370992) (lf 1368199) (lf 1368199)) (node (lf 106113677893777) (lf 15436316774) (lf 106113677893777) (lf 106113677893777)) (node (lf 30790016876566) (lf 17047535718) (lf 30790016876566) (lf 30790016876566)) (lf 122060220711062)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (lf 140750441808032) (lf 6510329888)) (node (node (lf 100615582834835) (lf 1278087) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318121808009) (lf 15033958496) (lf 97318121808009) (lf 97318121808009)) (lf 8486466157489704943750) (lf 127558852591782)) (node (node (lf 88521223397525) (lf 15033491552) (lf 88521223397525) (lf 88521223397525)) (node (lf 11745452199) (lf 15033172047) (lf 11745452199) (lf 11745452199)) (lf 909391) (lf 132506789404873)))))
set_option maxRecDepth 524288 in
private def p2172414 : Prog := (q (q (ReplayFast.packedGroup 6 0x460ef804a8017083c025400783a2043a002c1d1040d000e01d8039006a022c008827b0016001c001801d000a09ac0c080a1033e060c0e1813a8023001c001800504ae07bc02e8007000600140c08011003206640d9800b0142008400f81e10036098c02b81eb03f205741408283041a077202bc26303fa07e402d82828037007c00d81e101d20444042400b800e0014001800b030200440038003000a095a008c09b00360074028806e8017001c00180050016004405e827b0042007412a81be802301cc0d4800700320304033805d00ae000c002800b04d60244049812904da09cc128801104c607d406180b70162079c08d801501ea036a061c05d04da09cc06c80b704dd004600f801b002203840748203057e012a008c01b003e040c088828303da004407380af0395004613680110406037402540c1800e006402e8129023a047c0038003000a002c00c809104e6024c00880f9026902f60398195034d01ce039818304f501ce0038073003201740cc81b3000e000c0028173007600e401a820904cd01a6118822a80b304a402c809100d101ce0038005000609440f18072810b07b4141405d8242099202dc2350389012e170804b0232011c0c8830a8097012c05e80bb049e0a7c10f82cc8097017402d804b050204e408681f1053d017615780b50362072a02dc231063d012e09b831d053e0a04166812f00f20424157803383ea0ca2012c05b0336066408f82530182031406180850066050c012804b0499013602e804d00dd01ce00e8072833f00840cf827a82bb06bc0d6815c841308dc0964101825a04041164153841204040a9422582f6065e0cb82fc81db08ec159407d845a03b403e41d78412044a0e7c20504490066002800304b9005e00c801703ad03fe0f981ce804f04ac0134033803200ca06ac0ff01a9014e0298118858705040e442bf815e06e20fbc1f705f50a1e03082b284f307ec08c427184e20a8a039c01b00e5017e02f812484b702ec05e800a80eb02ec05e825680e302ec05e8250806705ec0194053809a014c12d4061817602f412d402b80e201d4030802b007d0676090827883070074010819c8213060c08441558306055213cc183050d03ae0c180ea83e3060c13c410b8306042a098c183026104f60c1813c807f060c01f418583e2072a0c1c183060d035605580d48307060c0c2822c839f052c0e742bb80ae047a15cc2b103ea0c82124c051023107a608c81e3808e06420d8c1b103d207c418d41b18562078c157416d82da06c2024c0490321020615d82c101020afc0f7c3330321064e02383308103099415c8081058504560a58192810308c409c813b012a0452018c09f006202020c5c1ef05f5010e024804281bb03740c5412782fe08e208dc1270235079e00b8248828f079c17d410f8042051a016c10f005905660108158853304bc0228124851b079c0eb4065826601160228064850f049409180cf02aa043c01f8089025d09d605d80bd02e508de11b822c82ab09e409b40eb824604fc067827881c7078c0e5402d805a03aa032c08900c9003e00781548083038c02080e681cb083c13a40bf817e039213cc09f04f109fe08880e284f3025401f4275846208a2124c0c301820c9a025c06b0003012402580008487031c00a411381fe044a10fc07b025d044e05580ee8217044c085420b82a2090c11e418b844208740c581870415073617a815b062102de0a780b7039901b6048805900d907ee14e804f00aa002a0dec17902fa06f208dc11b04de04720e2c18d038903760bc817f043d00ce01982490285009e01381fb01b9010e02b804284e30154027825a84df030c060801484bf07d41564131807e01e4098413d846204f2005c27f0015097612e828c84b70a1414c425784d609c2128c27904a1093e140825a8303097c12b4173850e093a0aec27502e5051e0c0814682b306040ae414382f6050c0ac417384de05ca005c2eb00150a36146800a85330bbc005427185ae002a12dc2ed0015095e14c800a849f0bc4005424984ae093a000c25b0001090e12d82488067090c0194015802a0cb211dc1e90651004e009823a8433081419a41b983ca072a0a8c14102a100a6009802882b300640ac4065803a01920a9c1850431035600f80d4828b05140a9415f830606e20a3c14702bd05760a3815c846f040419b419980b60662000c2370001018e03181248243007400f812084cf0b1c1334245805e01d209ec13d0656045209ac135048a00ca0aac14502a907f613181fd04e104260878108836305c40d8426784ce00fa19bc20901dd0cd6089802d01d1092e12b824a8667011c0e58331815e04620edc20f03b50cbe0678122865b016402b832685f7052c0e442558366067a129c05b02390906120803281a30344091416b84a605aa123c0cb024503c607f80ab01e109161228255048d0b9e10681da8217042c01f425982b6076a08ac115021a00fa0d5c18b044103b609781ab0459027604d809d05bd02b606480ed01590426084803e84a30b9c005408b84f20bec01f407d811601f2105c20b047f00cc0b5824104b6094211dc033005208fc12c823a865701e40974329816a072a193c001006608dc12d8240847300040b5823904ae094a0b7c0a901de05bc00541d580b6066a063c0c70416075215fc1ed057d) (ReplayFast.packedGroup 6 0x4bc03c803f01b2027a002c06503ca07240018019018e029c00080250106024403680d9001e008c0b08163000a02fc146402581520472000c1e503160002009c02501da004c00c4025857e0172009c0d7013602dc032808f00b9000606380a70026000411e8025005201b2009c05900250066044802700560b9401782db05160b1400c82b70532018c1238075009e046200cc2d504d2028416c8009040a079401d80190096044c096402f811201441628119011a01d2013c2e500fa0b6a00fc05102320234030401b831207b40e081c901260244033400f8382006c0e4400783da0262001c0270006001c007804301460b12007c2990589001e04482e505b6001c018807d0055002602f80490392072c0a780b3001d001e001828b056e011c16e819903660212001c2db011200f416d82e50112000c023807d05c6015c0178007001200e404e400385b60b6402a82e30112000c0ac8147003e01ba001c05100d60b6c16c805505c6022403b8095000500f6018802b00aa0b6403580510181002601e8008808f010c042402d816a0612004c0470011009e013802d0275027e04f8136807f04bc03c803e8147021c09681d70245006e0ba801a80bb014408c400b8016016c05140398072017410c803e80cf0524033405583ee0b9200cc00b0031013e02a804f04ad00ee0ab803b03aa0b7204ec0c5039d025604e80a280d30254034405580aa01a203fc07f00d1027e04f80688137026c034404f809e01a2028c05100d101e603c806880f701ec034408584560212051c2290109011e0238084805b00b404240218042021201ac0350109027610980848017002c042405b8462021200dc1410035002602d8008801b0034055409980560ae204bc287023100c601880848087010c042408f815e038a046c21f00d101be037808481130b9401982a6810f08b4042406b813a01a2009c01300d5021605d82b500660c92013c02700d30a6c0f7806903da0a8a03ec1ed03dd01a614b8069054202141524069817a0a8a032c2b100570a84191806505c600ac1674065811e0b8c0668027037e06cc08082ce80bf05340c74053844203dc10d400980ae025c004404d820e06aa01bc0370581011606c80df009900de19282b30246033c172808900be00dc0318045044e0b44069807d025d011606882a2806f01a402f803705ca0acc09280890246033c0468053008a0294097817101e20192034c2e50566022409180cf024a00fc043813680bf0b94034805f0566048c06580b100ca018c14382710231019602982d100ca0492046c02d013204fa044c2e500be0acc19280d9022204940468089016204cc168405f81160aca017c205005d014e02f82870566091c029402f805e016c05640978146025c01f40c180b60912040c081052902ee05d830e817b06e40c9819081770a9416981e9043e09d205bc111026d02860f982fa81330264050803e815b015c0b4401b82a2092c00d40ab841600a2007c00f047102a60078134814f003c1214067801e08fa012c00f0481006e007816a802b003c00a4013801e004a008c1110271003e00780110605003e18180a906060be40bd8179001e0094179400f816e02b40de800f0036029c179400f82fa05ec0558145001e02ec0338196817705f40bd81690076065a055c0ab02ee088c0058304816f06f402b40ad814e0bcc0de8057003605f4112803b00ce059a053c303014e0be2055c303037a02ac054c0a9060102ae01883048023079400840a982fe05e40f6821a814f05ec0bc802583e60092052c1bb02bd00260e380088147028c00440a1814a002204bc0970011026604c800880ef068c00440678342002202dc1a50011015e0c68008808f06dc0044043836a0022018c22f001100b61198008804f0284004402582960592008c17b02fe074a004c2df059600b402180090022015c0fd40118012009c06a812c8013009c09182bd062e0ab4016803105220c2400482e904fa02dc01282f500ce006c0084027805a010c004802703f500b602180470612002418b805b03ca0b2c08a81cb053a07ec17a80af040a00b413f80ab0192030a02dc23b0559010e0048043010a0c62021c317066206e2012c12b016e0092013c0bb00b6007c13f400980120b2c14e80af062e087c12d825f0395002613c83150012010c17a8027055a096c1848119008e0452013c31700620a4408280b5004d010e02180a9025a0b2a021c31500860ab418b81f90651010e18b831503da0a74056801d014e0c5c018829105fe0ba413e81b9017203cc11082cb05be07240ba8309025e067403b8043047102b614e82cb05be00b409780ad00f200fa021c043057902c6058822c80630c64165829d05be02741248051018204b410f813701fa02a4077825b017a045c0b680308033007c00c40db81e60872015c137025e01e406c4003800600aa06cc0030211034e001815481a3000c07540cd800607c2062c0030215030e00181308183000c09e403f800600fa05ec00302dd02de05a80fe8007000c14240b183a2054a025c2e70095022e068804a810b0394025407384b2012a037c1db0095019e0e6804a80bb0764025405b819a012a02bc0d3009500ee0ad804a807308440254035842e012a010c2150095007e100804a803b080c025401b83fe012a00cc1dd0095)) (q (ReplayFast.packedGroup 3 0x62c17b801d0026021c0d9807303320c4a009c2b300ca0c340c582f7003a00d401082d1025a0234089803f00c20102006c2b3003e0b42004c00100150016004804d000a072c05980b901e608840c3800d01f60aec093400d8442061c00a802500da00340e4400581b6072a000c23b0006009c00c8013005201940f281b9015e02cc05c804d00020014007c1ef055500160f78081001e0b22000c1e50006019401582c3002e04a40008005055500ae0f7828e8053016c0f280230552098414480090555009e00c823b05660b44097807900f6036404b807f026d008e09c80d900d204ea008c01900b60044159400f865e) (ReplayFast.packedGroup 2 0x1802d0001000e00180330001000e00283208003003400c80010006002c003800e800b002400c400380320004045800d0006008c02d8065000e004404081ef005604a41618277000a0624029801a8023003402e80190046016c00381ef013601c40228136801b0044000800d05260acc0328037061a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172414 : (runProg 5 (evenMask 217) (s2172414,get4 s2172414 0) p2172414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h44 h46 h50 h59 h62 h64 h90 h92 h94 h95 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u50 (R u22 Z2771 22) 50) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3179 u46 46) u54 54) u58 58) 62) u64 64) u190 190)
  have u30 := (R (R (R u62 (R (R (R Z3184 u46 46) u54 54) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u29 := (R u62 (R u30 (R u22 Z1509 22) 30) 62)
  have u32 := (R u62 (R u30 (R u22 Z1515 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1520 22) 30) 62)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have good : Claims4 f s2172414 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2680,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z704 u94 94),Z3930,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u71 Z1171 71),Z4124,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 (R u71 Z1997 71) 101)⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z2885 u54 54) u64 64) u184 184),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z800,(R Z3976 u14 14),Z800,Z800⟩,⟨(R (R (R Z1388 u89 89) u92 92) u95 95),(R Z4162 u124 124),(R (R (R Z1388 u89 89) u92 92) u95 95),(R (R (R Z1388 u89 89) u92 92) u95 95)⟩,Z2254⟩,⟨⟨(R u71 Z366 71),Z3384,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z919,(R Z4047 u124 124),Z919,Z919⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z526,Z3899,Z526,Z526⟩,⟨(R Z1017 u92 92),(R Z4074 u32 32),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1818,Z2647⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z2742 101),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z3940,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1213,(R Z4133 u106 106),Z1213,Z1213⟩,Z2028⟩,⟨⟨Z164,(R (R (R Z3259 u95 95) u123 123) u125 125),Z164,Z164⟩,⟨(R u65 Z843 65),Z3985,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1404,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z444,Z3633,Z444,Z444⟩,⟨Z944,(R (R Z4056 u29 29) u106 106),Z944,Z944⟩,(R u50 Z1724 50),(R (R (R (R u50 (R Z2562 u49 49) 50) u54 54) u58 58) u178 178)⟩,⟨⟨(R (R Z569 u44 44) u140 140),(R Z3909 u32 32),(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,⟨(R Z1021 u92 92),Z4089,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1869,(R u50 Z2651 50)⟩⟩,⟨⟨⟨Z88,Z2839,Z88,Z88⟩,⟨Z765,Z3953,Z765,Z765⟩,⟨Z1226,Z4140,Z1226,Z1226⟩,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨Z284,Z3299,Z284,Z284⟩,⟨(R u50 Z868 50),Z3995,(R u50 Z868 50),(R u50 Z868 50)⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨(R u90 Z478 90),Z3663,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z952,(R (R Z4062 u29 29) u124 124),Z952,Z952⟩,Z1734,Z2594⟩,⟨⟨(R Z595 u92 92),Z3916,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1075 u69 69),(R Z4102 u63 63),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1901 101),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2855,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z794,(R Z3967 u14 14),Z794,Z794⟩,⟨(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),(R Z4152 u63 63),(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94)⟩,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z327 71),Z3321,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u50 (R u22 Z883 22) 50),Z4040,(R u50 (R u22 Z883 22) 50),(R u50 (R u22 Z883 22) 50)⟩,(R (R (R Z1654 u92 92) u94 94) u95 95),Z2430⟩,⟨⟨Z499,Z3866,Z499,Z499⟩,⟨(R Z994 u148 148),(R Z4067 u32 32),(R Z994 u148 148),(R Z994 u148 148)⟩,Z1788,Z2639⟩,⟨⟨Z628,(R Z3922 u106 106),Z628,Z628⟩,⟨(R u7 Z1146 7),(R Z4114 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u37 (R u7 Z1962 7) 37),Z2665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z705,Z3932,Z705,Z705⟩,⟨Z1182,(R Z4126 u124 124),Z1182,Z1182⟩,(R u101 (R u71 Z1999 71) 101)⟩,⟨⟨Z141,Z2906,Z141,Z141⟩,⟨Z802,(R (R Z3977 u14 14) u124 124),Z802,Z802⟩,⟨(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R Z4164 u63 63),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123)⟩,Z2256⟩,⟨⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z3385,(R (R (R Z410 u25 25) u41 41) u137 137),(R (R (R Z410 u25 25) u41 41) u137 137)⟩,⟨Z922,(R Z4049 u63 63),Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),Z2467⟩,⟨⟨Z535,Z3900,Z535,Z535⟩,⟨(R Z1018 u92 92),(R Z4075 u32 32),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1822,(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z746 71),(R Z3945 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1215,(R Z4135 u106 106),Z1215,Z1215⟩,Z2031⟩,⟨⟨Z184,(R (R (R Z3260 u95 95) u123 123) u125 125),Z184,Z184⟩,⟨(R u65 Z849 65),(R Z3990 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1414,(R u101 Z2317 101)⟩,⟨⟨Z455,Z3635,Z455,Z455⟩,⟨Z945,(R Z4058 u29 29),Z945,Z945⟩,(R u50 Z1726 50),(R (R (R (R u50 (R Z2563 u49 49) 50) u54 54) u58 58) u178 178)⟩,⟨⟨(R (R Z570 u44 44) u140 140),(R Z3910 u32 32),(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,⟨(R Z1022 u92 92),Z4090,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z776,(R Z3957 u124 124),Z776,Z776⟩,⟨Z1227,(R Z4144 u124 124),Z1227,Z1227⟩,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3300,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u50 (R u22 Z871 22) 50),(R Z3996 u124 124),(R u50 (R u22 Z871 22) 50),(R u50 (R u22 Z871 22) 50)⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2382⟩,⟨⟨(R u90 Z480 90),Z3665,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z958,(R (R Z4064 u29 29) u63 63),Z958,Z958⟩,(R (R Z1759 u106 106) u114 114),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z596 u92 92),Z3919,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u30 (R u22 Z1087 22) 30),Z4103,(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,(R u101 (R Z1904 u69 69) 101),(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z2880 u54 54) u64 64) u184 184),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z796,(R (R Z3971 u14 14) u106 106),Z796,Z796⟩,⟨(R (R (R Z1363 u25 25) u59 59) u155 155),Z4158,(R (R (R Z1363 u25 25) u59 59) u155 155),(R (R (R Z1363 u25 25) u59 59) u155 155)⟩,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z328 71),Z3351,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z892 90),(R Z4041 u106 106),(R u90 Z892 90),(R u90 Z892 90)⟩,(R (R (R Z1655 u92 92) u94 94) u95 95),Z2435⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨(R Z995 u148 148),(R (R Z4070 u32 32) u106 106),(R Z995 u148 148),(R Z995 u148 148)⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z631,Z3924,Z631,Z631⟩,⟨(R u7 Z1148 7),(R Z4115 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u37 (R u7 Z1971 7) 37),Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z725 7),(R Z3934 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u22 Z1195 22),(R Z4130 u63 63),(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u101 (R u71 Z2000 71) 101)⟩,⟨⟨Z158,Z2910,Z158,Z158⟩,⟨Z804,(R (R Z3979 u14 14) u63 63),Z804,Z804⟩,⟨(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R (R Z4166 u63 63) u124 124),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123)⟩,Z2267⟩,⟨⟨(R u65 Z424 65),Z3386,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z926,(R (R Z4050 u29 29) u32 32),Z926,Z926⟩,(R u101 (R u65 Z1692 65) 101),Z2485⟩,⟨⟨Z541,Z3906,Z541,Z541⟩,⟨Z1019,(R (R Z4076 u32 32) u124 124),Z1019,Z1019⟩,(R (R Z1839 u44 44) u164 164),(R u50 Z2649 50)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z749 71),Z3947,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1217,(R (R Z4137 u106 106) u124 124),Z1217,Z1217⟩,Z2054⟩,⟨⟨Z186,(R (R (R Z3263 u95 95) u123 123) u125 125),Z186,Z186⟩,⟨(R (R Z859 u89 89) u113 113),Z3992,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2359⟩,⟨⟨(R u90 Z469 90),Z3644,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z947,(R Z4060 u29 29),Z947,Z947⟩,(R u50 Z1729 50),(R (R (R u50 (R Z2565 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z3913,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,⟨Z1060,Z4094,Z1060,Z1060⟩,(R u101 Z1892 101),(R u50 Z2658 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2843,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z787,(R Z3963 u14 14),Z787,Z787⟩,⟨Z1228,Z4149,Z1228,Z1228⟩,Z2170⟩,⟨⟨(R u71 Z319 71),Z3310,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u50 (R u22 Z877 22) 50),(R Z3998 u63 63),(R u50 (R u22 Z877 22) 50),(R u50 (R u22 Z877 22) 50)⟩,(R (R (R Z1577 u29 29) u32 32) u63 63),Z2414⟩,⟨⟨(R u90 Z483 90),Z3823,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z964,(R Z4065 u32 32),Z964,Z964⟩,(R (R Z1763 u106 106) u114 114),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z598 u92 92),Z3920,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u7 Z1137 7),Z4107,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 Z1906 37),(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z2881 u54 54) u64 64) u184 184),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z797,(R Z3973 u14 14),Z797,Z797⟩,⟨(R (R (R Z1364 u25 25) u59 59) u155 155),(R Z4159 u124 124),(R (R (R Z1364 u25 25) u59 59) u155 155),(R (R (R Z1364 u25 25) u59 59) u155 155)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u71 Z330 71),Z3352,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z904 90),Z4043,(R u90 Z904 90),(R u90 Z904 90)⟩,(R (R Z1656 u94 94) u95 95),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z520,Z3896,Z520,Z520⟩,⟨(R Z996 u148 148),(R Z4071 u32 32),(R Z996 u148 148),(R Z996 u148 148)⟩,Z1813,(R Z2643 u113 113)⟩,⟨⟨(R Z647 u69 69),Z3925,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u71 Z1158 71),Z4116,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u37 (R u7 Z1973 7) 37),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2694 u114 114) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),(R Z3938 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u22 Z1198 22),(R Z4131 u63 63),(R u22 Z1198 22),(R u22 Z1198 22)⟩,Z2025⟩,⟨⟨Z161,Z3245,Z161,Z161⟩,⟨Z811,(R Z3984 u32 32),Z811,Z811⟩,Z1402,(R (R Z2272 u106 106) u124 124)⟩,⟨⟨Z440,Z3610,Z440,Z440⟩,⟨Z935,(R Z4055 u29 29),Z935,Z935⟩,(R u101 (R u65 Z1698 65) 101),Z2486⟩,⟨⟨Z551,(R Z3908 u29 29),Z551,Z551⟩,⟨(R Z1020 u92 92),(R Z4086 u106 106),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1865,(R u50 Z2650 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z758,(R Z3951 u106 106),Z758,Z758⟩,⟨Z1225,(R (R Z4139 u63 63) u106 106),Z1225,Z1225⟩,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170)⟩,⟨⟨Z187,Z3298,Z187,Z187⟩,⟨Z864,Z3994,Z864,Z864⟩,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2370⟩,⟨⟨(R u90 Z472 90),Z3645,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z948,(R Z4061 u29 29),Z948,Z948⟩,(R u50 Z1732 50),(R (R (R (R u50 Z2567 50) u54 54) u58 58) u178 178)⟩,⟨⟨(R Z593 u92 92),Z3914,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z4098 u124 124),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,(R u101 Z1899 101),(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2850,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z791,(R (R Z3965 u14 14) u32 32),Z791,Z791⟩,⟨(R Z1231 u86 86),(R Z4150 u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z320 71),Z3319,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u50 Z880 50),(R Z4035 u32 32),(R u50 Z880 50),(R u50 Z880 50)⟩,(R (R (R Z1653 u92 92) u94 94) u95 95),Z2418⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z970,(R Z4066 u32 32),Z970,Z970⟩,Z1765,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z599,(R Z3921 u106 106),Z599,Z599⟩,⟨(R u7 Z1139 7),(R Z4111 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1937 101),Z2664⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2884 u64 64) u184 184),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z798,(R Z3975 u14 14),Z798,Z798⟩,⟨(R (R (R Z1365 u25 25) u59 59) u155 155),(R Z4161 u63 63),(R (R (R Z1365 u25 25) u59 59) u155 155),(R (R (R Z1365 u25 25) u59 59) u155 155)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3382,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z917,Z4046,Z917,Z917⟩,(R (R Z1657 u92 92) u95 95),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z522,(R Z3898 u14 14),Z522,Z522⟩,⟨Z1008,(R Z4072 u32 32),Z1008,Z1008⟩,Z1817,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z679,Z3926,Z679,Z679⟩,⟨(R u71 Z1167 71),Z4118,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 (R u7 Z1974 7) 37),Z2679⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2172414 ok2172414)
