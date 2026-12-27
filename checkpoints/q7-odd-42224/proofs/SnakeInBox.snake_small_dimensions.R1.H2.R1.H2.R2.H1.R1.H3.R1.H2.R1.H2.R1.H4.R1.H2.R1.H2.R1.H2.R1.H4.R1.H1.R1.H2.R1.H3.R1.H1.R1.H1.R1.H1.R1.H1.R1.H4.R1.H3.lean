import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1862843 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1925339) (lf 102265050841116) (lf 9518817198302440767492)) (node (lf 10478020867438799912972) (lf 1679517) (lf 105565599039546) (lf 10478020867438799912972)) (node (lf 12819226795) (lf 1941709) (lf 139653278580836) (lf 12819226795)) (node (lf 1116998272785121432) (lf 3424565) (lf 1116998272785121432) (lf 1116998272785121432))) (node (node (lf 40134926082057) (lf 14430134419) (lf 11274879016) (lf 40134926082057)) (node (lf 15235113123) (lf 15504007331) (lf 15033958464) (lf 15235113123)) (node (lf 11879686289) (lf 130857723101360) (lf 11879686289) (lf 11879686289)) (node (lf 35738221912093) (lf 3506533) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1812127763) (lf 48934106603593) (lf 116559775957036) (lf 1812127763)) (node (lf 56628540153895) (lf 1071984270166769830) (lf 14362001480) (lf 56628540153895)) (node (lf 169328817643556) (lf 2039929) (lf 169328817643556) (lf 169328817643556)) (node (lf 106115691405487) (lf 1597575) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 6715326495144419672198) (lf 1008925627905638552) (lf 125356405981236) (lf 6715326495144419672198)) (node (lf 102816082665643) (lf 15638241449) (lf 15034122324) (lf 102816082665643)) (node (lf 16711606453) (lf 3211535) (lf 16711606453) (lf 16711606453)) (node (lf 12953575613) (lf 100065759117336) (lf 12953575613) (lf 12953575613)))) (node (node (node (lf 1597573) (lf 15906513101) (lf 116558702215196) (lf 1597573)) (node (lf 12819095703) (lf 140202833862815) (lf 116560715481146) (lf 12819095703)) (node (lf 16040583343) (lf 15906676909) (lf 16040583343) (lf 16040583343)) (node (lf 855787295844221082) (lf 3359035) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 95118293082253) (lf 1531272257522401300) (lf 15033761832) (lf 95118293082253)) (node (lf 55528357437477) (lf 1603338648727093284) (lf 139650862661696) (lf 55528357437477)) (node (lf 7084346957107568115856) (lf 1728691) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12685107373) (lf 3449251) (lf 12685107373) (lf 12685107373))) (node (node (lf 14161240211) (lf 48933972287513) (lf 126455380754476) (lf 14161240211)) (node (lf 6715398561535624495238) (lf 57731273498665) (lf 17046683720) (lf 6715398561535624495238)) (node (lf 12685058213) (lf 2089087) (lf 12685058213) (lf 12685058213)) (node (lf 140200686117039) (lf 14228185172) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10330573011789929414664) (lf 14967070931) (lf 102266795671606) (lf 10330573011789929414664)) (node (lf 1053937981860438178) (lf 16040960235) (lf 139652204838996) (lf 1053937981860438178)) (node (lf 12282306713) (lf 3424537) (lf 12282306713) (lf 12282306713)) (node (lf 1859779) (lf 10201137176) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597587) (lf 1712335) (lf 136349911810076) (lf 1597587)) (node (lf 18144022470681) (lf 9371954918371161129118) (lf 126456320278586) (lf 18144022470681)) (node (lf 35737416605737) (lf 17114718439) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738222026805) (lf 3547567) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1433745) (lf 1761367) (lf 139649252048936) (lf 1433745)) (node (lf 95119098552483) (lf 1044961022799544484) (lf 1835203) (lf 95119098552483)) (node (lf 12148170899) (lf 991319) (lf 12148170899) (lf 12148170899)) (node (lf 12685058221) (lf 10201653272) (lf 12685058221) (lf 12685058221))) (node (node (lf 46732801187861) (lf 119311441764505) (lf 102266661453876) (lf 46732801187861)) (node (lf 10920940892388331929636) (lf 66527500509225) (lf 1835215) (lf 10920940892388331929636)) (node (lf 12819292327) (lf 17114579134) (lf 12819292327) (lf 12819292327)) (node (lf 140200551866543) (lf 15436144742) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 32437673631771) (lf 1794261) (lf 13893025846) (lf 32437673631771)) (node (lf 103915728511147) (lf 1071986469458690218) (lf 136353804124246) (lf 103915728511147)) (node (lf 16711688373) (lf 3522845) (lf 16711688373) (lf 16711688373)) (node (lf 954875284410613892) (lf 15033630744) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 188423) (lf 15101206673) (lf 100066832859176) (lf 188423)) (node (lf 11208532131) (lf 1013431976446263456) (lf 12885491776) (lf 11208532131)) (node (lf 11879702697) (lf 140203773452463) (lf 11879702697) (lf 11879702697)) (node (lf 33539064504349) (lf 3539285) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 927837191354318982) (lf 972895731106496662) (lf 105564659515436) (lf 927837191354318982)) (node (lf 125905424130181) (lf 131407143526567) (lf 16644595832) (lf 125905424130181)) (node (lf 12550824099) (lf 1040439) (lf 12550824099) (lf 12550824099)) (node (lf 35738356244535) (lf 12080701492) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 47832447000599) (lf 136904298930389) (lf 13893009460) (lf 47832447000599)) (node (lf 15637749927) (lf 16712016103) (lf 16644694136) (lf 15637749927)) (node (lf 855784546461073558) (lf 3482023) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7084410014100092207262) (lf 85772107743256) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 120409073885339) (lf 15101173917) (lf 125356540198966) (lf 120409073885339)) (node (lf 8707709974640019669132) (lf 15906726117) (lf 16644833400) (lf 8707709974640019669132)) (node (lf 16711688361) (lf 3522857) (lf 16711688361) (lf 16711688361)) (node (lf 1695949) (lf 139648178307096) (lf 1695949) (lf 1695949))))) (node (node (node (node (lf 1106053) (lf 1053962173398220994) (lf 105563585773596) (lf 1106053)) (node (lf 2080595991) (lf 1008926177527169180) (lf 13087752250) (lf 2080595991)) (node (lf 16040452267) (lf 1941677) (lf 136354877866086) (lf 16040452267)) (node (lf 1414164371881812010) (lf 3473717) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 84122371432581) (lf 8043744303020015894674) (lf 13892911144) (lf 84122371432581)) (node (lf 8338730055520019054755) (lf 15772442787) (lf 125357211287616) (lf 8338730055520019054755)) (node (lf 12953460905) (lf 130857454665904) (lf 12953460905) (lf 12953460905)) (node (lf 33538661785629) (lf 3539301) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 10134659219) (lf 48934106603545) (lf 117659287601196) (lf 10134659219)) (node (lf 127005338443943) (lf 1071983720075411622) (lf 1835080) (lf 127005338443943)) (node (lf 169328817643540) (lf 16712016089) (lf 169328817643540) (lf 169328817643540)) (node (lf 106115691405471) (lf 1105992) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 7895918115861830975622) (lf 1827035) (lf 126455917625396) (lf 7895918115861830975622)) (node (lf 102815948431523) (lf 136904835899561) (lf 125358553464916) (lf 102815948431523)) (node (lf 12953510057) (lf 3260687) (lf 12953510057) (lf 12953510057)) (node (lf 1614019) (lf 102264782405656) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1204359) (lf 1679557) (lf 117658213859356) (lf 1204359)) (node (lf 14966579351) (lf 140202699612375) (lf 117660227125306) (lf 14966579351)) (node (lf 1450033) (lf 15906480301) (lf 1450033) (lf 1450033)) (node (lf 846779546229620890) (lf 3408193) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 112711552966797) (lf 1531272257522401300) (lf 125355600674856) (lf 112711552966797)) (node (lf 55528894308389) (lf 128108474425541) (lf 1597512) (lf 55528894308389)) (node (lf 12282405043) (lf 15168323762) (lf 12282405043) (lf 12282405043)) (node (lf 12685107357) (lf 3219847) (lf 12685107357) (lf 12685107357))) (node (node (lf 29139004497941) (lf 66526426865689) (lf 136350985551916) (lf 29139004497941)) (node (lf 8486285992611741450374) (lf 57731273269289) (lf 14227767375) (lf 8486285992611741450374)) (node (lf 1499191) (lf 140203773386943) (lf 1499191) (lf 1499191)) (node (lf 105015911309487) (lf 14362402902) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 10330573015638421438472) (lf 14698569883) (lf 105565330604086) (lf 10330573015638421438472)) (node (lf 1417261) (lf 15906726059) (lf 15034138710) (lf 1417261)) (node (lf 16711606441) (lf 3490073) (lf 16711606441) (lf 16711606441)) (node (lf 1613893) (lf 13892780056) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597603) (lf 1695943) (lf 139648446742556) (lf 1597603)) (node (lf 35736342732825) (lf 15101321433) (lf 136351925076026) (lf 35736342732825)) (node (lf 35737416605713) (lf 17114718383) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738222026797) (lf 3375445) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1695889) (lf 122610110881991) (lf 98967589650476) (lf 1695889)) (node (lf 99517413499043) (lf 1062977070777794724) (lf 15302418532) (lf 99517413499043)) (node (lf 12550856883) (lf 991287) (lf 12550856883) (lf 12550856883)) (node (lf 12685058205) (lf 10470088732) (lf 12685058205) (lf 12685058205))) (node (node (lf 86321931657349) (lf 136904298930391) (lf 105565196386356) (lf 86321931657349)) (node (lf 10920940888539839889416) (lf 15638257893) (lf 15302516836) (lf 10920940888539839889416)) (node (lf 12819292311) (lf 140203706269886) (lf 12819292311) (lf 12819292311)) (node (lf 140200551866527) (lf 16643981319) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 32437539397651) (lf 1794205) (lf 116560447045686) (lf 32437539397651)) (node (lf 130303739076749) (lf 1941613) (lf 139652339056726) (lf 130303739076749)) (node (lf 16711590057) (lf 3408169) (lf 16711590057) (lf 16711590057)) (node (lf 1026932878448541828) (lf 125354526933016) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 1237127) (lf 1008921229322190992) (lf 102265856147496) (lf 1237127)) (node (lf 15235063971) (lf 15504023779) (lf 13893107776) (lf 15235063971)) (node (lf 12953460911) (lf 16040960233) (lf 12953460911) (lf 12953460911)) (node (lf 33539064438813) (lf 3514795) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 1140957193) (lf 999917878962077846) (lf 13087637548) (lf 1140957193)) (node (lf 8412526037914533249156) (lf 1071984270166999238) (lf 17047249022) (lf 8412526037914533249156)) (node (lf 12550824083) (lf 843863) (lf 12550824083) (lf 12550824083)) (node (lf 35738356244527) (lf 12214919222) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 84023517546408279781031942) (lf 123709622493337) (lf 116560312827956) (lf 84023517546408279781031942)) (node (lf 8560081976655523119240) (lf 15638257833) (lf 17046683727) (lf 8560081976655523119240)) (node (lf 12953510069) (lf 3514795) (lf 12953510069) (lf 12953510069)) (node (lf 9371810785588483047582) (lf 92369177608216) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 981871590655615122) (lf 1843357) (lf 126456051843126) (lf 981871590655615122)) (node (lf 8707709976289488437388) (lf 15906726061) (lf 17047486590) (lf 8707709976289488437388)) (node (lf 16711688345) (lf 3440941) (lf 16711688345) (lf 16711688345)) (node (lf 1794255) (lf 94568469331996) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 1204357) (lf 7315497029) (lf 13087506460) (lf 1204357)) (node (lf 10671579287) (lf 140202833862875) (lf 12482838586) (lf 10671579287)) (node (lf 12819226791) (lf 15906480301) (lf 139653412798566) (lf 12819226791)) (node (lf 105016045559979) (lf 3506485) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 24740957888517) (lf 1744981) (lf 116559507521576) (lf 24740957888517)) (node (lf 1351717) (lf 1603340847951945796) (lf 126456722931776) (lf 1351717)) (node (lf 11879653521) (lf 129757943038128) (lf 11879653521) (lf 11879653521)) (node (lf 12685107381) (lf 3285391) (lf 12685107381) (lf 12685107381))) (node (node (lf 10403111059) (lf 48934106505241) (lf 15033794604) (lf 10403111059)) (node (lf 127005875314855) (lf 1908841) (lf 15435874376) (lf 127005875314855)) (node (lf 169328347742228) (lf 16712007896) (lf 169328347742228) (lf 169328347742228)) (node (lf 140200686117051) (lf 1695879) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1253401) (lf 1794259) (lf 136351522422836) (lf 1253401)) (node (lf 129205167038635) (lf 16712016041) (lf 126458065109076) (lf 129205167038635)) (node (lf 12953510041) (lf 3277079) (lf 12953510041) (lf 12953510041)) (node (lf 1630403) (lf 105563317338136) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1335431) (lf 15906480325) (lf 15033663516) (lf 1335431)) (node (lf 14966841503) (lf 140202699579551) (lf 15033909306) (lf 14966841503)) (node (lf 35737416622125) (lf 16040943847) (lf 35737416622125) (lf 35737416622125)) (node (lf 855786745484361882) (lf 3440961) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 9961593105864873607174) (lf 14564368581) (lf 126455112319016) (lf 9961593105864873607174)) (node (lf 55528894341157) (lf 1062977070778040516) (lf 14228676692) (lf 55528894341157)) (node (lf 12550840499) (lf 1040505) (lf 12550840499) (lf 12550840499)) (node (lf 12953559221) (lf 3416479) (lf 12953559221) (lf 12953559221))) (node (node (lf 46731190542357) (lf 123709622509781) (lf 139649520484396) (lf 46731190542357)) (node (lf 1384489) (lf 66527500738601) (lf 14228774996) (lf 1384489)) (node (lf 12282388647) (lf 17114710238) (lf 12282388647) (lf 12282388647)) (node (lf 105015911309471) (lf 1835143) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10268893333) (lf 1843419) (lf 13087719478) (lf 10268893333)) (node (lf 33538393350187) (lf 16040943787) (lf 125358687682646) (lf 33538393350187)) (node (lf 16711606425) (lf 3522841) (lf 16711606425) (lf 16711606425)) (node (lf 55531042054213) (lf 116558433779736) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 873787397950718084) (lf 1827023) (lf 94569274638376) (lf 873787397950718084)) (node (lf 88521223381137) (lf 15101321425) (lf 139650460008506) (lf 88521223381137)) (node (lf 35737416572945) (lf 140203773485287) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738222026781) (lf 3391829) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1695903) (lf 999917878962176198) (lf 100067101294636) (lf 1695903)) (node (lf 95119098552453) (lf 1892455) (lf 15436636262) (lf 95119098552453)) (node (lf 12282388643) (lf 1040487) (lf 12282388643) (lf 12282388643)) (node (lf 12684992669) (lf 11275395112) (lf 12684992669) (lf 12684992669))) (node (node (lf 117108257235077) (lf 123709622509721) (lf 13087703092) (lf 117108257235077)) (node (lf 10920940892388331913224) (lf 136904835916005) (lf 15436734566) (lf 10920940892388331913224)) (node (lf 105015642841255) (lf 3195139) (lf 105015642841255) (lf 105015642841255)) (node (lf 140200551833775) (lf 16644104312) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 102815008792731) (lf 1843413) (lf 117659958689846) (lf 102815008792731)) (node (lf 6936768500368374268044) (lf 1941739) (lf 15302656100) (lf 6936768500368374268044)) (node (lf 16711590041) (lf 3424553) (lf 16711590041) (lf 16711590041)) (node (lf 963883583311200390) (lf 126454038577176) (lf 963883583311200390) (lf 963883583311200390)))) (node (node (node (lf 1368199) (lf 14430150867) (lf 105564391079976) (lf 1368199)) (node (lf 11476983971) (lf 15772459235) (lf 116561118134336) (lf 11476983971)) (node (lf 97318390276241) (lf 130857723298000) (lf 97318390276241) (lf 97318390276241)) (node (lf 35738221977645) (lf 3391845) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 14026940553) (lf 999917328870719638) (lf 11543314476) (lf 14026940553)) (node (lf 8412526040113556504708) (lf 1071984270166999206) (lf 1695816) (lf 8412526040113556504708)) (node (lf 6863008549520194945170) (lf 843831) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 69823350956091) (lf 12483354682) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 118209782161559) (lf 136903762026649) (lf 117659824472116) (lf 118209782161559)) (node (lf 1400875) (lf 136904835915945) (lf 17047347326) (lf 1400875)) (node (lf 12282405033) (lf 3547567) (lf 12282405033) (lf 12282405033)) (node (lf 1581121) (lf 94568200896536) (lf 1581121) (lf 1581121))) (node (node (lf 1286173) (lf 1745101) (lf 136351656640566) (lf 1286173)) (node (lf 12819243183) (lf 1941733) (lf 126459138850916) (lf 12819243183)) (node (lf 16711491737) (lf 3522861) (lf 16711491737) (lf 16711491737)) (node (lf 1925327) (lf 98966515908636) (lf 1925327) (lf 1925327))))) (node (node (node (node (lf 1335429) (lf 1712333) (lf 13892812828) (lf 1335429)) (node (lf 12819095707) (lf 140202833862871) (lf 13893058618) (lf 12819095707)) (node (lf 16040452263) (lf 15906676941) (lf 139654620758136) (lf 16040452263)) (node (lf 855787295844221098) (lf 3522869) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 9887797121270329483268) (lf 186922882998292) (lf 117659019165736) (lf 9887797121270329483268)) (node (lf 29140078370853) (lf 1603340847951945764) (lf 136352327729216) (lf 29140078370853)) (node (lf 12953460881) (lf 1859763) (lf 12953460881) (lf 12953460881)) (node (lf 103916399599773) (lf 3482023) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 12013723795) (lf 66526426865737) (lf 125355869110316) (lf 12013723795)) (node (lf 127005875298467) (lf 57731273498697) (lf 16643981384) (lf 127005875298467)) (node (lf 1387141674136010772) (lf 1933500) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 140200686117047) (lf 14227767303) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 10330573015638421454868) (lf 1794203) (lf 139650057355316) (lf 10330573015638421454868)) (node (lf 837765199746654370) (lf 1117020816129425576) (lf 136353669906516) (lf 837765199746654370)) (node (lf 16711688375) (lf 3408153) (lf 16711688375) (lf 16711688375)) (node (lf 1728707) (lf 13087473688) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335443) (lf 1941709) (lf 126454307012636) (lf 1335443)) (node (lf 1318945) (lf 8265145767599913156766) (lf 125356808634426) (lf 1318945)) (node (lf 35737416622121) (lf 17114718443) (lf 35737416622121) (lf 35737416622121)) (node (lf 1548349) (lf 3522881) (lf 1548349) (lf 1548349))) (node (node (lf 1302673) (lf 972894631594852500) (lf 136350717116456) (lf 1302673)) (node (lf 55528894275589) (lf 1062977070778040484) (lf 14362894422) (lf 55528894275589)) (node (lf 12148170915) (lf 991335) (lf 12148170915) (lf 12148170915)) (node (lf 12953559213) (lf 3383707) (lf 12953559213) (lf 12953559213))) (node (node (lf 46732801155093) (lf 136903762043093) (lf 100067638165556) (lf 46732801155093)) (node (lf 10920688686960707141640) (lf 57731139051561) (lf 14362992726) (lf 10920688686960707141640)) (node (lf 12282388631) (lf 17114710206) (lf 12282388631) (lf 12282388631)) (node (lf 140200551866551) (lf 15301927012) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 7969714099905612644488) (lf 15101288605) (lf 12214403126) (lf 7969714099905612644488)) (node (lf 90673421238059478307651620) (lf 15772442795) (lf 126458199326806) (lf 90673421238059478307651620)) (node (lf 12953493673) (lf 3490077) (lf 12953493673) (lf 12953493673)) (node (lf 55530236715013) (lf 117657945423896) (lf 55530236715013) (lf 55530236715013)))) (node (node (node (lf 13221798021) (lf 1958095) (lf 98967321215016) (lf 13221798021)) (node (lf 123708011454617) (lf 15101272273) (lf 13087801408) (lf 123708011454617)) (node (lf 11879702701) (lf 140203773485231) (lf 11879702701) (lf 11879702701)) (node (lf 33539064504365) (lf 3490133) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 1695919) (lf 999917878962176150) (lf 102266124582956) (lf 1695919)) (node (lf 125906229469349) (lf 131407277777095) (lf 16643981379) (lf 125906229469349)) (node (lf 12282388627) (lf 1040471) (lf 12282388627) (lf 12282388627)) (node (lf 1564735) (lf 11543830572) (lf 1564735) (lf 1564735))) (node (node (lf 6641530511650192507012) (lf 136903762043033) (lf 12080185396) (lf 6641530511650192507012)) (node (lf 11879653543) (lf 128108608659625) (lf 16643981391) (lf 11879653543)) (node (lf 105015642841239) (lf 3416479) (lf 105015642841239) (lf 105015642841239)) (node (lf 140200551833759) (lf 17046757502) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 102814874558611) (lf 1843405) (lf 15033876534) (lf 102814874558611)) (node (lf 8707709976289488486540) (lf 15906726061) (lf 15436873830) (lf 8707709976289488486540)) (node (lf 12953395353) (lf 3457321) (lf 12953395353) (lf 12953395353)) (node (lf 1035941177349128326) (lf 136349643374616) (lf 1035941177349128326) (lf 1035941177349128326)))) (node (node (node (lf 1630343) (lf 14698602707) (lf 13087604776) (lf 1630343)) (node (lf 15235080355) (lf 15772475619) (lf 117660629778496) (lf 15235080355)) (node (lf 11879686313) (lf 130857723297968) (lf 11879686313) (lf 11879686313)) (node (lf 35738221977629) (lf 3457381) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 14027202705) (lf 1777753) (lf 13892943916) (lf 14027202705)) (node (lf 1368103) (lf 1044962122311188646) (lf 14227767368) (lf 1368103)) (node (lf 1482805) (lf 712759) (lf 1482805) (lf 1482805)) (node (lf 106115691405495) (lf 12886007872) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 118209782210711) (lf 136904298930329) (lf 15033860148) (lf 118209782210711)) (node (lf 32438613270563) (lf 16712016101) (lf 117661971955796) (lf 32438613270563)) (node (lf 12282405017) (lf 3195149) (lf 12282405017) (lf 12282405017)) (node (lf 11806208975238779502624) (lf 98966247473176) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 10478020867438799962132) (lf 1745053) (lf 139650191573046) (lf 10478020867438799962132)) (node (lf 11745452199) (lf 15906676909) (lf 136354743648356) (lf 11745452199)) (node (lf 864791196094234776) (lf 3391797) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1794243) (lf 100066027552796) (lf 1794243) (lf 1794243))))))
set_option maxRecDepth 524288 in
private def p1862843 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x51c1f1825f0689051e12081ed028e100402680930b320e641ae859b00ce106c02c816b08d1051e0c781b3036a114421b80ad028d16960f684848b0f09d424484870062089416f82af855e0ab400b85a4828f161c0a345a5841607c22d1c38d03bd15f61a3826d0af90ef617a83bc8afb121c17c8307077914a61708528820f093c28a40ff820a041c1a7409d81fe027209dc1390af901de09d80770311027604e80e88233049408c4361868a0b640fb435f8a1214f2013c02706be0d822c5c0ab0b15078e09a813703c516860548556862f0c5c1a7459f86aa029c1c183590a8d167615f82bb020e03221cac253068908a6114839500d1166e02680930a99166612182288123090c113407180e2024403f4597865a1322202c30f0699031e15080c7057904c609884048b2b071c29d42f7899a0bda1d5c2fd0755164e18081828757134c180801300120eaa2c8c18f035e051c05384368b1f079c0f4832a8753013c1d4437d88460024009801106f9163605584b885ef002417b458b85520e8c1c381448307126c0c145898942094c24f43af80120eba2b5c0a70ad5161e1c280250735017e02f82388b0b0b24153458384a612822c0c39f055112d618184b489671164259457f81261032148c47100260024008840480bf017c148823489770a6c16a82ae89730b3c0f682a8877b00241de42b180120ac225ac43f06020de60048378875700441d544b38026004400483c48307004c00880090791037e06f8182896304fc0bf44af84a6146a256c23b046e007c10f82210026079a255c45d04a6117a1bcc01100260de21dec01300220ef21d7c01300220eba17bc01305ed0ac60098011083d083616a829b05620abc10681f0892f02a406a446d862a0aea22ac4f5059a10a207ac1a7005203d207dc1a701f510ee18a829f05e1039609d80e500210f9e09981cf031907fe09d813903fd0f3609981cf030d0bfe09c818a85ef00441e040bb81ee03d417b82ff0026002405d4075834e01d200ac3cd00290ec61d883e6883f0f5424b4405877611b21e4c3bf08a90f161dc843a87830f2425643b78796107a1d9c3d108090ebe1d983ae87570f3c1d5439187ae0e421bec3b506f90de61db837886c70f0c1b14203878a080a0f2c01f03c907d610981f483ef084c0fb42038782080a009c013040500260048202802300441014015896200521f3c3e70029125e25c801488db11b400a4455892e005221dc4550029107e2578014880b12d400a43af880a00521d5c4b300290e4625d801486fb107c00a4379887600521b1c4ab002907fe0ff801483cb079400a41e783ce00520f1c1e3002907a60f4801486bf0eac1af42ed87220de20cdc39106f900060cd800080eb04cc03a403183d200c2137c48704dd016e00c805a83e3078c0f8421b8422086a031c01b00c5018600d80608197007406540c9803a0322148c2150521088e0f3822283e7078c0f9428f842a0a3a0fac1e503e907de0f281f68207040c176402d86c600b21c4c3af071104861428350822f048408b80388afb038c0c3457b84c60d422bcc01b003a05622bbc13301cb03940c34575861e0d3a2b9c3db01560fca2b8c207041e0c822b7c2e9069d0e9610a821105310d8e1d283628adb0cb4289456b8156111a133c2670311120e198833308e909be241826f0801152e196854a8ad30ccc23d41d783aa075c01c4567842e0844191456585361582176c2ed01d102e605c82ae8ac702c407180f48ac30c4415d455f8a0a0cf423f455d89e60cfc23f455b82860e5c1134555809615522acc395044d155e16480c10aa20a9a2aac06b075b0dfc0a143a98322050a1bbc0ab02890a960f682a486db0eb41bb436987520da21aec35d06d90d861b0802c86b30d641bb437587520dd22a9c2d3055d144e199847e872b144c1ca4551873a0dca2a7c1ed04551536124802100d5152e19785048737013c114436b87360daa018c29d006115260cb835481a30b1415240c185920304068454781820b2c0694147809e051a2a1c30f0a851516186829f0575150e17a831c8a831034198840b065e103c1968413024f0a1c188834c8237049c08d80388a7f06440a0453d809e050a1b7c2a903970e9c0a040e188ca02ac27f407581c201d401c40e181c2072c0c3435b86b60dba1abc357072a08a20e8c1d103a600e229dc28706a10736071818a838706ac0c4407580ea07340c441c18382070a29cc3d904f60fc229bc33109d514d613d84e08a670c0c0d783468a630a6c1564325823e0c92297c311069d14b60dc848c8a57071c1a741c3838600e208cc11900710eb61ac838286e30d741b8439d875a0e72294c2fd055d149e0c7838186060d1a192c30306490dee1c083a906f514961848346895b12b400a417782fa05dc25343bd89060ef400a412382460c8a291c2d50689148617e83468a3f0a8c195451d898a146e16c83448a330b7c1a24517843a08e2137c27904de080a1c3c35d070d145610e823486ff0dfc289c3ad06cd0e5e0128384814b029415740fb805203ea1aac0a7028101ce0558140804b0d6c1cb4001810201fc012807300e20004016835507560d82288c2a7074f0e0c1cfc3a7073d0e3e1ae838e8a1f0eb41ca403184da09dc101402f805e00c40ec450d835a0d1a285c219024a0c8a284c3ad06fd) (ReplayFast.packedGroup 6 0xe5c0a240d981b203240b382d9072a11da06cc16708f503260b3847480f70cb427384f9065a0144253807b089606bc064407b809e029c0a2832d066a140c1c28025014213fc263824900f5032613b826d03de0ac2060c0930aa902ee16f83948163154415440ad827e0602050c41b098d027629e8385004a01ee1cd81eb0ac10146196807b047e014427c827504f6139c04e841080a308fc19b8335014213dc275824f09c2130c02783650ab6106c1cc819d09ea0e1c222829b00a1028611f825904a609ec26f840b013b013c04e407b80f609d413d8335065a02842738411009e067c2ad80a58492131a050c51d0a361394207804f049202760cf855a811f0db406a407b866a0cb427b851b09f1014616a814506120292022c24f0a3500de0f6839a806b01a41bf8376806700dc01983eb02fa05b40284033806e00cc1088217063a0b6426a80350676133a01ac037097a0b94211834300ca01142698213006a0854083823504761334110841b01f20182028c47100a20cf426a4051806e0b640504045806e085c108803305be0c72019c033006f136419680b0806707ec0fe83ab00a202741798303087e00cc16282d9097a02b40b084d501520d040668459028e0e8c1c7838705da15242498037036e06fc24d8111033a03540ef8021011e13441f5825f074900de09981fb006e00d40c3818d035601ec022800f01960562056c2d908e212f426a843f017602b40b88111093502ee21f80a908b2051c2ab80b301da0302056c4710b4210fa019c43f0152033417980370066084410b8323021604a40b384710142155c26a40a1842600dc10b82bb0b3e0a8406440518606108c02880d901ae159a028c43f01ea135404e82f303f607f41d58051090e028424d80bb08e20ccc26c8173015902ee24380a1093603d426a82f302ba02b622c80ad01c602ec15340a185e6084410b8123058a121c050816f08b10286056819703960a9a028c2f301ba014422c816f00a211640968187065e028426c4051815a07ec0fe821103f2085c07182a707420094074849b02460b9425e84d909a209ec1d78275099a0144123854e81d302b407182a707460e1c0ce814081c70b1c25e40dd85e6063c0d28459015a05041c1839f0b1612f2050c037006a02c40b5834903b502760fd803703fa037418184b5075603a404e80a101e6108c17981fd01ee135419784d9097a03040a382a501c61164266849b02c20dcc0ff40c181520e8c17680c10936059c2388547004205ec1f540c185da066c0548111018203bc238819d01f3058422c40f78426085c16140f381e6135407ac2db0b3d03ce07982e5065e1362079c2f30422085c091849b065e13642b3810b02e61164056819d02820dec07740e3828e05c422c40bb874e14fa059c0ab0396051a058c217042a0d3426e40a384b20d12043c25303e900ae19b845c8053069c0718029060600ac05980f88053069c014813a805704e407181a7030e062c0438029001a001c0e68117016202ea014c0e3001a001c0e681a7027200ac01480130382074415182ff010e01d40ed80a3021203cc17840b181c6003400381cd034e04e4058856301ea00ac00982a305fe028c0438038817703dc18280ba8b4b095c0fa420f841e0d1a0ffc27104fa0a420e6c1a700f207fc0e64365809e089a104c061047104c61918209063d04be097813080b70bac0c3402d805a0d9402d41c985820aec150852b039203222d1c3750b45125e1678496800b087428a8043011607cc0028060803b007400f82c08b3f084c10b82c086c3007c1b042a5858e0a922a9c29b0aa5158617e856088db0a7c2364379887e0de2158c4d9056107de00f81f689270344249458d89ba00242c6459983620e022c8c18f033a0e04226436d86da05020f7c2fb068d02be0f780af0551091612283ad875a019a2c6c4dd002600441c8458b858e0a9a0fac01f03e9161e111832a8b0b08cc1a641f3845e082c0f94085808a02120dec1a5035a124c0de84a6810b0214031457d826a079220dc2cf0835101e028804b07d90ebe20383ae860f14840c7855a8603136417c83070561041626c830105ea0ac2051c101020a028a2b2c2030022004c0f381e5076e0a1c11e823504aa018209ec0130279015e008800900ad04f60088009040604f42c7431980ba094428b41c9863207241a7456185a614c2186c30d053e0af2247c2f5068d12261698564890b0c441a6808d069d120616c845088d30a1c11a823b04420184044835088a30c44297856105820a8408280c8886f0a1c129823a883707b42c543bd85ba0b02068c0d10919010e11c82350116010c030414781561612068c2750912051c0bd817902e2059c1f1841b08a211a402783bd070a0e0c1b5839f01a2063c0d78437090a0924010858d00d2167c24780590922122c16a839481a3051c13a848902f60f8c0bc841b02e211441de8383073e0e14012804f068e15f4179848f0122122c0688394877b013c2c883770afa123a1b9c1110b4103462d280d0828f051c243827704da0ef20a3c14704ea12220a3c3470b0e123c24081470b3211440b981b102c2106c21b84690152044416c849101820dcc1ce84b9090916662cc83468b17013c2c545998b320b140c780ab090a169e0f6836e8b330b9420d4147891e0d1c24283950916)) (q (ReplayFast.packedGroup 6 0x1c2059c08f09ea106c261408f847e010c06c84e309ca0b2405982f3097e0d1c01080c1011e10240da8440813b027402780d9017e009a04ec043004e0d0c0198147010e1382028c051004e036404e804f017f08fc2ad409d8686010c04e80a7872a1382047c0a70222023a04ec4e50676137a028c027047e010c06c8051013a1092028c02700a208fc03dc04f060d01460b380270086127414d8343047e010c01980d9097e008406080e5014e0d54088838306b2033c05f83110579009e02180d9068a009c0718425083214f419e8385085a0094028803700f5038e032813f004e05fc0ee804301c6146c057806101d3106c0d540e383ba010c06c8523035602bc069c04f019309242ad40af88e60cf427240278086059c013849d083a02bc251841b093102be0a580330a4607dc0c08057034d009e1a2804301b2009c212853d070a009416f842b084200de124803680e303a420d8186804f0d1416c80430066036428c8027009e14f41c2802503ee024406480d301c5009e1a282c5008603641a084cb078e138c25f84e5015600840598141011e0bcc1c28383022a0444087834706b60e7c22081b5035202bc1548409092608140258093010201c401340e5888210240da852481a7130c02bc2870a76054c11d404380ca015c021816b02f211ac19e833f093e093c072404380ae00cc06c80430686093c0fa819703360604010818d02de0b3c055814107060d6406980bf06220b020c6c24f0302053e0fa84888087015c28d8043083a10b40b38047867a1062021c51b00ae060410e8345058a00cc06c8065027e011c0a78061015605041c1839f055207ac11781f70085053e1a28181031a011e0fb804680c313f419e8478808f087411a828b0a2e022c0a7804300c208bc02382ab0655053e0b3814f06560a7413e8182830306fc0b380f981f206020dfc49f067612920d5c499098a059c19e846e82df128c0b3816e834f12840b38476833710742138167067e10620cbc49902ce065a074c4c50676130202bc03300ca015c0b580e8832f11bc19f84c082df11e419f84ec80af07740198065027e05fc0b78056813708b415982ad01360c9c14e818b8022080c004858e80af00cc0ee8065027e05fc1a282df0a36015c0fb834f02a6145c13a818a831b07dc02b851702a60d3a0c5c4f7067613aa0c3c4ed067613f207cc33d01f1060623d833f09dd05be1a1824f04b207d4275833b09ee051e297831102a20b0202bc30f04e209f413f801100ae0024009820303ce07ca074c0e9068a0b740fb8145067a0cfc072414588ee11ec23480f9867611d2074c24f04b213ac19f847681cb0d1417182dd03ee13bc002c21d000a08e2019c04509f60394019843081cb05ac23f833d067e141427982dd072900ce02284fb0066113406c8355070a00940744033808a00cc0b5847f067a0cfc28284f305ba0392019c53301f100a6019802880af00cc02b413d8066159209dc033027904660198118801300cc00440118066004209cc0330959004e0198012825300cc0eb41238066074208bc033022d046e019811a806300cc0184075806601d201cc033007103e602284a9086203641c081b50826012c0a1838506d613ec13a84e901ef166c26440e984ea132406484e881cb0e5427d40d981b205ac0bc80e50a4e03a40c7820f01ee11ac21c833d0346129420182dd04e60d140c183150b0a11b207bc18f041e06740cf843507f60cf4139844906f20b7418a846d0b0a0d12074c0f7033a03a207bc435067e110a07ac46b01df0cf425240e988d60cfc24f40e5808a03640bc80dd8b2212a206cc033031e0d0409f80dd041e0d1c29380e50926065c0cc841507f609fc1398441027a10f417c856b01b10396293818f00ca04fc06e817f068e083c07481c5006615bc2bd801301c903a60228431089a029c0d1841304fe13a406c84c881cb0044004820303ce07a401983510af60a44004833d067e0ecc0f283b70b3a0a341a1820881bb063c022816701ca06740cf80dd041e0d1c13d826d075e0bec1fd40e5831e0d04254820f068e03940c182fb05d610e41e68197092503962bd8273039e100c0cc849281bb063c1a08045033a064424980dd089a083c1a381cf079a15ec175837881bb01141a08191092603740e784fa81bb0d040c884930266063c2bc813b031e0d040ce81910926061c133820f01ba040c1a7844c81bb00cc2bb80e50012163a022c0ef01ba0cb4022842f067211f42638249009e058c25380e9092606442ad40e9865a0374022842f067211f40b184a701de0cd4281833709e203a42638249026603cc29e8385004a0e6c01b81eb09fe0b5c14d85310656087c18040f3833e09ec20840ef865a0374273827501d30cb427c80dd81d20ce406e833708ea094c23b40e981ba011419b80e904a605ac21340e982d603a2076c025006d03a6022842881bb011419b8339066a037423d847508320b741ca833908ee037602283350a3605ac21640d9809e0374064c24906c901ee16e82d50855014616e8420808b011419680e8808b01ec028833706720cd4076804505b20322022c045093d032606c80c881db11ec0b384a481d301ec13a84f881b3093c1a2407b80f6014419b833501b2129424f85830a35036619a8339066e036403d40e38982137c20d84ec81bb) (ReplayFast.packedGroup 6 0xb3403684a904ea13a42cb81ed0b220dba036c027008f0cb427d4045804e0cb419884f30ada13ec13a8561008a082c00381f0808b0a6c1eb82fd0ac2154c00b839103c60292013c025004e01141fb806d0a060cf4023406d80e60114036847d067e03742784073804e03b4036c025008a0fdc01385070672011e0b2847c808b009c0bd8025008a059c047404582f6009403d81790ae60f6c02383f3008a0fa4036807307da12e41d1838706ee101c29c4073868600941f9817907b60fa416781670ae6001413f82b707b20d3c0e281e101a20d1c0cc82f30a2201ca036c02500d9011e0128167008d01ee01282d502ce05ec0368046808b00940bd816700f500de1a682330575009e022802708fa0cfc278833d0a0600dc06ec4f9050e0d3418a80e280c30a2c1a6403f85a6158418e831f041600fc10d4045804e0094022806102fa023e1f0833d07e90186022802702fa018401282dd00d901e600883b080db0e541f84061804a05f4023c3e1067e0fba022c027006e12c402280dd00f2023c0fb804704ae0d1416282df00c202ac1b781eb03da02bc10e851700da08ba047c08f08dd01e601380dd00f103ce004813c81bb00dc01384b1008a095c28d4079806e0114258825701ea063c0ce80330689011607c81f50901009e0138079004a011203cc027006e01e406e802507ee017427c80e1850e09540fb823a81bb009c03c8037004a0fdc02e84f9050e09541a68237062a087c06dc277056102f618e803f063d01e601384a7006e04fc21780db01c213fc27c827509ce02f40a08383073e01e205ec19f0822063c0ce81910896124c05e81cf0aed036e0a780b2804f00dc01380db04a60d8402b40db804a036c0b680d281b700dc16c81f5028d034e1f7833b07e9030605585a6806f00dc0608507067211f2060c0c50182031e25780ac818b157c19a833908f5030627d833908ed02b62ae8339066e11d203dc3f906720f8201bc025006e05ac022c16907ed00f601283f0806f00dc253842f007a141c09f80f3008a13fc070814107060e7c13a84e700f312e42634045866a140c13a82fd0ac2154c00b827703e100f627c8037804e00940b683f907ca00dc19b803d07de0e541f482c505aa0fcc2b9827502820fb41c181ed0b0100f60c7819f033a06441ec83dd07c600a4099820f068e09cc17d818a806f0fe419a83f4804f00940b683f0804b009c01e8025006e0cbc199804500f202cc2ca847a80f301ec01e8025006e011409381630905011603d8025006e058c2b64037804a00f401380450a0e01e40598503050e0cf401b847c80f3009401e8045004e01ec03c81270a0d01e6278833f02c611f201bc1c706a1009603c80ad01820cbc06384fd018a139429e8385004a00dc26240c5815a00f40228027018a02cc143824d03ee1452063c0ad01820cbc01e827509ca013c1258306815b00f405680c1024e04dc03d40c1807a01e4013827509ce034c26340ad808a009c2838079015a13a4027824b0ab502b613a803c80f300f4056807901820cbc2b44079808a009c05680c5016600f403d8079065e12940c88491039e14ea062c54b0a0d02b6056803d01820ccc235819f04f60ffa060c02701e6129a056c03d00f6009c022806501ba01e409380ac817f067c0c8840080f301e425340b584e60a0414840ad866202b424f407987aa063c0cf819d032210442258493039e04cc2bb802900ea01dc0c4811d083e01e405a82b1061603ea05ec27305020ac2059c0b3065e0cc427740b389e20cec281403d81820cbc27b833308ee01ec05f813705b60c4400e813f018a031c18682bd053602cc1a6812505160c8c18f8131007a0c0c00480bd01b504de16d8311090603140fa82c0815b0cc4197848309de031405640a181420caa08ac27d0289043e0e7813302b102b60cf81910816122c0e78133038602140ac40a584420caa050c1370af901ee0138045015a01ec217843106620ccc2138419038e14ec087407b821e02b403d80a501420ccc08a82750a76071c23c8473083611ba08ac331065e045427740a180f6009c27f827501410296056810f00f6011413a80a680f701ec0528333065e09dc0c082870a760d340e3847b062a061e136829083030cc4197848309de071c2958121062a05be004801100260eda052c07b008a09d4274804f049609ec209855b031e068c292844c80f7009c13a84e7014a01ea0a2c0110012004c00a411581da120a087c0bf01820ccc19780ad09ee11dc076c1c70a5d03a6008801300120eca072c1f5091213ba050c0a109cd038e13b826d05610366099832a819f0bd42c940c1804e13e2056c065004e02b205fc04509f5011e023842c816704a41a8834f051a00e61898038814f13242188501083613a204ec397006d01c6270827b0811010e0da8347041e0bec13982f680670d1c18d82f5096a098c1a6402781b2010c29e8385004a009c0b5803300ca01c41a182e305ba01840fb8037028a023e19e84c480e30364021804f017e0d12021c02702d6010c23980af067e0b74038405189ee0cf423b4027804e014411f80d9009e156a028c051004e0d0c0218473067e01c605384de80a3009c11f804301b201440388425085614f41c280ed084101c604e805102ce010c038849d01d2128a038c09d00a2009c04780b304a6))) (q (q (ReplayFast.packedGroup 6 0xc442c282c0803b021c24082e50622007429783bd0a16030c091848503b101de19f847c80b7021c2408124804b146c16c83110b0a114200cc0ad0032016c118802480b701dc02080ad036e13ec02d84950372058423f4077815a01042838331003101ae1a3820f007613ea00cc041015a0064031c02308cd0066056804109f6018c056804102c20064283403b84da01da00cc24b015a010413d8413009a06dc02d8495032a024c0dd80630296136c2ac806b00320e641134019809a024c1ae8371018201fc040803b0031018e02080ad09f60104056847f037212540db827b0826013402d8467033e0324264405b825a0694107834704da016c2c6404586a20d3c099804501ca021404581a907ce018c0078102808b0d441a78133021e03940b5809f0352032c08182b9008902b601180ac8123143c048402d82ba00b421440ad815a036422f80ad01b206dc090834f061e09dc25940cb86a2032c0ac40e5869e15ec107834705d2031206fc52d08ed031610180c481b306dc06c82310a5e058405940cb81fe032c04fc00f013e0cac134822281b308c40db852f01f102d604f800f0b0d02b60db80ad069e0c3c275812104ee05ba056c0ad036e14ec22f81b7037202d429d852f01ab0cbc27b40c58022035205ac53b016a058427c40b58a7611da056c1b7015a117424581a5025a083c1a3826705ea05ba056c1b7015a123422f81b7034a0d441a7820f05160c3c0a240ad8a76117424581a5041e0d1c17a826d02dd028602784c90a9a02661af8366812f010411280bb02d6029a022c3e7008a0362041c25308d100e61a8834f051200e203ac347041e09ec041403185fa00c405082e100e9020e17a80b480bf002c00183b080830cb4000c05f0106017c27c805f0132017c2638041031e06f40d881b308961044049809704ea017c02084c7037a069424981b1089606cc208809309fe063c26b83d3096e139c12481ed009a02b4086811304560e4c1cc838906e2037c00040ad809a07b4124809303be0d5c1c5409d8042045204bc097085e04440ef838d06d2166c036408f813a0ea2036c27509cd017e02f806d0672041a036c17300bf017c056806d0176008c22f406d80be0d2417e852102c2052425d80c480bf017c0368023082d01b60b083390831017e056804100ca0d240ee806d011e0394127851b02fe07dc02f40e5811e01b402080e509ea138420d845e811f01b4047411583260452047c339011d01b60568253023a008c19a806c826f0384212412f8b321112092c3ff067a103a08ec349018d045608885a3092d02b61a48025069205840564107804605ac22740fb85ca0d12076c16b08e50396011845681c309d421440dd84b2146a002c24f0009017e127821d020e098c02f40c782c2031c062408380461192020c023008101ee12b80248093008c1ef40418672010419c804907be05b4227404982ea01ea020c46507ee057c23e40198106010400c40458092011206ac0090026163a02ac27500a9021e0438360819f04ac09740c18126013403340bf8482050c1cb854e817309042a740b785be0bf401882ae816b09b41d740a584f60ff2050c2e105fa00c41564099868e09b40824097816e00c4294402d8b36130a00cc0190059025601082d101a9023e0b0847680f705841f04079850209cc0c1406f831e0e041a3843900de033a03bc2f50b1901d605c81f080e70bd40a2406f84e6068c201406d8a36118a02ec2f509690156138811480a705d422f400785aa0a6c2ce82bf000e0264106404584d6088a01ec1a9070100ae1a3820f05ea09cc0a240178ac2082c00b402783ca08f200bc56105fa07c400b8552804b008c0158466804700940138341065e0ccc01180b30a960fd423d805d01c213da011c027008a00f401181270905008e022803d024e008c0138331004a05a41f74023807a008c02280270662049c213403d804e0ccc23b803d02d210a4011c023008a01540138333004a014c24183e1050e095404b834d05320c54103818680ab009c199847700a701140768022805300240098078804701140148127094201b4014802300a600941f884f504a2138402a84c280db06440228027066611dc039848c8053008c013804506620cbc012849f07de01ec12d84df098200a402a80e509d9015601382d1018100a6013819f0051008e01380450662008c02a8127093d0156011806d008a009c1998055050e0d3418a806f00ba09b413b829080df0a1c11b821f04ee002409c405580460154013833100ea137c03784ed059a02ac1b781ed098101d613a802280df053c0224055808a009c199819f00520a1c1a6831500aa02d41ff40558a7606440cf81cf04dd00a6198827b0815008e250805500f6014c0368027066611dc01380cd0046115427a80ab06de07b4261402380ba01140c7819d032201bc222848d039e04cc014857900ee008c00a406f80e602fa02ac07b00a601b4013833300de11dc0228027019a017422a84f509c202ac10e831906de08dc0f5828b04fa08bc0a28055053e0282037c19f09c209fc2064053808a0c4401f402380ea014c011809500dd00fe17e803e80f714dc0134073839e14ba036c025004e0cc41f78045024e00f2022c0270ada0cb401283f902ca009c196802507f215b40b48431004e0cb402285010156) (ReplayFast.packedGroup 6 0x3f400e81d88073013c01f401f867a015a001c0030231007600181288037000c09140158006045a006c0030235002e0118333078a000c067858e8007002c001800d002a0034001800b003600e41b1817b0762007419e806d003d006e006800b000600f41e480010722006c02483b6807300f41ea4027804e00e2037c09f007100b60168038804b009401c406d81ba00e2003c007007100fe01f803880cf0ad40574061856a034a02fc4510071016e242803880af146c01c4051856a0b9a027c3110071010e16c8038803f00340058003078200641df803d07aa05e40b883b50772010c01e83d5003a052c00f80cd067a001c1e84049867e007200dc03d07aa007c00d8436807b0ccc00ec00d0006002c00a800d0016000c01e83c1077600741c8804f04ee0f54136820300920cc41e5401d877600f400e832d07a90076006800b00060f041a0816d02d6007402f83c3016e0ed402183b8809f00340b6805f0032059c1df403d801a000c005803c8087106c1e7403d84ea005201cc0390046118a01dc1af03dd00e601c8043094a00f4281803b09c900f601e8568808706b427b827704da123c074403d82b6129401c84e50032057c1fa403b803205d41fa403984ea13da013c2d90622072200bc02708a605842358017093a0cf425280dd0941005e250802708a6058400b80f4806307b416780b10a8d005e0138453010e05840ba83e50932005c25182d90a8a0e5424f8039009a00f2013c499004e128c00bc2df068a00ec2528561045a005a013c027083a00c40b683e50836127413a84a0806304fc013846b02fe010c1a2803100f5010e16c80ee8063009c1a185a50076010a013c499068205dc02882e5068a05cc229806f004e127c1f28225009e02fc13080310945014617285830689009e013849c808b0b7c022851880930a1c202404388a2129201ec079080500ee1a2833b0b1100e60ba83e508d609240f68059045200840b9841c806f06b4024402f800213a400c83f88057061408080e6804f0964250401d82c2107a002c01900ca00ec00e842504ea09c413e837d061e10141a7808d051e00dc002401d803a00ec015816b004e00f409f830305ca047c138831f04fa0c3c09d402b807600640b9802a804f006402181dd07020b940b580fb03520c9410382970506086c017857a803b00ec013801d02d6038201bc16b049e00b40fb851704fa09c40a9857506f9009e00c803b003a10940a580ec803b007400c8136800b093c28c851b03ee001200ec03b00720064028802702e6006401b81a100ae0072022c27d05fa09c404d401d80b6024c00c802b00960114172801c808b0b8c1a280a3008a130c02c824480b7024c00c845b09be03ec0258059047e0eb202bc1dd0032015c12780fa80af0224270405182e6008c1fe401d8096050c1c2836b01260064032805703ba014400e804501f5015e02c8067047e03ea028c1f700a2138400284ea80a3028c04184de808b138412784ea807713e400c806c807309fc00c8534804f11040138444806f11cc01384768057116c22f802784b203ea00cc02b004e00640c78381003211140d0840c805700640c7834704da063c02e81a100e9009e00c818f04f600aa00cc02700820064031403184ee089401840198082009c00c8037086213ec13d8039082606c4049844d0222077c1c6836901ed00de0ae8036807309dc01d8346806f009c0208513004e010428384fb004e010401b816108ce025c279822502d6021c21880a705be028404984130676141414d8545057e0534195827904ca163201bc041004e13ec013804108fe00dc233833f09e6089405d839505ca029a01bc041004e13ec01380c6805b020428d807f062208cc0a88352804f00dc016802700b605ac01c845f098601dc2144039804e058401bc02d006e00e4013822500ca098428d40378072009c012c2d90a3601fc188802501ae018401b8131064e0a7c062403980a200b6013803904860924016808700ae130201cc085046200e401680270682016c026822500ca05ac04580450926023c2ad8456811f0134047859b06ce142428783a901721182047c417011e10aa045c027044a02da042c039005a009c02d816b010e015c22e84c1084e01de04c859a8073009c0b0802d804e077400e808901f1009e02d8027007201dc1c5838d0a120da404280d50a5e073c24683a9005a117a042c027007201f6199847680ef016c0138039012601f400c822503be042c06a852f06220d341a582630ae20a0a01cc4f9004f00e4125807700b601341128277004e022c297831103aa073c1a68285010a0bd414f809f068e0a540fa8321058603c40aa80b501cd022e03b802701650216062812b0ab612ca013c277050e14ec202826d018a004400980090652055c013403984da016c03b808509e201340498019020a036c01c830f04320c8408581df01220e2a03bc0770116120a04fc2f50875022e0ee80898a760a1c1a68109080a049c13b808b03b202240fb823d0652087c062408b84ee0a1c202853b0462074c13680f280ef01dc042c287080a038a02dc02300b501160e7804480ef01dc278405b80b6117c052805b80b6103402d81b30055016e13d8085082209ec0b0817300b5021613d854081030b640a3405784a6015a01cc3d5025200e203fc51b05b2)) (q (ReplayFast.packedGroup 5 0x14233800108a6115c25c80a90075001e22b8249044a0014233814b06820004229823103ea0cf40bc8007082e118401081ed0452013403b83fc800b001400f83df01f600c420b402780a6116a002c005007e0f7a002c02708a60d040188004804f05e40b38417004e113a018c031008e116a018c0450032114c29981670066113c054802708ae015c0108030804f0334041833d004d01162308519008a148422d801908a6078403a8350807f01cc00f403b8066012403c803b0965007e0b6801f089d006e02d804f063e003400d4035861e0bc40c2834e806700cc01a8333086900f6024805d068d00d601a815b004610ca01ac023007a10cc0af805e8067112c01f804b006a019404180530066059c0034033889601940298441007e00d420a8033087a111c20d8171086501962258057009700fc2258167009500fe019806500be00f6023844080670f742258033000205ec21c403387ba112c03980570102110401f8415089a0d1401e803302ea063c2198039087902061ee844b04ba015c0b6804b867a10d201fc17d089500d6225817902fa10e41ee8001007e1132012c035004a139c02581ad093a0104274806d00fa0cc426f407181fa0c5a01ac025065e139a012c02502c211ca012c33d068200d424e8001004a13a200ac0150641012e1a3820f010100d601a816700cd00d6042816702f205ec1f6805708e6109411f808300aa12fc00384df0042138c02c8035009601c2042c17108b5020617a8080810701540fa408180920bda035c0190952008c23381ad00d5017e1ee8019087100b603e8404804b05cc012804302c207d402f4025805a009200ec295003901fe144801c80fb0a1c00e407984ee007203bc27b003901d6149801c80e7097c00e405584a60072029c25900390126136801c808f09d400e403d88961464223403981560b2c2d3401d803a13e401c84a1007a011c1f88019008a1382023c01d09f2008c029403d803a13e4011845f007a05d41f8403d803a13e401c84a10046117c2cc844509ea0064270803d034a058400e84f901a200e425080010046117c0ba83f104fe15fc27d803f0852037c024403f819a001201cc01d09f2008c0b8845e803b0074250802308be0ccc0ad8476803b008c22f812f008e007427a832f00710076011845f066611dc00e815f07e100761998477008e007420681a1007e10a408880190afe138403981df036e0d3c187805480e700fc21480a9071a0dd404a84c2803b008c22f815f003901b6027834c80930274261403f8046117c0ae807c807b0d1c107827100e500761f8801904fe138200dc34f069a0c7c05e808d0036) (q (ReplayFast.packedGroup 4 0x26002807900120ac2001c0790005002600480130022002a001c0030092002400880050562004c0054003861e0d3417a830f000a01fc00e85430642000c006806f05e20a74028400d85de01fc18782f5003a0c840068071002a011c0168201069e0d1c01a802903b2003c09a8026800f001c23240018002129a00bc0630032005c0af856c802f005c1fc4019800a141a00bc0470041001600c80050682006c00b8047005d006e0b88023000d0066002801905be0d140ba807a803305f400d8005068201cc0bd8017003e00042188175000e015c00b800506820004264814b0032011c01c8066803700141a0817b002e00040b6847e8033063c0ce803c800b00140ba802b002e006c00c8024805705c4002c0230009005600a8032805303ac01540278446147a012c0470049006e00d83f900820f9401482f5006e0d1a00dc02700520bd401680610035009e014802d004e0fdc03080428053012403c8028804f0cb41fc832f06620fbc03e806c804301ac274401f8a0200042514007803e015c2558341000a119c000845302f600841ef8167089e01640034021803e009c02b401f86820014233800108a6059c19e844e800f0d04003845d08ae092400284670002114c02a8179082e008403b83fd009a01a41b3801f0a32118200fc39d0682) (ReplayFast.packedGroup 0 0x1240038003002e00141968000800f000c00b832d00120bd42868023000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862843 : (runProg 5 (evenMask 217) (s1862843,get4 s1862843 0) p1862843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h59 h92 h100 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862843 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1901 101),Z3964,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z678 u46 46),(R u126 (R u110 Z2375 110) 126),Z4050,(R Z678 u46 46)⟩,⟨(R u71 Z1169 71),(R u126 (R u120 Z2793 120) 126),Z4157,(R u71 Z1169 71)⟩,⟨(R u92 Z1446 92),Z3566,(R u92 Z1446 92),(R u92 Z1446 92)⟩⟩,⟨⟨Z161,(R u121 Z2106 121),(R Z3987 u100 100),Z161⟩,⟨(R u65 Z856 65),(R u121 Z2529 121),(R Z4072 u48 48),(R u65 Z856 65)⟩,⟨(R u120 Z1224 120),(R (R u120 Z2909 120) u128 128),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1514,Z3782,Z1514,Z1514⟩⟩,⟨⟨(R u1 Z398 1),Z2225,Z4008,(R u1 Z398 1)⟩,⟨Z926,(R Z2645 u123 123),(R Z4106 u100 100),Z926⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3052,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1581,Z3914,Z1581,Z1581⟩⟩,⟨⟨Z540,(R Z2271 u100 100),Z4028,Z540⟩,⟨Z1051,(R u120 Z2686 120),(R Z4133 u48 48),Z1051⟩,⟨(R u92 Z1424 92),Z3384,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u92 Z1633 92),Z3943,(R u92 Z1633 92),(R u92 Z1633 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1934 101),Z3971,(R u65 Z23 65)⟩,⟨(R u71 Z748 71),Z2418,Z4056,(R u71 Z748 71)⟩,⟨(R u71 Z1175 71),(R u126 Z2797 126),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1496 u125 125),Z3589,(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨Z287,(R (R Z2141 u41 41) u58 58),(R Z3992 u48 48),Z287⟩,⟨Z877,(R (R Z2565 u49 49) u58 58),Z4078,Z877⟩,⟨Z1229,(R u121 Z2944 121),Z1229,Z1229⟩,⟨(R u126 Z1535 126),Z3861,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u65 Z431 65),Z2238,Z4012,(R u65 Z431 65)⟩,⟨Z964,Z2651,(R Z4113 u100 100),Z964⟩,⟨(R u92 Z1325 92),Z3211,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z1588,Z3922,Z1588,Z1588⟩⟩,⟨⟨(R Z570 u28 28),(R u101 Z2313 101),Z4034,(R Z570 u28 28)⟩,⟨(R Z1072 u69 69),(R u101 Z2729 101),Z4139,(R Z1072 u69 69)⟩,⟨(R u92 Z1428 92),Z3434,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z3948 u100 100),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 (R u71 Z1988 71) 101),Z3977,(R u65 Z32 65)⟩,⟨Z759,Z2432,Z4060,Z759⟩,⟨Z1193,(R u120 Z2837 120),Z1193,Z1193⟩,⟨Z1501,Z3620,Z1501,Z1501⟩⟩,⟨⟨(R u71 Z321 71),Z2170,Z3998,(R u71 Z321 71)⟩,⟨Z891,(R Z2591 u122 122),(R Z4090 u48 48),Z891⟩,⟨(R u121 Z1271 121),(R u59 (R u57 Z3002 57) 59),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z1544 126),Z3896,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨Z459,Z2253,Z4018,Z459⟩,⟨(R Z992 u28 28),Z2667,(R Z4119 u48 48),(R Z992 u28 28)⟩,⟨(R u92 Z1372 92),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z1594,Z3930,Z1594,Z1594⟩⟩,⟨⟨Z602,(R u126 (R u110 Z2361 110) 126),Z4040,Z602⟩,⟨Z1104,(R Z2748 u125 125),Z4144,Z1104⟩,⟨(R u92 Z1433 92),Z3458,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R Z1760 u100 100),(R Z3953 u48 48),(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2057 120),Z3982,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),(R Z2486 u128 128),(R Z4067 u100 100),(R u65 Z840 65)⟩,⟨(R u120 Z1215 120),Z2850,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1506,Z3715,Z1506,Z1506⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2220 u123 123),Z4002,(R u71 (R Z333 u69 69) 71)⟩,⟨Z906,Z2633,Z4098,Z906⟩,⟨(R u121 Z1279 121),(R u59 (R u57 Z3012 57) 59),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1554,Z3904,Z1554,Z1554⟩⟩,⟨⟨Z503,Z2261,Z4024,Z503⟩,⟨(R u92 Z1005 92),(R u120 Z2678 120),Z4127,(R u92 Z1005 92)⟩,⟨(R Z1393 u123 123),Z3335,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1600,Z3939,Z1600,Z1600⟩⟩,⟨⟨Z635,(R u110 Z2370 110),Z4044,Z635⟩,⟨Z1127,(R u126 Z2784 126),(R Z4150 u48 48),Z1127⟩,⟨(R u92 Z1438 92),Z3515,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u101 Z1889 101),Z3959,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R Z1904 u69 69) 101),Z3965,(R u65 Z19 65)⟩,⟨(R u7 Z716 7),(R u110 Z2377 110),Z4052,(R u7 Z716 7)⟩,⟨(R u71 Z1171 71),(R u126 (R u120 Z2794 120) 126),Z4159,(R u71 Z1171 71)⟩,⟨(R (R Z1469 u25 25) u61 61),Z3568,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨Z178,Z2112,Z3989,Z178⟩,⟨Z859,(R u121 Z2532 121),Z4073,Z859⟩,⟨(R u120 Z1226 120),(R (R u120 Z2910 120) u128 128),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1517,Z3783,Z1517,Z1517⟩⟩,⟨⟨(R u65 Z415 65),Z2227,Z4009,(R u65 Z415 65)⟩,⟨Z950,(R Z2646 u123 123),(R (R Z4107 u48 48) u100 100),Z950⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u92 Z3098 92),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1582,(R Z3916 u100 100),Z1582,Z1582⟩⟩,⟨⟨Z541,(R u110 (R u101 Z2304 101) 110),Z4029,Z541⟩,⟨Z1054,Z2688,Z4134,Z1054⟩,⟨(R u92 Z1425 92),Z3386,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3944,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u110 (R u101 Z1936 101) 110),Z3972,(R u65 Z25 65)⟩,⟨(R u71 Z749 71),Z2420,Z4057,(R u71 Z749 71)⟩,⟨Z1182,(R u126 Z2799 126),Z1182,Z1182⟩,⟨(R Z1498 u125 125),Z3615,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z293,(R (R Z2143 u46 46) u58 58),Z3993,Z293⟩,⟨Z879,Z2570,(R Z4080 u100 100),Z879⟩,⟨(R u121 Z1265 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z1536 126),Z3868,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨Z452,Z2239,Z4014,Z452⟩,⟨Z966,Z2657,Z4114,Z966⟩,⟨Z1341,Z3257,Z1341,Z1341⟩,⟨Z1590,Z3924,Z1590,Z1590⟩⟩,⟨⟨(R Z572 u28 28),(R u101 Z2320 101),Z4035,(R Z572 u28 28)⟩,⟨Z1076,(R u101 Z2736 101),(R Z4140 u48 48),Z1076⟩,⟨(R u92 Z1429 92),Z3437,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1712,Z3950,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u101 (R u71 Z1997 71) 101),Z3979,(R u65 Z33 65)⟩,⟨Z770,(R u110 Z2462 110),Z4062,Z770⟩,⟨Z1196,(R u120 Z2841 120),Z1196,Z1196⟩,⟨Z1502,Z3707,Z1502,Z1502⟩⟩,⟨⟨(R u71 Z322 71),Z2201,Z3999,(R u71 Z322 71)⟩,⟨Z895,(R Z2593 u122 122),Z4092,Z895⟩,⟨(R u121 Z1274 121),(R u59 (R u57 Z3003 57) 59),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z1545 126),Z3898,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z477,Z2255,Z4019,Z477⟩,⟨(R Z994 u28 28),(R u120 Z2674 120),Z4121,(R Z994 u28 28)⟩,⟨(R u92 Z1373 92),(R (R Z3261 u125 125) u128 128),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z1595,Z3933,Z1595,Z1595⟩⟩,⟨⟨Z605,(R u126 (R u110 Z2365 110) 126),Z4041,Z605⟩,⟨Z1121,Z2753,Z4146,Z1121⟩,⟨(R u92 Z1435 92),Z3509,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R Z1761 u100 100),Z3954,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2059 u100 100),Z3983,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R u121 Z2516 121),Z4069,(R u65 Z847 65)⟩,⟨(R u120 Z1217 120),(R u120 Z2886 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1508,Z3763,Z1508,Z1508⟩⟩,⟨⟨(R u7 Z335 7),(R Z2221 u123 123),Z4004,(R u7 Z335 7)⟩,⟨Z914,(R Z2641 u123 123),Z4102,Z914⟩,⟨(R u121 Z1280 121),(R u59 (R u57 Z3013 57) 59),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1555,Z3906,Z1555,Z1555⟩⟩,⟨⟨Z519,Z2262,Z4025,Z519⟩,⟨Z1019,(R u120 Z2680 120),Z4130,Z1019⟩,⟨(R u92 Z1421 92),Z3337,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z1604,Z3940,Z1604,Z1604⟩⟩,⟨⟨(R Z647 u69 69),(R u126 (R u110 Z2371 110) 126),Z4045,(R Z647 u69 69)⟩,⟨Z1128,(R u126 Z2788 126),(R Z4152 u48 48),Z1128⟩,⟨(R u92 Z1439 92),Z3530,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u101 Z1895 101),Z3961,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 Z1911 37),Z3967,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),Z2411,(R Z4053 u100 100),(R u71 Z742 71)⟩,⟨(R u71 Z1172 71),(R u120 Z2795 120),Z4161,(R u71 Z1172 71)⟩,⟨Z1475,Z3569,Z1475,Z1475⟩⟩,⟨⟨Z264,Z2117,Z3990,Z264⟩,⟨Z864,(R (R Z2562 u49 49) u58 58),Z4074,Z864⟩,⟨(R u120 Z1227 120),(R (R u120 Z2911 120) u128 128),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u126 Z1533 126),Z3823,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨(R u65 Z424 65),Z2232,(R Z4010 u48 48),(R u65 Z424 65)⟩,⟨Z952,Z2647,(R Z4109 u100 100),Z952⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1583,Z3920,Z1583,Z1583⟩⟩,⟨⟨Z546,(R u110 (R u101 Z2307 101) 110),Z4031,Z546⟩,⟨Z1058,(R u120 Z2691 120),Z4135,Z1058⟩,⟨(R u92 Z1426 92),Z3427,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3945,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 Z1937 101),(R Z3973 u48 48),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z2427,(R Z4058 u48 48),(R u71 Z751 71)⟩,⟨Z1184,(R u120 Z2833 120),Z1184,Z1184⟩,⟨(R Z1499 u125 125),Z3616,(R Z1499 u125 125),(R Z1499 u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u110 Z2154 110),Z3994,(R u7 (R Z317 u5 5) 7)⟩,⟨Z882,(R Z2588 u122 122),Z4086,Z882⟩,⟨(R u121 Z1268 121),(R u59 (R u57 Z3000 57) 59),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z1539 126),Z3875,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨Z453,Z2250,Z4016,Z453⟩,⟨Z970,Z2662,Z4115,Z970⟩,⟨(R u92 Z1369 92),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z1591,(R Z3926 u48 48),Z1591,Z1591⟩⟩,⟨⟨(R u92 Z575 92),(R u126 (R u110 Z2358 110) 126),Z4037,(R u92 Z575 92)⟩,⟨Z1078,(R u101 Z2742 101),Z4141,Z1078⟩,⟨(R u92 Z1430 92),Z3439,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z1726,Z3951,Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u71 Z1999 71) 101),Z3980,(R (R u65 Z34 65) u69 69)⟩,⟨Z795,(R u110 Z2463 110),Z4064,Z795⟩,⟨Z1199,Z2843,Z1199,Z1199⟩,⟨Z1503,Z3708,Z1503,Z1503⟩⟩,⟨⟨(R u71 Z331 71),(R Z2217 u123 123),Z4000,(R u71 Z331 71)⟩,⟨Z902,Z2594,Z4094,Z902⟩,⟨(R u121 Z1276 121),(R u59 (R u57 Z3010 57) 59),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z1546 126),Z3900,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z481,Z2256,Z4021,Z481⟩,⟨(R Z996 u28 28),Z2675,Z4123,(R Z996 u28 28)⟩,⟨Z1378,Z3319,Z1378,Z1378⟩,⟨Z1597,Z3934,Z1597,Z1597⟩⟩,⟨⟨Z628,(R u126 (R u110 Z2367 110) 126),Z4042,Z628⟩,⟨Z1123,(R u126 (R u120 Z2781 120) 126),(R Z4147 u48 48),Z1123⟩,⟨(R u92 Z1436 92),Z3510,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R Z1813 u100 100),Z3955,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2093 121),Z3984,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),(R u121 Z2519 121),Z4070,(R u65 Z849 65)⟩,⟨Z1220,(R (R u120 Z2906 120) u128 128),Z1220,Z1220⟩,⟨Z1511,Z3776,Z1511,Z1511⟩⟩,⟨⟨(R u71 Z367 71),(R Z2222 u123 123),(R Z4005 u100 100),(R u71 Z367 71)⟩,⟨Z915,(R Z2642 u123 123),(R Z4104 u100 100),Z915⟩,⟨Z1282,(R u59 (R u57 Z3014 57) 59),Z1282,Z1282⟩,⟨Z1557,Z3908,Z1557,Z1557⟩⟩,⟨⟨Z529,Z2265,Z4026,Z529⟩,⟨Z1023,Z2682,Z4131,Z1023⟩,⟨(R u92 Z1422 92),Z3339,(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z1606,Z3941,Z1606,Z1606⟩⟩,⟨⟨Z652,(R u126 (R u110 Z2372 110) 126),Z4047,Z652⟩,⟨(R u71 Z1163 71),(R u126 (R u120 Z2790 120) 126),Z4153,(R u71 Z1163 71)⟩,⟨(R u92 Z1440 92),Z3534,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u101 Z1896 101),Z3962,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u110 (R u101 Z1933 101) 110),Z3970,(R u65 Z22 65)⟩,⟨(R u71 Z745 71),Z2414,Z4055,(R u71 Z745 71)⟩,⟨(R u71 Z1174 71),(R u126 Z2796 126),Z4166,(R u71 Z1174 71)⟩,⟨(R Z1495 u125 125),Z3570,(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z2140 u41 41) u46 46) u58 58),Z3991,(R Z270 u5 5)⟩,⟨Z875,(R (R Z2563 u49 49) u58 58),Z4076,Z875⟩,⟨(R u120 Z1228 120),(R u121 Z2943 121),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1534,Z3830,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z427 65),Z2237,Z4011,(R u65 Z427 65)⟩,⟨Z958,Z2650,(R Z4111 u100 100),Z958⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1586,Z3921,Z1586,Z1586⟩⟩,⟨⟨(R Z569 u28 28),(R u110 (R u101 Z2311 101) 110),Z4033,(R Z569 u28 28)⟩,⟨(R Z1070 u69 69),(R Z2697 u100 100),Z4137,(R Z1070 u69 69)⟩,⟨(R u92 Z1427 92),Z3433,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3947,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u110 (R u101 Z1939 101) 110),Z3975,(R u65 Z31 65)⟩,⟨Z758,Z2430,Z4059,Z758⟩,⟨Z1187,(R u120 Z2834 120),Z1187,Z1187⟩,⟨Z1500,Z3619,Z1500,Z1500⟩⟩,⟨⟨(R u71 Z320 71),(R Z2167 u122 122),Z3996,(R u71 Z320 71)⟩,⟨Z884,(R Z2589 u122 122),Z4088,Z884⟩,⟨(R u121 Z1270 121),(R u59 (R u57 Z3001 57) 59),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z1541 126),Z3881,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨Z456,Z2252,Z4017,Z456⟩,⟨(R Z991 u28 28),Z2663,Z4117,(R Z991 u28 28)⟩,⟨(R u92 Z1370 92),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z1592,Z3928,Z1592,Z1592⟩⟩,⟨⟨Z594,(R u110 Z2359 110),(R Z4038 u100 100),Z594⟩,⟨Z1098,(R u101 Z2745 101),Z4142,Z1098⟩,⟨(R u92 Z1431 92),Z3456,(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨Z1728,Z3952,Z1728,Z1728⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 (R u71 Z2000 71) 101),Z3981,(R u65 Z71 65)⟩,⟨Z803,(R u110 Z2472 110),Z4066,Z803⟩,⟨(R u120 Z1212 120),Z2847,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1505,Z3713,Z1505,Z1505⟩⟩,⟨⟨(R u71 Z332 71),(R Z2219 u123 123),Z4001,(R u71 Z332 71)⟩,⟨Z905,Z2626,Z4097,Z905⟩,⟨(R u121 Z1277 121),(R u59 (R u57 Z3011 57) 59),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1553,Z3902,Z1553,Z1553⟩⟩,⟨⟨Z487,Z2259,(R Z4022 u100 100),Z487⟩,⟨(R u92 Z1001 92),Z2677,Z4126,(R u92 Z1001 92)⟩,⟨Z1379,Z3331,Z1379,Z1379⟩,⟨Z1598,Z3938,Z1598,Z1598⟩⟩,⟨⟨Z631,(R u126 (R u110 Z2369 110) 126),(R Z4043 u48 48),Z631⟩,⟨Z1126,(R u120 Z2783 120),(R Z4148 u48 48),Z1126⟩,⟨(R u92 Z1437 92),Z3512,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R Z1814 u100 100),Z3957,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2102 121),Z3986,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R u121 Z2525 121),Z4071,(R u65 Z853 65)⟩,⟨(R u120 Z1221 120),(R (R u120 Z2907 120) u128 128),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1512,Z3780,Z1512,Z1512⟩⟩,⟨⟨(R u71 Z370 71),Z2223,Z4007,(R u71 Z370 71)⟩,⟨Z917,(R Z2644 u123 123),(R Z4105 u100 100),Z917⟩,⟨Z1288,(R u59 (R u57 Z3015 57) 59),Z1288,Z1288⟩,⟨Z1580,Z3910,Z1580,Z1580⟩⟩,⟨⟨Z538,Z2268,(R Z4027 u48 48),Z538⟩,⟨Z1028,(R u120 Z2684 120),Z4132,Z1028⟩,⟨(R u92 Z1423 92),Z3373,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z1627 u28 28),Z3942,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨(R Z675 u46 46),(R u126 (R u110 Z2374 110) 126),Z4049,(R Z675 u46 46)⟩,⟨(R u71 Z1167 71),(R u120 Z2792 120),Z4155,(R u71 Z1167 71)⟩,⟨(R u92 Z1441 92),Z3564,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u101 Z1898 101),Z3963,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1862843 ok1862843)
