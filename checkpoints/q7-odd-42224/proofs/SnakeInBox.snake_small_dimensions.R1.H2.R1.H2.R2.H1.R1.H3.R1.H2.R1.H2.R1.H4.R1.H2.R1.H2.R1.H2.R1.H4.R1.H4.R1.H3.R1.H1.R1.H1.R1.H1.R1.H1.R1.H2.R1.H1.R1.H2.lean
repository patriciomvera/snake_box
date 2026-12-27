import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3490067) (lf 141839281831940) (lf 141839281831940)) (lf 87650737709102135901454371) (lf 8389140525) (lf 7181475939)) (node (node (lf 2214731785) (lf 3350935) (lf 2214731785) (lf 2214731785)) (lf 1035927981531652258) (lf 1892551) (lf 7449976939)) (node (node (lf 30238650327059) (lf 3359083) (lf 30238650327059) (lf 30238650327059)) (lf 3288719399) (lf 14698569875) (lf 131957436268718)) (node (node (lf 990879889489084556) (lf 138549740404776) (lf 990879889489084556) (lf 990879889489084556)) (lf 3959840787) (lf 53332555702301) (lf 8255266875))) (node (node (node (lf 13221568645) (lf 3375389) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 34638576148511) (lf 55531981545509)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (lf 10920940892388331913224) (lf 181426532859980) (lf 68726792478765)) (node (node (lf 13745439023113) (lf 3457393) (lf 13745439023113) (lf 13745439023113)) (lf 16040452263) (lf 990910679573217476) (lf 132507192107217)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (lf 12148162708) (lf 139103322218701) (lf 8255299679))) (node (node (node (lf 10268778629) (lf 3457321) (lf 10268778629) (lf 10268778629)) (lf 125906229469349) (lf 860289795624386718) (lf 1892455)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (lf 10994520702001000833058) (lf 14832771277) (lf 132507057873069)) (node (node (lf 972861642219094152) (lf 3441021) (lf 972861642219094152) (lf 972861642219094152)) (lf 62126769446953) (lf 15101272277) (lf 1007699)) (node (node (lf 35736342732817) (lf 126459138850916) (lf 35736342732817) (lf 35736342732817)) (lf 1107989974220161190) (lf 1576312652513886238) (lf 141303352131776))) (node (node (node (lf 95118293082253) (lf 3506485) (lf 95118293082253) (lf 95118293082253)) (lf 56628540203047) (lf 55531042021381) (lf 62129454243941)) (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (lf 3288703013) (lf 15101206733) (lf 9298240007368015970476)) (node (node (lf 120409073901723) (lf 125354526933016) (lf 120409073901723) (lf 120409073901723)) (lf 132504104607917) (lf 14832853147) (lf 1126035161941164210)) (node (lf 88521223381137) (lf 1126002723126591642) (lf 12986944728738600452128) (lf 3211529)))) (node (node (node (node (lf 10872832132) (lf 3277079) (lf 10872832132) (lf 10872832132)) (lf 15235063971) (lf 8389042205) (lf 15504023779)) (node (node (lf 5436088337) (lf 3473729) (lf 5436088337) (lf 5436088337)) (lf 57727112241189) (lf 15638143175) (lf 16040960235)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 4228243495) (lf 51132995624981) (lf 62129856946225)) (node (node (lf 2214846487) (lf 138550008840236) (lf 2214846487) (lf 2214846487)) (lf 12148170899) (lf 105180088500219139439820828) (lf 16846250171))) (node (node (node (lf 13221666949) (lf 3359007) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 4228309039) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (lf 1044931881915957412) (lf 15705260236) (lf 68727060930637)) (node (node (lf 48930482233353) (lf 3359091) (lf 48930482233353) (lf 48930482233353)) (lf 26941189365801) (lf 990910679573102740) (lf 141303419347153)) (node (node (lf 12819095703) (lf 138550679928886) (lf 12819095703) (lf 12819095703)) (lf 1499191) (lf 121510330736797) (lf 1720442135784570974))) (node (node (node (lf 11342585993) (lf 3309867) (lf 11342585993) (lf 11342585993)) (lf 125905692565637) (lf 1441187619047604256) (lf 108203214782563847118569510)) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (lf 102816082665643) (lf 13758931085) (lf 139104396091621)) (node (node (lf 32437673615379) (lf 3359103) (lf 32437673615379) (lf 32437673615379)) (lf 91882494582086001678942224) (lf 1777817) (lf 679987)) (node (node (lf 53328528744465) (lf 131956831289446) (lf 53328528744465) (lf 53328528744465)) (lf 9076653868811560468630) (lf 14967070879) (lf 3227907))) (node (node (node (lf 112710479093893) (lf 3424567) (lf 112710479093893) (lf 112710479093893)) (lf 100616656707747) (lf 15369609413) (lf 1621357445551783976)) (node (node (lf 99516339626117) (lf 3391845) (lf 99516339626117) (lf 99516339626117)) (lf 97318390292645) (lf 16175079633) (lf 62129856929839)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (lf 132503030800529) (lf 14698569883) (lf 7986798647)) (node (lf 123705863938193) (lf 4362559517) (lf 141302345490593) (lf 3326221)))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (lf 8338730055520019054755) (lf 11658900736126495326236) (lf 15504007331)) (node (node (lf 11879456909) (lf 3178821) (lf 11879456909) (lf 11879456909)) (lf 26940786647049) (lf 1044953874766020804) (lf 15772442795)) (node (node (lf 12282175639) (lf 3211631) (lf 12282175639) (lf 12282175639)) (lf 11879702699) (lf 48933972254741) (lf 62129722499121)) (node (node (lf 6375596059) (lf 116560312827956) (lf 6375596059) (lf 6375596059)) (lf 12550824099) (lf 139103322218715) (lf 141304224768237))) (node (node (node (lf 22541129293829) (lf 3424547) (lf 22541129293829) (lf 22541129293829)) (lf 125905424130211) (lf 106115691405487) (lf 13134568224772871192612)) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1044931881915941000) (lf 7315529805) (lf 68726792429613)) (node (node (lf 10330573015638421454856) (lf 3539315) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 62125695688745) (lf 1108007568621060294) (lf 9445818464107209818288)) (node (node (lf 18144022470681) (lf 126456722931776) (lf 18144022470681) (lf 18144022470681)) (lf 11437512784544503578662) (lf 8265136760400524181660) (lf 1720439936224313406))) (node (node (node (lf 15944059559941) (lf 3457327) (lf 15944059559941) (lf 15944059559941)) (lf 8412526040113556504708) (lf 140750441922736) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 3244383) (lf 86321931657363) (lf 86321931657363)) (lf 102816082649251) (lf 8707854109071898083468) (lf 139104396091565)) (node (node (lf 10404369013426501156891) (lf 3473791) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 132503030849709) (lf 15101272217) (lf 2023635)) (node (node (lf 87046200935750735069642768) (lf 138554572243056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015911211163) (lf 53332690051153) (lf 3326211))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (lf 127005875314855) (lf 15369543813) (lf 16175145191)) (node (node (lf 6641530511650192507012) (lf 3539301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 130304007577765) (lf 6107603027) (lf 7449960551)) (node (node (lf 121506840682651) (lf 98967321215016) (lf 121506840682651) (lf 121506840682651)) (lf 1466419) (lf 53332555817045) (lf 2056315)) (node (lf 123708011454617) (lf 8389091381) (lf 9445746397716005191888) (lf 3260687)))) (node (node (node (node (lf 4630814725) (lf 3195163) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 4362592311) (lf 59930430972003)) (node (node (lf 14027071633) (lf 3162439) (lf 14027071633) (lf 14027071633)) (lf 10920940892388331929636) (lf 1044953874766020744) (lf 68727060930667)) (node (node (lf 12282224791) (lf 3342703) (lf 12282224791) (lf 12282224791)) (lf 11745452199) (lf 12544182333624451366932) (lf 13577312605488510795824)) (node (node (lf 86441664369572614550798358) (lf 131953475846196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 3557072917) (lf 139103053766813) (lf 140754468946156))) (node (node (node (lf 1188972292932182020) (lf 3326247) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 99517413531813) (lf 105015911309487) (lf 1062977070778040484)) (node (node (lf 46730922074131) (lf 3342673) (lf 46730922074131) (lf 46730922074131)) (lf 58826892337187) (lf 7315628109) (lf 110016824881924623630434348)) (node (node (lf 119307280490633) (lf 3219847) (lf 119307280490633) (lf 119307280490633)) (lf 35737416605713) (lf 1108007568620961942) (lf 974947)) (node (node (lf 53330676293663) (lf 1736788) (lf 53330676293663) (lf 53330676293663)) (lf 93696104730988573316399126) (lf 9298167940976408625308) (lf 141304224555201))) (node (node (node (lf 42334217674757) (lf 3375413) (lf 42334217674757) (lf 42334217674757)) (lf 30239724216359) (lf 140750441808032) (lf 9076843046387410583718)) (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 1053944579064422562) (lf 62127843418129) (lf 130307497500845)) (node (node (lf 102814874558611) (lf 92369177608216) (lf 102814874558611) (lf 102814874558611)) (lf 106114751766697) (lf 104576584825608357357961242) (lf 2056371)) (node (lf 123705863954589) (lf 855786745484361882) (lf 53332555800657) (lf 3482023))) (node (node (node (lf 1433759) (lf 3244349) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 125908377182341) (lf 132506789388457)) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (lf 1062946280693907596) (lf 14698586323) (lf 132507192090855)) (node (node (lf 88521223348365) (lf 125355600674856) (lf 88521223348365) (lf 88521223348365)) (lf 3557187603) (lf 53332555767885) (lf 8389615675)) (node (lf 8265006124671624741008) (lf 4362510381) (lf 9445746397715736690848) (lf 3457297))))) (node (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 8389140509) (lf 6778806307)) (node (node (lf 3288473609) (lf 3375425) (lf 3288473609) (lf 3288473609)) (lf 1384489) (lf 15637995717) (lf 7315742763)) (node (node (lf 1252017190694215698) (lf 3441003) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 4228259887) (lf 1744981) (lf 131957436235950)) (node (node (lf 990878240020267148) (lf 100067101294636) (lf 990878240020267148) (lf 990878240020267148)) (lf 12282405043) (lf 68725987057693) (lf 16980599019))) (node (node (node (lf 10000375941) (lf 3391773) (lf 10000375941) (lf 10000375941)) (lf 29139809902597) (lf 4228341815) (lf 59930430971973)) (node (node (lf 5570224147) (lf 3195211) (lf 5570224147) (lf 5570224147)) (lf 97318121824421) (lf 1794253) (lf 68727060930661)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (lf 16040583343) (lf 990910679573217428) (lf 132507192107185)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 99517749035156) (lf 123709890863261) (lf 7986864191))) (node (node (node (lf 11342520453) (lf 3522857) (lf 11342520453) (lf 11342520453)) (lf 125905424130181) (lf 1581121) (lf 108203214782563847118798918)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (lf 10994736874783114616866) (lf 15906513101) (lf 139104127639781)) (node (node (lf 972865490711134344) (lf 3473789) (lf 972865490711134344) (lf 972865490711134344)) (lf 62125695639569) (lf 1777877) (lf 1007667)) (node (node (lf 53328528777233) (lf 131956697071716) (lf 53328528777233) (lf 53328528777233)) (lf 1107989974220161174) (lf 15101321435) (lf 3162371))) (node (node (node (lf 112710479126669) (lf 3522869) (lf 112710479126669) (lf 112710479126669)) (lf 10847144907794660253730) (lf 1459212463857246212) (lf 57731273498665)) (node (node (lf 99516071190661) (lf 3514795) (lf 99516071190661) (lf 99516071190661)) (lf 3288702989) (lf 16174948557) (lf 1957999)) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (lf 132503030833297) (lf 14967070931) (lf 2023543)) (node (lf 106113677893785) (lf 9224227823600260169882) (lf 12986944728738332016672) (lf 3227913)))) (node (node (node (node (lf 1089541) (lf 3326231) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 8388976669) (lf 15772459235)) (node (node (lf 5436219409) (lf 3506497) (lf 5436219409) (lf 5436219409)) (lf 26940786663433) (lf 14564253833) (lf 15906726115)) (node (node (lf 10268893331) (lf 3195245) (lf 10268893331) (lf 10268893331)) (lf 7449468967) (lf 46734814781461) (lf 62129856913489)) (node (node (lf 4228128799) (lf 100067638165556) (lf 4228128799) (lf 4228128799)) (lf 12550856883) (lf 105181121531399715726917660) (lf 16846119099))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 4228309023) (lf 13134568226422340206660)) (node (node (lf 12013707411) (lf 3342667) (lf 12013707411) (lf 12013707411)) (lf 8560081976655523119240) (lf 1679437) (lf 68727060930605)) (node (node (lf 10330320810210796666888) (lf 3391859) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416622125) (lf 14967054487) (lf 9445818464107210014928)) (node (node (lf 14966579351) (lf 1523770) (lf 14966579351) (lf 14966579351)) (lf 30239992635415) (lf 139103053717661) (lf 1720442135784570942))) (node (node (node (lf 11342651529) (lf 3326251) (lf 11342651529) (lf 11342651529)) (lf 125906229436549) (lf 141300197744817) (lf 108203214782563297027211302)) (node (node (lf 46731190509573) (lf 3391835) (lf 46731190509573) (lf 46731190509573)) (lf 102815948431523) (lf 15906611405) (lf 132507057823949)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (lf 91882494649641645491191824) (lf 15101272277) (lf 13651140118577370775602)) (node (node (lf 53330676293657) (lf 1884262) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 123160269373598) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 3473719) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774371) (lf 13758931077) (lf 132506789404901)) (node (node (lf 117108525670533) (lf 3424613) (lf 117108525670533) (lf 117108525670533)) (lf 97318390292621) (lf 15101206673) (lf 7584211047)) (node (node (lf 85837127537679366701088780) (lf 102265050841116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 132504104607889) (lf 16846119067) (lf 2023655)) (node (lf 123708011454621) (lf 8389140539) (lf 141302345474265) (lf 3162383)))) (node (node (node (node (lf 2483134469) (lf 3473689) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 11658900732827557789724) (lf 15772442787)) (node (node (lf 10805715081) (lf 3195205) (lf 10805715081) (lf 10805715081)) (lf 57727112224777) (lf 972891882010476680) (lf 9224444023324234498218)) (node (node (lf 100615985488019) (lf 3244399) (lf 100615985488019) (lf 100615985488019)) (lf 11879702695) (lf 51132995510293) (lf 62129454063665)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 12550824083) (lf 123709890977949) (lf 141304224768221))) (node (node (node (lf 22541666164741) (lf 3522851) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499043) (lf 106115691405471) (lf 13134568226422339960868)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (lf 1400875) (lf 5436448781) (lf 59930162339885)) (node (node (lf 10330573015638421438472) (lf 3252619) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 62126769446959) (lf 999917878626533526) (lf 9445818464106941382832)) (node (node (lf 53328528793629) (lf 131954281152576) (lf 53328528793629) (lf 53328528793629)) (lf 11437512784544503578646) (lf 9298167940976811344028) (lf 14093861976347205419070))) (node (node (node (lf 24740152582149) (lf 3178801) (lf 24740152582149) (lf 24740152582149)) (lf 1368103) (lf 140750441922720) (lf 9076870068535266394310)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 129205167055019) (lf 1712209) (lf 132507057627309)) (node (node (lf 10404369013426501148690) (lf 3506559) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106114751783081) (lf 1794139) (lf 2023603)) (node (node (lf 87046201075363972919820304) (lf 2064508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 138001528610971) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 148437157003280) (lf 3391803) (lf 148437157003280) (lf 148437157003280)) (lf 100617059360931) (lf 125908377247941) (lf 132506789404841)) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 130303739076749) (lf 5704933395) (lf 7449960495)) (node (node (lf 86322065875085) (lf 100066832859176) (lf 86322065875085) (lf 86322065875085)) (lf 3691421747) (lf 68725987057755) (lf 1024123)) (node (lf 123708011454609) (lf 3959791645) (lf 8302034753247350751392) (lf 3293455)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3244315) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275619) (lf 4362592303) (lf 57731139264581)) (node (node (lf 7674638256168252833928) (lf 3211591) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347790445215167578120) (lf 1044953874766004360) (lf 62129722712109)) (node (node (lf 819742003801809042) (lf 3375473) (lf 819742003801809042) (lf 819742003801809042)) (lf 12819226795) (lf 12544200348022960848916) (lf 13577312605488242360368)) (node (node (lf 10805829787) (lf 1474612) (lf 10805829787) (lf 10805829787)) (lf 1387137825643986964) (lf 123709890928845) (lf 140754468946140))) (node (node (node (lf 92918464454789) (lf 3375401) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552453) (lf 105015911309471) (lf 1044961022799544484)) (node (node (lf 46731190509587) (lf 3227987) (lf 46731190509587) (lf 46731190509587)) (lf 58827831877675) (lf 7315496973) (lf 110016824868412175078228012)) (node (node (lf 720660063086346376) (lf 3375485) (lf 720660063086346376) (lf 720660063086346376)) (lf 62126769446957) (lf 1108007568218308758) (lf 974931)) (node (node (lf 18143888220177) (lf 138552693194836) (lf 18143888220177) (lf 18143888220177)) (lf 105015642742935) (lf 1826911) (lf 141303419248833))) (node (node (node (lf 9887797112474236461060) (lf 3391797) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628003282983) (lf 1613893) (lf 9076870068535266164902)) (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 1417261) (lf 62128917192721) (lf 139104127393965)) (node (node (lf 120407060603027) (lf 94568200896536) (lf 120407060603027) (lf 120407060603027)) (lf 97318390276241) (lf 14967087323) (lf 1859795)) (node (lf 106113677910169) (lf 1126004372998078634) (lf 53332555735073) (lf 3514795))) (node (node (node (lf 11678236816) (lf 3277117) (lf 11678236816) (lf 11678236816)) (lf 819750800968704162) (lf 1026937276964839556) (lf 15638241449)) (node (node (lf 17044108140563) (lf 3506535) (lf 17044108140563) (lf 17044108140563)) (lf 1062944631225090188) (lf 14295916691) (lf 132507192058031)) (node (node (lf 121506572181645) (lf 126455112319016) (lf 121506572181645) (lf 121506572181645)) (lf 3959873587) (lf 68725987057749) (lf 1007723)) (node (lf 8265006124671490523280) (lf 4362510365) (lf 9445746396616225063072) (lf 3490065))))) (node (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 3557138461) (lf 7181492323)) (node (node (lf 5435957257) (lf 3408193) (lf 5435957257) (lf 5435957257)) (lf 26940786663461) (lf 13356277897) (lf 7449960547)) (node (node (lf 1252030385236402194) (lf 3457387) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 7449485359) (lf 51133264076883) (lf 131407344877742)) (node (node (lf 990879889489035404) (lf 102266124582956) (lf 990879889489035404) (lf 990879889489035404)) (lf 12550840499) (lf 68725718556749) (lf 16980599003))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 4228341807) (lf 59930430971941)) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 128104447402149) (lf 1925325) (lf 62129722662989)) (node (node (lf 48929945346057) (lf 3506545) (lf 48929945346057) (lf 48929945346057)) (lf 8781505959783715651750) (lf 972894631594852500) (lf 141303419363537)) (node (node (lf 12819095707) (lf 131953610063926) (lf 12819095707) (lf 12819095707)) (lf 99517749035156) (lf 139103322218653) (lf 7986733119))) (node (node (node (lf 92919001391241) (lf 3195179) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499013) (lf 4362592305) (lf 108203214782563847118798886)) (node (node (lf 29138736029701) (lf 3490133) (lf 29138736029701) (lf 29138736029701)) (lf 10994736881380318609451) (lf 14832738501) (lf 130307900350637)) (node (node (lf 972865490711117960) (lf 3506557) (lf 972865490711117960) (lf 972865490711117960)) (lf 62126769446929) (lf 14564368537) (lf 811091)) (node (node (lf 53330676293661) (lf 1867876) (lf 53330676293661) (lf 53330676293661)) (lf 1107986125593821334) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 3359031) (lf 112711552868493) (lf 112711552868493)) (lf 10847144912193109418018) (lf 1459221259950268420) (lf 62129454243881)) (node (node (lf 117108257235077) (lf 3539297) (lf 117108257235077) (lf 117108257235077)) (lf 7315267629) (lf 14027432081) (lf 62129856929895)) (node (node (lf 981871590655615122) (lf 1245208) (lf 981871590655615122) (lf 981871590655615122)) (lf 106114751733905) (lf 16846151899) (lf 974951)) (node (lf 123705863938201) (lf 4362559541) (lf 12986944727638820388896) (lf 3326217)))) (node (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (lf 12013854883) (lf 11658630516849915559964) (lf 15369789603)) (node (node (lf 82209907429036952849055752) (lf 3522881) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57727649128487) (lf 14027366537) (lf 15906726059)) (node (node (lf 100615985504407) (lf 3309933) (lf 100615985504407) (lf 100615985504407)) (lf 7449600047) (lf 51133264076869) (lf 62129856913457)) (node (node (lf 6375612447) (lf 102266661453876) (lf 6375612447) (lf 6375612447)) (lf 12282388643) (lf 105181121517887267174711324) (lf 2072701))) (node (node (node (lf 7231862348606289805445) (lf 3178785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552483) (lf 96111964126363120197550110) (lf 13134568226422340206628)) (node (node (lf 14161191059) (lf 3391821) (lf 14161191059) (lf 14161191059)) (lf 1044928033423917192) (lf 5436448837) (lf 62129722466349)) (node (node (lf 10330573015638421454868) (lf 3424627) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 62125695688749) (lf 14161600663) (lf 9445818464107210014896)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 34638307581975) (lf 139103053652125) (lf 1720442135784439870))) (node (node (node (lf 756688309946753156) (lf 3391789) (lf 756688309946753156) (lf 756688309946753156)) (lf 8412490009117514285188) (lf 141300197744801) (lf 128108608643271)) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (lf 129204227498147) (lf 14832738445) (lf 132507057823917)) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 97318524526761) (lf 123709622493337) (lf 2056439)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 4228341803) (lf 1843297) (lf 3260675))) (node (node (node (lf 918820095555379332) (lf 3506487) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059377319) (lf 15369674949) (lf 15638257893)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 130303739125925) (lf 16174948497) (lf 62129856897071)) (node (node (lf 88521223397525) (lf 1277980) (lf 88521223397525) (lf 88521223397525)) (lf 8855234388183685070992) (lf 9224371956933029675162) (lf 16577781943)) (node (lf 106113677861009) (lf 3959857197) (lf 141302345474257) (lf 3211535)))) (node (node (node (node (lf 2483200005) (lf 3490073) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 1564735) (lf 1053968771944571042)) (node (node (lf 11879456905) (lf 3227973) (lf 11879456905) (lf 11879456905)) (lf 57727649128457) (lf 1044949476048404616) (lf 1941613)) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (lf 12819243183) (lf 12544200349672429731908) (lf 13577312605488510992464)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 1482805) (lf 139103053766869) (lf 141304224653533))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 106115691372719) (lf 130307497681061)) (node (node (lf 15944596496403) (lf 3244369) (lf 15944596496403) (lf 15944596496403)) (lf 25841543503907) (lf 6241755205) (lf 68726792233005)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (lf 35737416605737) (lf 1108007568621060246) (lf 9445818463007429755056)) (node (node (lf 35736342749209) (lf 1572928) (lf 35736342749209) (lf 35736342749209)) (lf 11437512780695877238806) (lf 9298167940976811278492) (lf 141304224686305))) (node (node (node (lf 42333143965709) (lf 3211569) (lf 42333143965709) (lf 42333143965709)) (lf 30239321546787) (lf 1153027620231053472) (lf 9076870068535266394278)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 129205167022243) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 3539327) (lf 87421711769747) (lf 87421711769747)) (lf 132503030849705) (lf 6376104027) (lf 2056419)) (node (lf 88521357631641) (lf 102816351084699) (lf 53332690018385) (lf 3424517))) (node (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (lf 127005338427555) (lf 117111747289221) (lf 15638257833)) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 792728653582860428) (lf 1522266157712302098) (lf 7449927727)) (node (node (lf 121506572230805) (lf 105564391079976) (lf 121506572230805) (lf 121506572230805)) (lf 3959857203) (lf 53332555816989) (lf 8389615723)) (node (lf 8264866511433774596240) (lf 8389091373) (lf 9445746397716005191840) (lf 3326223)))) (node (node (node (node (lf 10000343173) (lf 3277083) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 4362592287) (lf 59930162520133)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (lf 10920940888539839889416) (lf 876621) (lf 68726792478821)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (lf 16040452267) (lf 12544200349672429617172) (lf 13577312604388730732592)) (node (node (lf 10805829783) (lf 102266795671606) (lf 10805829783) (lf 10805829783)) (lf 99517816152213) (lf 139103322218709) (lf 139105000063196))) (node (node (node (lf 9731907717) (lf 3408169) (lf 9731907717) (lf 9731907717)) (lf 125905692598437) (lf 864796144299262110) (lf 1062975421309026468)) (node (node (lf 46732801122323) (lf 3375445) (lf 46732801122323) (lf 46732801122323)) (lf 32438747488291) (lf 100344827939109294114897932) (lf 132507057873125)) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 62125695672337) (lf 1777753) (lf 974899)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 135802505322663) (lf 6510338139) (lf 141304157569248))) (node (node (node (lf 9887797121270329483268) (lf 3424565) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540153895) (lf 55531042086981) (lf 9076870067985174806694)) (node (node (lf 86321931657349) (lf 3440993) (lf 86321931657349) (lf 86321931657349)) (lf 26941055131685) (lf 1513262256791060496) (lf 9298240007368016167116)) (node (node (lf 120409073885339) (lf 102264782405656) (lf 120409073885339) (lf 120409073885339)) (lf 132503030833321) (lf 14832853203) (lf 1859763)) (node (lf 123705863954585) (lf 1126004372998078618) (lf 12986944728738600517712) (lf 3547567))) (node (node (node (lf 1187857) (lf 3326269) (lf 1187857) (lf 1187857)) (lf 1035923583082487970) (lf 1630279) (lf 16175145129)) (node (node (lf 30238247673875) (lf 3539303) (lf 30238247673875) (lf 30238247673875)) (lf 1062946280693858444) (lf 1794259) (lf 131407411994799)) (node (node (lf 720662262378037388) (lf 131952670539816) (lf 720662262378037388) (lf 720662262378037388)) (lf 3691405347) (lf 53332555767837) (lf 1007707)) (node (lf 1335331) (lf 8389140533) (lf 1859683) (lf 3358995))))) (node (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 8389042221) (lf 6913024035)) (node (node (lf 3288604689) (lf 3440961) (lf 3288604689) (lf 3288604689)) (lf 22542605918217) (lf 14564335815) (lf 109412288176133265261609002)) (node (node (lf 87421443301523) (lf 3506539) (lf 87421443301523) (lf 87421443301523)) (lf 7449468971) (lf 51132995625029) (lf 1974385)) (node (node (lf 1302559) (lf 1409068) (lf 1302559) (lf 1302559)) (lf 12148170915) (lf 68725718556701) (lf 16980598971))) (node (node (node (lf 11074183301) (lf 3522845) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 4228341791) (lf 57731139018789)) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 792726454291169416) (lf 1925339) (lf 62129722662957)) (node (node (lf 18143619751945) (lf 3539313) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 990909030104334484) (lf 141303419347177)) (node (node (lf 14966579355) (lf 1490998) (lf 14966579355) (lf 14966579355)) (lf 12148048020) (lf 139103053717709) (lf 7449862207))) (node (node (node (lf 10268844169) (lf 3244331) (lf 10268844169) (lf 10268844169)) (lf 125906229502117) (lf 4362592289) (lf 108203214755541699262988326)) (node (node (lf 46730922074117) (lf 3539285) (lf 46730922074117) (lf 46730922074117)) (lf 96218878664867) (lf 15906480325) (lf 139104127639725)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 91880723694654925561987088) (lf 1843417) (lf 811059)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 1107989974220062870) (lf 15101321375) (lf 3195139))) (node (node (node (lf 95118293049477) (lf 3408183) (lf 95118293049477) (lf 95118293049477)) (lf 96218610196643) (lf 14295867589) (lf 62129454227497)) (node (node (lf 117110136316053) (lf 3375461) (lf 117110136316053) (lf 117110136316053)) (lf 90673421184014633310388236) (lf 132505178579089) (lf 7584211051)) (node (node (lf 981886983952621714) (lf 94568469331996) (lf 981886983952621714) (lf 981886983952621714)) (lf 132504104607913) (lf 14967070875) (lf 974903)) (node (lf 106113677893777) (lf 4362559533) (lf 141302345490653) (lf 3178765)))) (node (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (lf 15235113123) (lf 11658900736126495391788) (lf 15772475619)) (node (node (lf 10805715085) (lf 3547567) (lf 10805715085) (lf 10805715085)) (lf 57727112241161) (lf 15638143185) (lf 16040943787)) (node (node (lf 10671562903) (lf 3162479) (lf 10671562903) (lf 10671562903)) (lf 91277957943850287122169894) (lf 51133264076821) (lf 62129856716849)) (node (node (lf 2080595991) (lf 105565196386356) (lf 2080595991) (lf 2080595991)) (lf 12282388627) (lf 123709890978005) (lf 1711436586065690716))) (node (node (node (lf 1122313) (lf 3391779) (lf 1122313) (lf 1122313)) (lf 99517145063587) (lf 106115691405495) (lf 13134550210374361710628)) (node (node (lf 10403111059) (lf 3440973) (lf 10403111059) (lf 10403111059)) (lf 1044931881915957384) (lf 6241787981) (lf 68726792429645)) (node (node (lf 10330573011789929414664) (lf 3506547) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35737416622121) (lf 14966907031) (lf 8892402629997261095088)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (lf 11437260579116744491030) (lf 9298167940976811344076) (lf 1720442135247568958))) (node (node (node (lf 1155085) (lf 3440941) (lf 1155085) (lf 1155085)) (lf 8412526037914533249156) (lf 106115624206496) (lf 127008828350631)) (node (node (lf 46732801122309) (lf 3211615) (lf 46732801122309) (lf 46732801122309)) (lf 129205167038635) (lf 15906480269) (lf 139104396091597)) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106114751783085) (lf 14564368537) (lf 2023651)) (node (node (lf 87045020344130017658339344) (lf 1966192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 94905178124557991190806554) (lf 53332690051161) (lf 3285391))) (node (node (node (lf 918828891648401540) (lf 3522871) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338443943) (lf 14295801989) (lf 128108608659625)) (node (node (lf 117110136283269) (lf 3506533) (lf 117110136283269) (lf 117110136283269)) (lf 130303739125901) (lf 1728595) (lf 7584210991)) (node (node (lf 88521223397517) (lf 138548935098396) (lf 88521223397517) (lf 88521223397517)) (lf 8855301943827497287824) (lf 1810525) (lf 2023607)) (node (lf 123705863905425) (lf 3959857181) (lf 141302345441441) (lf 3244303)))) (node (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 4362592315) (lf 1876069)) (node (node (lf 11879587985) (lf 3342661) (lf 11879587985) (lf 11879587985)) (lf 10920688686960707141640) (lf 1044953874094915720) (lf 62129722712165)) (node (node (lf 12282159251) (lf 3309935) (lf 12282159251) (lf 12282159251)) (lf 16040468655) (lf 12544200349672429731860) (lf 13577312605488510992432)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 3557187621) (lf 121510733455517) (lf 1153060609606910172))) (node (node (node (lf 1188963496839159812) (lf 3309863) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 125906229436579) (lf 106115691372703) (lf 1062977070778040516)) (node (node (lf 29138736029715) (lf 3260753) (lf 29138736029715) (lf 29138736029715)) (lf 32438613270563) (lf 7315497029) (lf 110016382146554406048989228)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 62125695672361) (lf 1108004269683425430) (lf 1007735)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 11437512784544503480342) (lf 9298154428528259072156) (lf 141304224686273))) (node (node (node (lf 42334217707533) (lf 3309873) (lf 42334217707533) (lf 42334217707533)) (lf 56627600613411) (lf 1153027620231053472) (lf 8781695141208057757862)) (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 1053937981860438178) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 85772107743256) (lf 102815008792731) (lf 102815008792731)) (lf 132504104607919) (lf 6241869851) (lf 2056403)) (node (lf 106113677910173) (lf 138001260044443) (lf 53332689952801) (lf 3449251))) (node (node (node (lf 1433745) (lf 3195197) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 125907840311429) (lf 16175145189)) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1062946280693907620) (lf 1745107) (lf 13503521126143666995246)) (node (node (lf 121506572230797) (lf 116559507521576) (lf 121506572230797) (lf 121506572230797)) (lf 3557187619) (lf 68725718605909) (lf 8389615707)) (node (lf 8265006124671624773784) (lf 8389091357) (lf 9445746397716005126304) (lf 3375377)))) (node (node (node (node (lf 11074084997) (lf 3326235) (lf 11074084997) (lf 11074084997)) (lf 24741763391493) (lf 34638576148527) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 10920940892388331929608) (lf 876635) (lf 59930565189677)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 12819226791) (lf 119311307530437) (lf 141303419363565)) (node (node (lf 12819112095) (lf 105565330604086) (lf 12819112095) (lf 12819112095)) (lf 12148162724) (lf 123709890928797) (lf 140754468831452))) (node (node (node (lf 92919001325701) (lf 3424553) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063557) (lf 864796144030826654) (lf 1062977070777794724)) (node (node (lf 15944596496389) (lf 3391829) (lf 15944596496389) (lf 15944596496389)) (lf 58827831894059) (lf 14027432133) (lf 139104396091627)) (node (node (lf 972865490711134356) (lf 3416479) (lf 972865490711134356) (lf 972865490711134356)) (lf 35737416572945) (lf 53332287332377) (lf 1007715)) (node (node (lf 53328528777241) (lf 1835104) (lf 53328528777241) (lf 53328528777241)) (lf 855784546461073558) (lf 6510338079) (lf 141304157569216))) (node (node (node (lf 95117487743109) (lf 3473717) (lf 95117487743109) (lf 95117487743109)) (lf 56628540137507) (lf 46734412128261) (lf 1908841)) (node (node (lf 99516339658901) (lf 3473761) (lf 99516339658901) (lf 99516339658901)) (lf 7315234859) (lf 1513271052884082704) (lf 8855504637150434525356)) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (lf 106114751766673) (lf 16846135515) (lf 1728691)) (node (lf 123708011454623) (lf 1126004372998013082) (lf 12986944728738600517664) (lf 3178761))) (node (node (node (lf 5435957261) (lf 3277119) (lf 5435957261) (lf 5435957261)) (lf 1035927981531660455) (lf 2670663) (lf 1925227)) (node (node (lf 30238650343447) (lf 3228009) (lf 30238650343447) (lf 30238650343447)) (lf 1433647) (lf 1728659) (lf 131957436268774)) (node (node (lf 990879889489084564) (lf 1376296) (lf 990879889489084564) (lf 990879889489084564)) (lf 3691405331) (lf 68725987057741) (lf 1007675)) (node (lf 2617548835) (lf 4362444829) (lf 6913040483) (lf 3391763))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24dc3e18000912b24cc44a4b8186021c5a5bfc04b055d1f8e49987e296fb18443b04b7b8d9e1e5a5bcc5370a722dde27e85ca96eb0d642284b73803e0e9a5b8c9f710752dbe266806c915722ac2504b6d870a0e9250ac2250cce0a8242dc53f019215ec0998a1510b52ce62ff866316162ce43164b6b86e60ed25b4c4f70a86148a5b3c59f0a9614a2538c3c507860c7c5384b658d1e1cba245c535091614ea5b1c75b0cb92d861d1875f0a492d7e46e85e496bb15ec28b4b5b8e82145a5acc0ff01fa27aa5abc225117f0dcc1cd485b90b622fc5aac39b0e92145a536c5bb0a752106536884096a7079c53b4b51889e2d3e1af834f00f52d361a3885390a601ca40bc1bf0bc9204649a88108fbb1f7440b47ed8fda01ca5a5c5ff0c852d2607383a0968f105422b4b4581da0e825a1c1a702cd1f663ec884093e31d643a68007014e27c41e2831f07852d060df80c30afa179428b87110e8a18b241fc935107d2cfe12383a4967b19ac31c4a37946e179259dc1170789229645284a0967323a441e4b378eae1d340888536966b14fc0e5812c834702bc0d146518ca21252599c62f0e8a1462598c45b0a392cbe0f18184965b04441e14b2b8cde18e2594c0c90a312c9e0df8132964b11a431b406380c60602591c3670e692c8633e8734963f09a41e04b1d843e0a82453c8cd0f9f12843e788a6963701ac17e441f84b2107c1d84b198eae119c2a18520962f0c6410582d88347068c0b3481591c620524f1c7550c16278c3cb4b1588e218ea4f6c9ed10212c4e16782fa962304441e24b0f8c121dac240866d0cb12c363b4825d07612c2e331825d05312c265528799160f13145534afb8b2a2bea582c38b085e0f72581c0a9160315840b247c580e61fac3e28aff9162137243fc7f1122a21fa57ec09700f52bee27c852695f31824236866d0c752bde12184790c752bd62e184fd0a612bce086807a95e313e4290435586aa01ea577c60b0c6d2bb6072852495d70104237849695d314bc2494ae788ce1482572c36b06ae01ea450c7c511421282571c111090214da570c5ff0c592b7e49c87c695bb1a243808323063a0f6a552c79f0f361afc3678aa495b712045448ad98eb619620fdc76708321bac33289dc83ef07dc03a81fa95af020c04084488f63069c2b385ca8f5f1ec439b87ae95ab1cf43a187ac95a7266c11289c495a32504460c93511812ad61ac8ab4959f1d9c21183b2959b13bc29a4acb904a01ec564c15708760f72412c2c91049213e42782e6958f0c7c1574ac588da18da561c6eb0e292b063aa879c957f1dbc1e14abd890214ea55dc60d0c712ae645184a0904b10e41ed47db8fb6209255bc38307412ad611682a695670b2c1f04ab181c22abe2d584f70a4529de2188a76952f066c1ee83e1033e2a5a556c34d00f52aae3ad8522955313842fd4aa78f062a963c284a895470abc10182b0948f15ec2f248f3948e23ca550c42f07852a7e5098518953b0b2c17b498987f20ff44c44a9b8ebe10541ee4a9987260e440044a97863601ea54ac6eb0c892a4e3048636952308cc1d24a8f8dae18e2411c93f10452a3626384c50f2d2a2e120839e951312043b58536950f13ec2924a8587862a0e3a683dc95030d6411c82b094ff11640cf845094fb11b431d4a7b84d20e341e24a7985ea0bdc267806c94ef10cc03d4a6f84da29bc21a83c78ea60f1a53ac269071a0efa539c31514e3067c03d4a6f886a0efa536c7d910bd209e3ee882694d70d4c03d4a69923a23a649f88e894cf08bc1cf4a65870e0e7a531c38714c308cc1cf44bf8932125c25f847a949f1d6c3068a4f0a49297e2408658903324e440c484d927e213251aca35117d29761c480d30741296e1ac8239054d29663c38a578dae1e6252ac23d054d211649c884494a70e141cf45518aa226fa528c54f1371293e06a800891d724d44754803926e200a526c94911b1292e1c483a0949327cc41d4a479296246a522c4230f592196432894b1019290e03984a10fda290649c88a28a3f1d6c28f863a947f167c2914a3d8f0e28ee2d5879a947316742914a379116238647188e0946b24fc46d4a3389ee14da518c93d123928be4a4891a945b0e2406d83a091ef24d447b486f8fba21ba515c57d038a177a4a4c94b129128a647b8935129d289e3c38760944b068c057811a94471bac38b4a218b761ea250fc5ab0f3928764a78869926a21a250dc6950f31218e3ee8862943313dc2984a1790b6285649f880e942723144304a1181aa13ec291492992521d2a507c07300721fac49b87de941b03b41d24a0b8ed219143a383b4941315bc3c74a0780c20bf23fac89f0fa701cc3e987f4940b018404d4a0384160a02500c6cd048e18e2462c7db118927fe017809a93fb0bf417c820505b124f649f893c93f71da42ff822104ba18b432289f991ce27de4a588f293eb220c4f9c94b10c927c6004827d014e0f124f7c003000e09324f6c935110d27ae00080730f8e24e43f647cb80021f263e587c893d318b44f3c85f11db248c476488d8fba22324f2c93f117d278e2c885a10951217600084a10f9224cc45247d78fae21724f0c93f10b5214e3f5893710a5277e1e882f883b307a40ec807a93bb097432287470761276e13086ed0c89160626a85810bc92766236852093af26ac4eac3e7130d) (q (ReplayFast.packedGroup 6 0x272c3048be905320a8438e82550066175c61b4be98ed6197c5f94b63936a266c3bf87670f6e273c3dc89bf06f6261c5b1879d0eae1d34615896d17d227cc4a48b0d159e1eb44e580f90b762af25f4c57d037e30cc29f8767101a236460685810bbe179443485bd129e1eac37385bf09b6290a5b1c987136a1dfc3b387b7139e1ee44df837b0d2a1b5c4e28c3d17d227cc4a48b0d159e0ec43d687ab139603e412985bb0dc61dac2408b630a752fa60df80c306f61dfc619853f101a1744099812d0432089c5f44c3d930e266c615896c986f04cc0968be9806a2d622e8c91b11ce22f441d866706f61dfc619853f0ece30dc319862d10d211743a2894f0a2e1eb42b885bf0ba22fa261dc0330539029627980fd0149303629f81bf181930e63c187850daa12a261bc6670c66118460b803506860a8261ac4f30a2d30ce3b382590dde0ec4618ca1d0f5530be4d583e5135627544e9899b185b3054615ca6318520e841d381850eb20bcc3ce4c2981d2309e06b8008984b0e2406b83a0984703f40964c2189aa290a60fc5bb183b11f42994c1b8eb614c260cc25d161a292414c4c1788461d9c1bd8acf18160ec260ac9ab07d225b2609ca89139530463cd879f0f061e14607c6db095130360618133025a00cc01a8bff1817096412a8b5893f71bac35389fa9813088459c4c07825e20344f98ace980b0cdc38e4c039806259c1f3896a98070fa41ff898498030e1c1d04bff8ece0ec25fec06105e92fee3ab852297ab10bc574844f069e2d3c0868ab895d30d642274ab987160efc1e1874d0eda0f6c165827c95070b2c5ee84a892970e4c5ea84a8927f13ac04d493993c2219a49bc78b0ad924d61e8844b05f124ce3c581630b8615b2498c60b0ec124be57485f2925b011c276809a925705743c58b0492470ddc1bc87ca924324845ec82f90992149a490c4cb098e149a471c78b11c60f7248ac15708760f6201dc03b0135243e1a7835f1209242e3008928920f1d4c5414107872613ec083815f0161241653b807b02ae0f62481c39107c124063af852691ff0dcc1d948f986e60ec232bc6570e9e196a471c1630011235617c88cb8d8212a2440c32317f51f4644087d090fb220443e484b9102212a41cc8811071207e440881e9017220440547e991021fa23f2c8810fc9128646a84a080e723540394001922a000245bc915116d13d649984f4919324cc47f48079266201a44ec933113922ee49c8ab88f8f24e43e348af9272242a449c939112521de49c88768fab24dc3ea4899926e243a447c9371131080644782008333223c0cc4843911e210a419c93510651ff649a87fc803724d400d4831927e20c2400c93f10011ffe49f87fe8ff724fc3fd47f3927e1fca439c93f10e51fde47187f68fdf238c3f74829924620a2187c923061d0236491808c915b248c49048a9924623e2415c94b105515664a585588ff3252c3fc40a5929602923a5c92f0e952146498874a906724b43a5483192561d2a343c9030d0d20be4838686905724043434829920a1a1a2acc8c90ab12006465855889eb22ec27a44bd915e12f23ffc8ad0979128645484a0861f21441874201906608023fec83104011fee4178200833320ac0cc47f990520662052c7fd01491fde40080a48fe71ffc052408d8ff202323f7c7fb01191fae3fb808c80e71fcc03947d58fd601ca3e6c7ef00e5006e3ea801a80031f3400047d18fa200025fdc6890e3e1c025a0c53f16812b2e1c58aca93f7198c4fd4adb8ed62b6a542c38b1509276e3b489da971319f45c44aeb8a9e2baa589c6c7162520961c5882495230e1c5484acf86f62b3a501c31914052e4618e8b90960705d45814bf98dd62fde2ff864497eb1dac5f9c4810ca51fc63f8807295bf000456f880490ff1eac38b83310f521c5c0cb8343085b21fc2164bf18e9e18f25f7c26f064929062508a41119d1f1e3e3800097db00ec1534beb8a7a17ca5f4c7150e3a1b9c1a18a4294e70b3417b4875911e21d2438c94b10e1025e04b8a7297cf18341084be5822e0f0a5f1c62d0e8e0e6a5f0c35b00f524a64a5892886a30d8c1a8807a97bf0b2c1ed4bdd8f120f6a502c04714091f260a780010f92206a451c4a10dee228c49c891097b71dbc08c83c297b3132c26682f897af0e2c5eac789059e0f6a5e9c4c109961cc25e8c22513852f3e366863e979b08343b04bcb82ca0f725e4cbb30a2920b64168072978f1b8c32e41cf80e6073c416c7eb126e20b25e2c07700ea110229cc25d0dd61922299c5330ea214e25e1c76b090214e25e0c0f9005e04f243fc87f00e51fc648a87f087bf1e3c109869505f90f661ef875907b12efe1b081e714092ef61b98b0c977715845dc817d00ce2a625dcc55f0ac20f72502c4ed14092ede030817c8b6f05a42db48418736210414c4bb5961621041cd4bb38e8a142c3174bb1821614d25d7c26d07812eb6399873509962eae34484a897531b8c3d54ba78aba156c2984ba5898a13042484a218dc628825d1c45308b206a45354ba1886e10d403d4b9f86ca29aa5cec11102852e6e022809a97331ce43164b978e8214522dcc6770c6d16ce2dc84a30b652e5607c853497271dbc3b04b918d1e0b5a5c7c22d05960bd25c6c2cb04212e2e0ac817e97130da45c3c049055d2e163b987ac970701840f081848f87) (ReplayFast.packedGroup 6 0x170263dc4f112511fae3b5866d0fd531e636b879c884f1dfc0c68427025931de27885550a2d31d627885710b7a156256fcadf0209109e3bf8195084d31ce3ea87ed11221f1c27985170a3212d4232418d831606343d641d3905a074a638c77f0b7e109a25dc71d0e2e135425d44258efe1094637c6ef0f5531b6630863308ba22ea560cac10c79004e009897e98d71e0c3ce4bc784a62f1a634c245074d319e35288a498cb105c5b140138026274a184c43715c9018e20a844e8027004c4d58063061127563b289ca8c6b1bac3b287a88993120432e43098612266c60885b88613266c18489cf0f6e0f944da4309937225944d3899b07ca26d43dc89bf0efe0dd44ea87550eb21d343c187850f2212a418484c9064e0cdc4c3863516830fbc4b64635963601ac1248235030a06040548008899326e44b2899b18ca18d429f80c909922d02632c213189b11a431e4b41873621044308253102a3192264c9651372266c06481bf12da2d04109863d099211dc0c28181015203d25a0c39b189a22044e54309895614fc4cd80c9138a2b4c333839b10c2217c40a88c511c223b40298b33185e318422d88ab06120cdc1988b41130e015c3e9896d00d606dc26884d30bc50c261cd8861102a014c42f88ad10b225243a687591082094c1848c65825a03e41e24c638bc61c3c3d74c618d2e18043164c2f89e215c428b4309836e1f4c18486ef0e36175c3d74c2b8dce1a5c38b49d59372259429f877f13360dd4064879d0d2a27544e28ad30cce0e6c42c886110be252440a88c511da014c599862d08ba1ce43a285ff0c02180c28b8571115620e4615833100ae1f4c213c4270f5930ae1cd885f115a1c5c420830b04c927564cd86d70b730fb44c3420988d216e2031c9ab04121e6c3c1878509521d344d383830f3e304436a898707ce26d41d0839f004e0934031800701e508264d38383135625944dc89d5136a1edc1d0839f139e009c3bf8c2b04121d543a687830f0a1e44254806301e6001c4f8824d110311a433686368c6b197c5924063870630a410183c1078a2e840d1806284130e0c1cf83a10f3a1dbc0138383041203cc00380ad049a18d43b042098d2a084c1c18c29041208dc1018761138a0f041e28667082a2204296865d1396117c2ff8c2f129930ae3dc89bf0a7e0e0c1d0839f004e1edc4e78a631856091c004896d138a029c0df857d0cce31843a687830f0a1e444f883c5078612a413c844b174201944fe4c6187060e841cf802714c6002405480ad048e271410989bf0f3a1a5436386db095215b42dd85df0ede236c3b088e90bfa18b262fc185004a0932616c611139527564d58c2d13a9317603c807506dd316e517871698b300bc0994c578f061b0c3ce4c558eaa1e0c3c2863708d212a2629c62f11e223bc43188c507361d245944c5188b2114c21b8b4e989f10545b14c0d981a14da624c7651891313642f88ad10b2252433286eb0eca1c6c2eb87a89897220c4a487ae98932274491847f0736190c623c8a910bd311620d841d0f99310e2ff86630c59310626f88a1116130fe36a86c3095130f6110862c985f23a43164a6994d21c5a606c1190b9614c25f9c53f018615f428b4be9863e09f25b1c77f08bd2cc61c1839e91bf091c1cf48718ca61964424c3210e01204e22d862e8fd712043048b0f0ca60c84380827b0d12080c31c45d18ae215e445544bd91d2247451144bb8dce22ea22fc7650dd61eaa009c01313a5006e3b4825d0cc617fc3234013935630bc211801300362a944e742bb8f0a1e6a10fc6d10f3d006e4dc8965003626fc3cd879f0f061e1425484c30a8e17ea08fc9390735006e02c83f312da006c34a879e80b330444c3401392ca26e44da87b90f6e26fc4e7805907da03241bd877f186614fc3b38987023e27cc4388949159e23e43d687ab01fa09542de86e7043e00d41a181c909b6014c15d880f10262784046839b0976004c42e421f8b7a1d9c47c8255159e03fc07e877f06f60fbc10f42bb8686136c029880f10262784456839b05121c7210fc0730fe2212440e82c3029e0f3a08fc0c9072a14fc3bf876706f6203442c88bd00a60e6c109821704462b4c60b8c370dae21a43ce894f0eaa1eb431e85d3166101664dc8965136a1ee44df853f0ece1edc4e7837b16c60cdc1f9896d00361a9c34d86ad138a01644f98bf280b3203402c80350392136c02987eb0166013c0c2405986f61dfc619876700ae30343d640578b7a16fc5214053806a0724099401b866e0dec3bf8c330a7e1d9c15d89f312922b3c1d887ad0f5603f412a85bd0dce006c05980c7023e04840c28c170fa2013c26d88ab011a15e446f85e480372b3c07e853f00a6305c10f801a80a70cdc01a81c909b604cc409808d00ae014c42e401b959e03fc60b87d3006622ac26a857900b2117c00d84bc85770cdc1bd877f18661d9c2e880b30172031c0c2817f009e051c61e886710e60f3c15b82bb0fa21f2c5f44c3d959e305c08f812109b61faa5f4c86b10d2253c3d685bd0b7e22ac3e684d5006a072404645d19236203419b837b0efe30cc29f87670ba2087c10a8c370392305c5ac8869180e253c14987ad0bae1c722e8c37b0efe30cc29f87670ba227145f48c0d92aa21bc5f9cb0d0762272c1298b0e97d3246c41d880d0ece1eb43d586e30dd6))) (q (q (ReplayFast.packedGroup 6 0x1d9c64d87ed1bbf16fc3d64ddd8bfe19843164d499a92177a6ecc6a30ee637626edc76517f1044e1c781129bb31e3c3b28dd882272e84089807a9bb31bac49d89f71bad0ee61bd84230771375e2ff86610c89044e08983c29bab012c1584dd380920ac2387cc210e1e20aa6e8c0e10a9e14a251cc8a5057e1f322a0c5411471373e1c583c29b9b0e3413b83c49b9704fc00e81429b93008423d4dc78006001c1274be1862a2f8259dc38f16750f1e1c283dc877f0f1c1df4dc583362bf26e1c6cf0d7e12a232dc76b0cea120432d4dc18f1612a26dfc31b063e0842532c23714c9140628080a90ad929ce3608a729b3336641da4dbd96b61e3a6ddc22506f202dc1cd4db98a3236de3a2862a9b6b18a465284f10a3115d62ba85bd0bbd33663008cd895e71db457944638f8622442314db3860a0c043224db184361f2a335c66b152536be112863299d319ac6744dad8b5a1b3c3ce42d985fa0bd436082d89b4b079c6d24dab8df2183c5fa4da986ce0aa26d3c35d1635223e44788b09b4b075c03d4da38c122c3c1908bf49b43020c042871c9b3f00445074d9d8cc236326cdc25904aa27aa6ccc287025d046e0d5811a9a7b1da469e4d979a121fb2526c7ad149a177a6cac69d0432217251fc0ed147d316e62d87aa9b2704bc6c8c0b9018e1f1a6c7cd090769363622f86eb18b530c63b386590ca6094c3718c3111f1362e49e883c9b13252422f4d738dd635ca570c6a3044a2b826c3c62b1b0b1cfc3c74d838cce089414c4d81858220aa6bfc45b0a4d35f637786e7148535ee4a48b84855b007401382ac9af308ec03382fd05ea35de34682d89a93352446d4d7589ee27626b9c45f145219226b8c535078a0c7c0d6843c969719843b286eb16952fe63308bf89adf091400447278f361c9c3ce4d6d8a6e14c40d580a7023535ae43788e49ad3117c39f86429acf1c3c610877b0f553596299853716f21d7c0d68bda9ac708e41cf4d61946a14526adc77b1ab5357e20d83330891319e34b8c669abb1bac22f87af0ef6015a6adc77d1485356606f83a09aaf183c3b04d558b2a148a6a9c77d0f513546237852095db11bc5764c2189b630826a7c7450c61310e1128c429a9b1d2439d8cb2912f1f4444b4d4b8d4e1c5a4c2cc11130935264f285169a8f072c2244cf191d6247c5614a6b9a8e33c45d081d714d611426a3c1e71a8b0d9422c4d438f061e626a0c3b510ca04ba69fc25d1081314e0648c529a7b199412e86eb076a34443224d3b8c1a08dc53e4d39837e04b2584c6c90f322c243aa863693eb2c344fa84489a6f287422f4d35846a09240044d338ebe148a698c7830ec134be2a185249a5b153c292496b87d625aa695c1430282078407b4d29873e2642693c8ad1111349639d84f30c8e1f1c44d847e9a3f138c2684a9f8632347a00cc0c5153e04cc40789e113ca0e6c00c8b289a4708ac1cd4a9f801e004454f4bdf87222f7a690c39302b20f7268fc20b05ad0d561b483549a3b08e45294d1b84722cc268cc45b09252a861c58aa098a7089462987470e8a2a7e54f839a9a2f27dc54a4c53844a314a3fac6450c86096c3fa847e9a2b1d145f94d13833a046a688c8a910d5343e01980bf026534363a187aa95e72e841e083c304f22bca685c38d071e0022684c37d06fe1f1a449c46311261f82683c0e716d934163c787750eee22aa4c6c81111b925ae1fe8401080626344c2896b19a6091411980091852292a681c36108a934061238b3099ff0d8422c4cfd8d6230f2190c32104f52f3e1238bce991f323c4b44cfb822e13fc5444cf981ae0e92675c53f0af633ac3c74cf787060e8a67ac389070e0022523c53f09b607245234cf38902194c32c8c0d0642129c3804cf19742114a613c38316620e841228233184d33be29f8b5c99db0dec2118b0d143a2d8a675c94111821472674c6091401339e1af8a0699cb01840c24ce3831e053a670c189032a177a1c0c38109e620c266fc30b060a0a6266ec3051145336e300862a883f0dec20f442186f603fc21046e986621ba266cc8a50c061f2a637c8bb193631bc5214cd7914a227423f4cd58eda184413b865499a70e7c1d38389070e323a668c8e913ca11841138b32999f0dec6654ccd88461eaa665c423079d243642b834a8d6f1adc250c4a1121933262788514998f1bcc3d54cc58dce1eaa453c44f17b62d3a2c4c8a70b11330e2c286a98d521e3a660c343197f022438e4cbd8712002265dc1330a3a00cc2324c998c06326265cc6090cda18e255ec76b157932de3728642861311641848452996b08543e58b1d80662c7210ac21504aa0a62659c3b118160eca658c1c70f9932be306863c995b00cc11382a09957019c01641ff854207fc14f4ca9806a329e132829e8dd31ba438b442188420eca636cc6118da1a9445d4ca58d4a1a5c31488ab0fa213cc05c8518994716ec3d64ca18dc62fd264fc6c90f2d327601a81bb0265326e21584290fd9326610c862c992f1f2c6224c9583861792649c213053112ee38e84bb09b61fb263bc233163612a22c5cc770a2e32042c54c918532003c14f4c8f81d20022646c5710bbd322e26f85e4991312bc256851c990f22d4316889508c93216198871b0e3a0c2c3148298990713542bc85dc9903145c25a85188b171f3c466858a98ff1f1c41a4c7d98ee) (ReplayFast.packedGroup 6 0x248674589d307223a244cd82cb17c22f7c0028ab305961d5c1ec8a83124205b44f38b529d1f0dcc4d34e8d800a2acc0358e91150539161358e449d0f243c1fe8974955b2e3c1ad8aac96a30be417a8695042618b24f3c2cb07b2055c5a847bf85961efc5ef800515662a0c3ab8e8b07223a244cd89d313ce24845f0c90f16a5279e1c88e891d16274c16583d902ae05b44f34b5387fa26d24f3c99b07fa2d444da47bf9d223a2c5a98e8d17c2001455982cb1d2e0e4474487bf05f20bd446a869504263a8421787bd0b3e0614059897f138a266c4e589cf13a6269c6f189e716ad1efe5f082cb1d223a2c04b890f1d0e0f4c74987be9d1b3a445c7835b012e0c547468e8697c33a4451e8b531d0e06947478be1171d3a3e1c88e891d22001455982cb1d2e3a3c569897e97a325f45e889989d1f0e447448e91147a2d4c74383d31d2606940028ab305963a5c7478ea3938a273c35189d29d1f28f47508b4f08b12d4e0028ab305963a4474b83911d12025c74782f905ea235434a821316a63a8620a89d31d0a3a044e789cb1d3f1dcc22f8d8d129a0d044748de3135d3a764cc83fd13653a6e4e0899716ae268a74cc97912fa36744bd4e97846a26b417d4e95929227363b9845e938f271c1fe8995131625c459c8996938f26044d489c716722732749c39105960f6c1f081a51d220014559835111a93a1e16580051566060448185a9095126b63628e869327264c1fe89ac9d230b2c0028ab3072201ac03084a914ee184c4818789034a2b2c21f8dbf06460bcc3494e8f859600145598391045a2e3c5fe806b0952184c4818dbf1d1b069403d4e8b800a2acc3c385ab1c7a1e7246ac2f90da62352744c23314193a1e36c84a89d0b25c44ba83fd13013a0e4ca83fd135d39ee18a8e7a9d033a0474189c10cca270a741c6630cce2722740c97912fa19844bd4e7f86e6390c5864e7d85960e446df82f51cf7243c21f4e798d4618ca73bc4670b521482482c203041609d45fe89049ceb1e64265879a9ce7108c5ff4e71870a0e82737c7850f392ace0ae878b15322aca6dac0c91a4636d41cd4e6d8192145a668c0c719a139ae05c8c349cd30d0c19880569ccf20d41324e6588620f62647c3a7073e0e1c6474e6385aa240a730c15d0301397e2bd851c861b1eb418687a89cbb072401a81309cb71e2421882d307b5396642182a09b7b279449e8dbc9caf218c72ac9e516a9394e33b863892071e2448146bd8d7a18e2728c2330011393e3c5815d07b92f763468bdc9c9b1afc3cc4bb189fe2ec2725c0d303ca2e2a6bdcd7b110520b611182170f95074641681d090cb21941d94e498bfe1d9c12e86630c8e23f447b886f129e391e56a8b0c9c8b0e44308822d1719311e3318c469c8721bc4784c478bfe1da412e8b57188e191a465c6d31195390616786c10df21a4a71fc15d126d1e5e2ca879698df1d9c6374ae38ede2b8a052c0b90149150627b854094431dac5104cf38ede33ca692c7451a4932163338c8494bf1db452f49dd8ed22772497c547125d38663ad8e1895c319945704d79800a35e2009c283002530363b78c0c95070e445414ae38a922b8a6d3c6d31b4d368e3368da2814b0dfc05249f1800627c2471c78b11c52fb61ad8bec9beb19ec6fa43b98ece0ee259ec609167931d63be8c749103182444042098d960822499c4ff12652a5e03a8a9696771dbc59d4e0f8ede383a6d5c6711b5519ae364866a9c7b1b1c607421f8f6e087a083c0d5020d37063c48dc0927f018449f4cb789e213cc3e88cb69c77082c13e4cb7913e22ac23f8cb69c7319941a082989b2f00d40198d96823f0dcc064811f0769214643788509c6f0b3c1f04e358d8e1e624f6c9ed025938ce0d28b029c63003c317471188da1492387c7110e1d38be44384489c5b13dc4dc452f80be000c015801f05d20bb41ee809b09a205c40b2452b8a5e14ac2494b77835a2dda6f4c43107c2081416b48e382c60e4c0038003094e238c6f483e09c571dbc33d8e2902262f6c004875d162938a61b28dd29c4f1b5c17e4e2581d6002270ec42f07160f025f6c23b17d937ee33a876d04e2120452f865906ca0d4c70e44898a76122429a4a5f84e219d46fd8a5e9c4716f466b4dfb8eba1d3c13886751bf538862368aef8cf62bba70fc8f7129e2d8a6dac21b1b6938763ae8bda99e31a9c6788e1297b72e845ed807a9c370e2c13684390781386629085230052029c0044e178b5a1e7a70ac75f0a61384e11486a71bb90ab6002801d055a00a4158863b06261824140482990522542708c4fb0a4d10f60d2843c9c1f13fc08b853a9c1b05640c14e0b80562402704c3c503520f02701c1ad0a75008601082a695ef08bc11f800888f32bdc23c8e030c16381e2d48597095133e61c48cf89c0b08ec1584b1f871a2c7a701caf701d61d6c29348f391e61c5a700c061030137fe22d8dfd89a600bc24a4dfb87820abc0248ba09bf31d9437586a30cc2367438b841512360f044fb82531bad28c6351857b0e2e28c43c74a2189022fd451085309bef1d9420d86f50f5537d60218243056135260e2857d1a9136763b986a31b3937ce529896a94cf0e1c5334df18f0e0f1a23dc4c708f537be6d2844e9bdb113c1928da49bd7148c06d80089bd30c6c16b4de7885e11426f2c68d05ad378e3518ddc9bc3)) (q (ReplayFast.packedGroup 6 0x3a5c04f896312ee0d047418225131610646ce409f800a2acc1658e8d1d2e3a2c17882f90d2a240c1a0809e92070a0c3838e81135e26c44cf8ddd0bfe09743b48d1711cd0bc60028ab305963a3474b8e8b064e0bc448189af136224fe3518ea892073a2c746800515660b2c74b8327013f0ff41784017800a2acc1658e8d09522a0c30989030f12055c00b82f90d260d4418a809f0e050ef64e489a5138627fc4cc431794922c2a178c995132e262c3518b38813f005c1658005156612a44818157062e3ab200bce8d0596001455984a91206055c5568a83082a3a2c74b82f112fa005c4bc8975121e027c17a897b042624fa00bce8d0596005c11982f5121e0e441658005156612a43098017046608445418e8d05ea0c9c481815705e225f474b8e8b135e39f41c88277077a37e44d840179d1a0b2c0028ab30952240c0ab8aad0d820bc44be89a11d2e258c00b49a1800a2acc1658e8d1d2e3a04333809f135d258e10982f5121e26bc112898e802f25f41788695000a2acc54184151d160b2c7468e97002e263c1918e9f1361005e4be8005156612a434a8e8d05962a0c20a867f1d161efc74b890f013e10bc00b8a76927f378c3b98d8911cd005e00b8995134227045de87731a6d005e0f3807d002e37745a886331346265c4db87470e721cfc230845d17c2219c41e891d129a32cc4f387ad12c639a449f89bc802f239c4a48017139a265a00bc8f110c6239c74a89a31d361dcc00b497d85e2001455984a90d821a5474682cb1206055c5568a83082a3a5c4e189b312fa243c04f842f05ea3a044e489a5042608cc2ff89991cfe18b2178c005156612a436082f11d163a4474682cb000a2acc254890302ae2a0c3098233184e39f2178c005156612a43608e8d0596240c0ab8aad1506184c74b8e8b05e2258418b832312e208cc73e496188861e344b08b9984663a124b0c41505960bd41938e9885e33a2c0028ab309521b0434a8e8d0596240c0ab8aad150610543098e9707220d041788e8112c208446df827f16620edc518c97707fa36744ca4977938208944cb43b788860eda4b0ce8d0596001455984a91206055c5568e970d820bc47408e8b08861a545418415042608cc1dbce9f07fa265a178c005156612a43608a83082a0bc21d7c667044e118473c436f876e1cf41d742f18646027c72286111d1a0b2c1c882f112c20bd4108831306dd0bc60028ab305963a343df8e8b12ee0c8c18b809f072201dc03a843f17be2a0c3b884ab05e2258417a42f180fa1844003816905e208441298a31191e262a518c6a30682199c518886710d627cc434893d115a220c4a7878f0e2e112461587670dde1eb40c68555148528c669487670d46199c1d883b70682316c3778a311afa1fb43e985771a1234146c58c90946306240ca8d7b089125de191800515660b2c7468e97072229844ca4323813e2d4c74543179c8a25fc165800515663a3474b89c5059624541918351139e3a2c16583910c2209dc108876d06460bc448a8351064e084c5cc831709912586119899a8647001455982cb0722184413b8e8d11aa0be43b684810cba2b7475083230781257e34484c8927f011c49f49058eda040613b83c0813f1efc74682cb000a2acc003890f05ea08cc482809f085e2f5454180f517b2061204fce4512fe258404f82cb1d1a00145598e970f7e3a2c48782f50466257c3b985cd120a084c17c8695133607f44d388bf06e627144dc885910c2217c3eb86670ece25243ec88ed1282330c6308e790f1e141c230856f0aee060463688ab028e233c3e887f7020231bc2e08343170a0eb46c14961800a2acc165890f1d1a23544e7409f85963a340028ab31d2e3a2c722890f05ea08cc46a8773120a02cc0c28bd9150629dc03e89c512fe273c20a899b134e005e1b98667016606142b782f504260be434a878f17c22504433894d11d639e45a880170e723a941d9809f0f5a06546cd495f920a00141658e8d121e2acc745878d11aa1ef422c4959929a1eaa482c00515660b2c4878e451d1a0bd411988d51d2e1efc4828e8b03d6078c6d28431064a2f7c54186e30ee212ac4e789bf05ea084c17c869512be25dc4b88eb112b1257e17a821305f21a54759896112be199c2bd8a310f1e24ec4a0894911d631845a88e690e721ea2759c99b13723ac6064857b0a7e1e3c4a3894110c623045aa4eaf942e04b25ccc6670d461e245eb8693082a1b8c38b8773123a316c4748b989d5b0b2c74682f9000a2acc73d8a829d5739ec1ed4e8b9d163a4c3c389d29d1700145598e8b1c7a274a754c667097a310a753c4cb03013a963a3873907613a2e74589d29d431e243804317862e1c02745c7871d161e72241c4830cb93a2e1658e8d05f2243c3c385a51d131f043cc4aff819225924ffcb0b14922ef24f3c2f905ea1a54109871d0542134c4ff492191422bfa3dfce8b13a60b2c74689e705f21a540028ab307223a243df8e4511aa24844bf8e97082a27144cd89cf0cce0ff44da842f14ee269c03e81e70ee61d9c1b98c3317c2219c4a688f911fe1eb43d581950dce1fc43e988d31d421e3c4a3894110c623ac5ab8daf002e027c6cd4ea1832a1554455857f0b812f864f0893d16ae1e3c059856f0309279e1c882cb1d12243c4f38be09d230ff44cc4be19d16274a4f3cb531335) (ReplayFast.packedGroup 6 0x15942ad87610a42148c0148d0a816f03ec05b822504261d944e589b915f2271207dc0b7044a072c3b2873b01920ff407d8341052204cc40789e51652116c45b40fb83960ff406480b7042e088c11287650e7612bc2bc8571093e2214443888913ca20444568b29025a04cc029845b08ca0a4c1438891112a22843e18c4501f631cc379830f0d061ba445b449f8396032405b821704460894224841b083a127c47288db0fba27940298c72893f072c22487a5083a106c3d184af0af20f944d583fd0192127c05b8217044608942f18899118e230c3ee88ad0b19226606487650e762ca422d8899116f272c4e789c50cd6274a44cc4db18e516360e5813300a61f5414988b109be226438b44af83961cec73688c71182223446e88b6893f02dc0e5873b0ade0fec24f80c91cda231c460888d0fba237409985df0522163224fc3fd051902de05b80c901820f944d583fd07f2127c05b80c9095d22de2ef858d8f4a1122257c7070b9a110c4dc87c1138d1116129828b93962c3c4e2414d9396269c71689b90a86272467940b78396053405b87670e7a1d8c1f2839b135621843eb8815110e04b422480f9082a373c4d3414d8e7a00cc0628133142e0e6a05bc341065e0cd40e58443029a0ff41fd83e5088a26ac05b85bb0516032424fca23051b26e44b685ab13a50a2e3b2873b0e7a0e6c4308815118a04b464080f9139638b455e40b7935612742e687650e7a080446c88e511b6252443188e90f5e0e6c37b80b7122221144ff828d13cd08062ef84af0bc5053619f8341065e0cd40e587650e761ce439e83fd07f60f9422289ab029a0e6c42c886110be252440a88c511c223b40968133052a080424f828b165239b42b7858d0b7e1f3444a84650c5a226634a89d310331e1c3ce458d8e72178c3d784df0d02321a145c28b0b7e33842f1858d09be22dc466428b8fe21f5446688b10b1a322a100c0570bc61ebc26f86f7113222c20a6c9ab0eca1ce439e80c9016e288c2b7896f0cfe015c2ef88d911ca25243ee87af029a1bdc145891312221f2c4228200829b1d9439d87370262015c2ef88d911b625243d78cdd0dee2004488818f103205324b7c96f146226e24b7c9bb1c0e25ba518c5950b4e12a2511c9d3130e273c3c386d10f39279e4f389d293ff1ce439e849d0f8e0806162820093cf1e1c05980c9018238b44dc896d0b56149c51d879d08b61f0434a86c91b5e27124e6c38b07892726308875b0902150c5448a19181a156c70c49c787fa0fec1f289d312da28f44d549c387062a2a4bec97d0891270626d8c94937b21f4208400f801e283a4dbc1e315d11a6634c8c6e936717fc330862a9363019c0c149af9bd20f724d2c25d17f1268e3b783c09343078c227499f81be2ada4ccc0b316ad265e69b8bbc932b13ec004499395a21e3a4c7c20b04f525f6693871a92f71dbc59649798b4a1e7a3f1c3851ab100de01b87e30f9925de1238b6c92eb306c32e4973839a1f4a4b8c25d06dd258e11d896180460bf249fc239074d24561bd8e7292070eec32e47bf803e00ac24a46ff844a0a7225ec37308322ffa09cc139003a01321dec37f01fa0ed21dbc5ad0647166425442f18d4e384c3308a6884ff1a9c19d8a22812f382470d807a802f0e4453080170646266a00bc09705e2005a04fc1930259005e74582cb012e3a3400b8915076e129437f809f04fe00145598e97155a0ef4165800515663a3474b8e8b012e2454556827f15a63a1c4b843bd864e3a043c68e850f7e0c9c1de83fd097a26523dfce91077912f64cb86a307a712f46ee43bd935e26c44d9893f131d09fe1658e8d002e025c48a83b704fe10545ef874d07220bd410183c0876f0d4436982f884ff3a341658097122a2ab400b84a51d1600145598e970dfe027c13f82f184662cc213fc27f05e21a5417c8327076e26bc4d88d9d13650ede74886a307fa265213fc21317a20bd4193827f1462258a178ce810f1a3a1417883b71d21027e217809e85e326c474f89b2812f005c25287bf000a0b2c7468007012e243c17c82f517b21b4c26182330dfe027c53b81e70136061402380f4813f0b2c746890f05ea080c6f64097802e3a2c0028ab305963a3474b809f05e20ef404b83d3045a2ab417d81571d4d0f4e1788e8d000a2acc1658e971d16005c04f897507a61b4c17d823307fa25c21e9c3bd064e105474c43bd85962e3c17c89750da62582178c09f1d161e340028ab305963a3474b83d902ae2ab44ba8973083209fc5cc82f484ff0c9c1a88e98813f3a2c16583910506027c1e9827f05e22f7c1ec875502ae08441a883bc87a7027c00b8e8b05963a3417c82f50da60ef61198e9c85e3027c1418017000a2acc1658e8d1d2e0c9c04b82f1077a0bec34a84cb0da606144e189c9134a037c5e88b38877b025c1938415013e005c2558e8b000a2acc1658e8d1d2e084c11983bd1d261dc41e9818102fa168c05989931206263c4d789b1133e0dcc5da490385061e344e383fd132e262c4ca869d0eca17fc331825d161620ec4fb89490c8e388c3d642f1812e0c9c20a809f002e1efc0028ab305963a3474b800705e20bec109823301ea0ef40be815706a10bc614186d318ba39ea04fc28305963a341c88707013e08cc17a8c5d04fe08443aa8eaa84ff0c4c13f409f9d16001455982cb1d1a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ffe0888aa09197232c4c34bed876e25b25f0c46b09512f4606e8caa976b090c1188008951f08f45474bad987e32e25ccc13f028a043c022807a96a703745a8c0d100112816237852483c30d8c0f08a048b37166c2544b3984ee1962568c04715a12cb6023807a95a307840a240fb81f62a0e3b389a681f726d454180fb15830ff44e94ab389ee2b8a556c18500d612a207dc3e501f52aa6070896c950700644b2854900322594088876513961d8c2408d6494b30fe41f2898714b226aa503c78d072a0fec1fc83e512da261c4d58e8b0da21e1c565836300c2281c17c82cf076e16345c180dd049d29a66858be50011298606c8e2494bf03e460f4a3d8d8618f251dc23d130d288e1e782b305e9285e27b85431ced27fe27f876093d3137c2ee49e79d5e0e6a4e4c2090951271e1b584ed175911d62d4847493771e6c73a85950951264e2a3859d1ae925be2378528919b1b3c271872a852715ec149473d8166116c39e48718c1208f431d473d8ade14a208dc11b0a611ce63d885348e6f01ac17a8bd9004e061223bc6d908ed11d607584750a5111de12484770c7d15065dc84a88a5b0fbc4d5409781922cd200cc01913a6025c05bc3f11355025e3b389a70eca272c05b897f04e200644e987631c3a2d4a00cc767134e1d944e580b712fe1d8c04b801881f726ac3c383f907f6261c4b685a50f3a1b1c36d84a90b861bca04bc2710cea151c67d848115ea196430786110952150400440198ece269c3b289cb016e25fc00c89cf012e26ac1f289b506ce297a04bc0b712fe1d944e58019139e19cc3b389a704e21d8c1c58097078a1d6c2968658803300644da8767134e1d944e580b71bf625fa00cc9bf0e0e03ec221801907f21f042b7805881f71e343b387650ec603ec4dc40978ece269c3b289cb016e25fc1388b3b0ec60e2c3c38e1d012e1d844da861100122fb4257c3f9130d0f7e3048c5710e10a4e4c98cee803314fc39d8e6d1182237446387dd111a032405b873d0396357c59a84af003204cc6708345141d02de1ef8543052602dc4e783df0eca272c3b185659b5619c42408a19174a156c25442938ec60f7c3b289cb0ece269c2818e2d016e273c2a18dab19f6120450c85230a4200a42338d0b001212a4308814d8aca1d8205bc14d138a0e5456983df0a0638b43b389a7016e26d439c87370cce0a4c46686a30166030431683f1080e25b447589ab130e24ac4a0842f002e1e3c5eb856f095201ac706800908ea149a149c3df0ece1d943b180fb93a6140c71689a71396150c07d859d0525226630787891c8105364b789ab07e20532239c5031c5a11ca335c44d078511ce2a189d8829b0f7c28187670eca1d8c4e9814d0b3a150c07d414d8ece269c3b289cb016e26d41ef86170ec611cc4e7814d113226fa239c7b70cd6327c2398aa6829b17343b289cb0cda1c1c3b283df0a061d9c3b1814c92df1d944e5860907be140c7168767134e1d8c1c587610f0e1e243c589d309522c642d48913881225b2466c7390e7a089433386a313d20e6a379c4fd1c7d1ba6509839a87bf02dc3b2873b0e7a1d8c4da89cb137203241ef89d30dd226fc29f86f3130e08741cd886110be23144768e6d165215bc22d88cd138a22544e789118f6e2a9244ac739112923363048c570cd6120433688708de726e41ef89d30eca272c1ca86f3016e26d44dc83df13a61ba44df853f01921d9c4d3811d0e761cf43b1839b10c223145f98e6d165225b42b7845b043e273c46689c50dae2b0463c8249046a1d643c380090026045c0f38a70919b26e437489bf0a7e1cec39e80c9073621844628e6d0ade2fcc4b68c811652217c45688ed0fb220541ef89d30eca272c05b89b5023a1ce4333862d18c21a54466812d01f21e743ab87850f0e2af42e581d70025233629f8c2f00a606dc2ed8c85148522de333862c8dd30f7c4e980b7136a1ee437487c3130d1ba6064873d043a0e6c1ef89d3016e26d43dc8767134e1d944e5876310be23b43748899938a272c14584810a8e19b413b8af519f6002461f847115251ba6141811d0e721d8c37489cf112b1a9c3338c3c8f8730442d0859109521e8e3c18e348de7084c56986d719710f7e0648767134e1d944e580b7136a0e5439d87370e7a0fc42048407135625b44c3842f12562f5c25487a307be1bcc4df8cef118e2304431894107361e3c569869511011bce03581eb0b4606040ab8b4e87bf1d9c4d387a3085e2f5c49584a900d6032439d87370e7a1bcc4df8cef118e2304431894107be0e6a379c42f17ae24ac254806b002e07ac2d18185030202a40048027003a1bca3d1c42f17ae24ac254806b002e15bc2bd89bf03d606140c080a902ae0024013801d169e1bce17a82fd07ae130c04d8aca8dd312042a386711b5613a457a86f30952126423584c51552024c02640b787fa02da2a0c46b09c2124205bc0b713a50a4e2908541005233ec240846700122bd4254838d0c2234c205bc6e90ece269c3b289cb016e26fc14983fb07ca0fe44b689ab130e1e1c4128e8b03b22b2c67d848109d601840048185007a00a424946f38ce213a424846e9816e1a0e2a389be8b1b0f941fc89ab130e1e1c63c42938526274c2d2849f87f625b2149c9bf016f1d9c3b287630b9a02dc29e853f01f7272c4d38e2d137212044e48a19181a) (ReplayFast.packedGroup 6 0x261c1a08977048e1b5c4e78cf30c1a394a3a9c3fb13350d4622d8d74821304244b643399b861f02084c10912fd07560e68339089106e63a98b94821306e406f8e7b0832152408e89b90212274c3b9857b03aa0d445c285bb096e1dac5d8848587d610044d5898716da005c6b7435193a6037c4a6893d08021e3c4c383eb0d2a3a8c4d58201002e0024122806705fa12141a841d59d1a25aa084c0d31cf610640dc80df0a92047408481d50b7612dc3b58bb10902390470a853110760e943ad8757042625cc19089870cbe19c419a87c105321e6473a825312be1b7a4b9ca911add12de2df85bd0b7627144dc84191396097433185ff16f2219c43588e91152191432386f108fa25cc316862f096e335a5bcc5ff0cc60974586897106fe03e40818533100a11f4684864713f234aa4b9c2131c3507564e284191372037c4b989cb03aa21a44a787ad0efe2ab673889aa897f12fc015849683ab12043b580df0fc626ac56780f915122de43af81d5155a275a4b9c78d072a106412e86630bfe346472488e708fe226c44f88771a563424586886b10d222a44a786450f5a1bd43bf897313ea0cd42094d2b844e34aa084ce8d1356037c1f389871522091c67c810900113a3606f8201070a324c1d24e8984ba2c344b8891506e203e44d583a517a2324a720c94913e639025cac3710ebe2e541d94e4189022f0c6acc0f91d1106e66f6897f1cf610640dc89b9133635ec6ac89c515a639043318bbd0bfe219c4f088e916ae14443174d7b895e266a0dcce7b1af626e44cd89c515a60fe44c381b91c83272c1f28e41135506e620c825d0cc62ef42ff886710d621b44f9886913ca23a445488e11106253c621862f0c8e19140dc868108ba388a5e3c5bb0eb62b543d78bc707613a263b5836f0766094c3a18ad50f5616ec3718974940f2f0c54487b10ebe281a4d8c0dd136135ee4cd83f9130e35666ac8d6514ae0edc3e0860b1af634d41f282011355042602081089c8f02142f247eb89021dac33686090fd60c846bd4e1b874a38563a98e148403034472341b98f5a1ebc3a0877b0efa1bd437582010372386a743c3851d0b33cc1d041c1867e0704224482d819a2d5428b84f310593a0e0598e7092e706e44b94e7f9ce2298c6794e7d94c6002273dc0d3134d39de69389869ce71e1c6934e6f9ce225aa723c39302162f42720c7871a4e0edc30786c71c823a2271fc773198635f271dc39317a138960cf843e9c3707343e98d5b0ba2177425685149ab31e1c59b465382ba3562190c6590ca6080c19041d181120742513c385144d381e12283a498e706143ce84cf00dd2ab63b583a5048a08cc00484ff17a202c44d5815b07d6274c63983b7155937e617f827a9a5711843174d1993e625247234cab8832269a649c24b046e00225e8c4ff13fd29ee1938335130e2cfc366824705fa019c67a49f584ba11244fa888706e220fc64983a4827b134c68c410988e209245e840d3827a012c3b78549027a34ac0698108946727dc4a486450e7e18d2084c111146629ec65540d381a604240a04ded9582266a695cd2b1369362e3cd879917ba0eda695c76f1a5535c607280089a57266c24f813d009615246958111146629ec06e80089a570424068814096ef182c3494ae3918a254a09ec9b5027a15244e58ae301270e0c08880931a2e33ca571c13d139615244cd83e515c626aa59bc3e513552b8e2408b3702220e2c5718bc30f62281e5bb83dc890b055c6c5413d936a15242428a07027a0394695413d8a9204f2695c76f022213dc6858d710785281e2428a0701ce038424f899a980717fc3318cfc890b34ac2428a7193560fac4e944859a5629c42428cf3133e298c60144858c8212144cd4d2b8c8215241c5876f022229644e683c3000e00141398203087601ec596839f1a5529c62a48a338222024c0a080411a15281e2a4838b01271dbc0888141027e024c538413d822204f2242ca0712fd04f63b78a3309ee14d429185250ab612142e581a102792b3656685169bd31e1c6abc38b1aad32362de8c8c9b9f1b4417e4c87871e321a651c4ef0e82328c29d4dcd8f5637dc378805697d31cfc3d0864492b31814378883112b129661c589cd17d20f0a50dc3191c75281e4e583e513561e1c50389cf0f820d0452c89c514363aa26dfc4470bbd362e0ea817c9acb1e743cd86c90f81355e6b28d569b131d346934201889208042f1833f18812ede0ac8bb700f535ee3648e529aeb1b5c6574d658792082c1ed4d598b3205fa6abc3c907b60c6413e4d378bbe08042b888ba9a6308643e54d298f9a311419784489a4f1e6c3ce86d10f81345e3b68dcc80d301a40c24d058372177a679c0d31957038c0044c958f0e1e62648c30d11461ea2647c15902f9322e6e1879c990f13fc08b80b10f62383a39cc38f09fe045c39c80b096bf23042698b5e990b299c1d080fb073d31ce3c18d569673184459c4729954a138c3948c1f9cde12a2557c0ed155d303606d80ef001127fe0ac80b093ab184432e4137871e27fa00cc01913a903ee0138008803300644b285490ec603ec00c89650ece269c0888c0d03da2e8409b8c1e98bb0dac39a413783da076c09b807b04f20efa080cd0b02020022613c2490c7930366068c1f87860efc68582791b96306e0f681db00f530365d080470285)) (q (ReplayFast.packedGroup 6 0x17943e687f10faa1fb4269889d10f622c4209877f09be11fc24e84ad096229ec6ba81070f56253c02a89c49aeb14fc4e286630bfe18cc47388ef13ee2314323851d04ae364253dc3270d9219dc39786e30f5625344f2851d016629ea560c449068a2b025b2c6bf16c91bce2cc86f29adf35544cd47938f26004a39cc76f0e7135a601287bf03060614276819b03f1359e01689649ac3032429f857b097a236c0e48e4710b53116521842d188a30ba4f4c7d300ae22e44f44d598daa1e723f2c53f0bca04cc0428c8909be00e43f288b89aab025c4da4d4f8f0e1e6a55cc7ab15721eb2491c92309ea24a2694c883110a25244f08ad507353466019813298c713cc49448538f3639d442948d78fa6235c2e04c45918e218c45f4be38d8e0b3c17b4b558b323982429cbb90b610d264298348966b117428e4b138af213542f24ac19abe112454e85bf18c52ae62df8d7c94b3182c31c482f8b5a202636d879c8fc323942f2458d8682199c224888513c223a45f144bd93c2395204bcac107ca26ac3c380970ade0fe473b40d38f8e1f8401c4097805a25944dc89bf03960f944d587870a7e0e541fd83f912da261c2c689c5012e084c5698809117a231c46089f31292223446e8d0d105e2b2c4d3841901a612f2417c78700c22c4c40348098456086c0168965137e0f944d587870a7e03246178e6b0a3a1f2c22e88a50cfe201e1db8d268ca32054417409787f625b41fc89870b1a27140168965137e26e429f80c90396194445e88c71182252444688630fba237468688bf07362cd40998b950bca269c3a18379010a025c0828807188a02343d546518a7e03240e58e6d0a3a2d54277874108c2117442c88610fae252440a88e1110e2cd40998b950bca177c07c80850b762af44e58df71b9a283c20c880881a72e540694097875200b41ca83e507f21e3468c856f12ca26e44c389ab0b1a072c064853f1b123a2c3c389c515a62b2c03e8097101a203c4a489e113ca0e6c3a48b2908c2248c6948c450b7e2b5204bc787104a14fc06481cb0506025c09980f9005e2ae44e68a59082a351c1938341052a273c62986d10ce213b422d86510e5d12e63be85bd0f5912d625a84b90c6534661f283f9072a00b44c38965137226ac064853f0f0e2b2c03e858d138a2b4c40488e51cae236a404c53f0192072c5ca8d29100e20244638e6b16aa04144308815012d202643187dd1b76041404b458d8f1a0f944d58e8b0f0e163440485ad0b32202c0044d0d8efa16f46df87ac862f0c5c5864d078196146a682c6eb13ee25246b44c69845a09ac1554a3d8c1628f2625c4f91aa92f865f089869313250402ac8eb1182353c28a402d805a01544da8c6913a626241fe8c4a931326245f44c6987f62fa2625c99b04720e9c5fbc0df12d92fa64d8899a805b26d402a89b100592ac602582a6805b00b44cd40d388922ac42f2402d80aa034c1fc802c97c339cc4d54b958b7e3412046c4490bca0c1404640cf819e11844fa8b6f94261472016c9870ea625b41f2802d13552ac6180808c839b0734224808b0bc927d60678d229363299c679882d874e0e841c48af6805b012c3c68e8b0646002411d806716260edc4d8815d01ba2f8401642f18dd60bc20fdc419105a07ea02ac9bf00aa26d20d2c3db034a0f82083cc210dee228c48c84d70fa501560838055172a274c4cd8201880625b44b580e7040212120e2ca8909023562083c97f00aa15245ca80d3156213dc4cd896d01ce148c5188bf7138a041c4e5876b0c1e289c4b941078b2a25b40e280e7134e10643318be9130e38f44fa8327020e25ce1f489aa820f28c43c180e71a0e0e141678973048a0f6c17c810716de30d603b843e97ef13dc073871097d30cd44fa4b95972a2b025d8c549156225b25cac54900aa127e558849e96f311c431f4a338dd628ca54ecd7d1ab61eaa514c0bd1869287652685df0e8235820d2c1a502c9281e1a086eb189611224eec0e318d120b641689dd0e862c324eec6eb0cca117c4168a2913b9215e3bf8915143a1eb2416c869129e21ac454825d0cca2fa422f41fb88321bac3d7895512a221bc45481fa86471e1c068839302b234841f082cf059238940be817f00d60c8a405c39302b238dc25448098f0e31e42cc85ad00ce092458984a880ab01544da47eb8afa0334416851710361f3427981c302a601fe2f2807f02d5175627e8164896f09745fb41c184ba245202ac05512fd06e61808305021334341d8408d811601cc6b388570691015602a89c50212152473d8419137204740dc888313e602344a489f31a321eb456a89cb0ee21dfc1d989ab01f2281a0dcc9c5137215f420c81c50806274c3a9811d07d20ffc0e084491356261c19383410f0e0e144e786d106a233cc1d289730216281c4e584b703710d461198a9c837317fc3318d191c922364473847f0bc2227445a84df08ba12c4315408d8b7616fc5bc8bb080ab04240698e7b0832071420189d30ea62e54441894913e6222408e81b90fd6272c68c8b0d12e216f42df85d50e860dfc3d58df702061bc44028809101622ac68487f100aa0cfc018808c837304242a48e7b083226e42be840313a61d4c5ca888b11c222144f2888313e628ac2dd81b907fe261c1238b3f016633cc1a8851c976339044e54b95838a0fa41ff84491356) (ReplayFast.packedGroup 6 0x61e1ff896c82eb1e1c1ed8d8b159205743e0807b1b5a0b4c2544153870639c40548c8480ab1e1c1ed82b31be2051c0e5853f07fe25b46c58d2102ba1f046d68dc309521e7433f82d502ea054c00483a5049627140c3845d0d66179402a88dc830f12b425984b1109d054e02b8a431ab6177c278880111b501fe02d841700fe15bc5f040858f361e1c4c2407f9ace072c02d841b083a105c20c84150a7e35bc4d389ab130e2f5c3c38df11a4e051c2b083b70b6225b42558e7501861f043838d1b12fe021464e880f1022208c46e807e810b1f4c3ea88b90fce137c3f087dd104e343c02ec05d02d5016e02d896d07fe0212046cab914f5021602d896d0afa359c06181cb0a7e02344e7808512aa25344a9888d0fba279447084491abe04cc28e8b95039a0d046cf4085811a273c4c3805b12da15f46b380c3039614fc6b78153110a221c44589e5102223845ad8133191a2e542f28b130f5602146be415392da072c22483e9068226ac68e897e811b016c4b6857d1ace030c0e5853f0e0e02344aa894d12a622343ee89e511c21124099851d172a17940e680111912137c3f288b1065e1f52046c70700b625b42be8d670186072c29f808d110a221c44589e5102223840998c8d172a179404280a1991229ea046c707130e016c4b6857d1ace030c0e5853f1ade11241f489ab0f0e349c04688e511b61f744f288e90266147456b845b16b629343d585bf060a0d2414a80a108ba271433b8bce814316f43d587071b9a272c66e8ce90d021a1431689c4811b25b41f481cb089215f4061853f191a28ac5ca85e5039a16ec04684ab096632242d888bd118e15744fb87dd104e04b40b580f90142054c55e881b103a272c44e87f11bee11fc18283010e7e192a046c53f039615f42f281cd172a32343838a7a80b7359c04687c1139e04c44c3833b02d2072c224805b0ade353c69b405b8a7e072c44588e11626323444289e5109a220c4a4833b172a179426d8a9d15721dc43a0877b1cd61e6428b88ab0d2a031c3f487d100b60ad4173413198221e8c1db408d830e359c0e5853f1ade02342b78131130e0a5c4aa888d0fba11241f3832713561e1c1c2879d0e4e1afc6e188e302ba2bdc1f083a5153e02cc62c82aa852f35bc0c3808d0ade04c414b89870f5a16ec0ea8d36852f1dc43bf879d1356370c1c288e3190907563c386f3191504c611c8d271b4e2a9a046cd670396061c383853f1ade02344aa894d12a622344f288e1089207345ca85e5064e04c44c383e7065626ac3ea88b109be39c40598c88811b359c0e5818705061c1c29f8d6f011a236447288db13ee22344f28449064e19f4098898703aa0f9c17182e5065626ac3c383851b5a104c14b85bb0b7e1f3444e88c90de611fc6e184a91b56272c24e87ab0dc61cbc26987ff08b6117457789c4893b1cfc3a087a10a2a190c22e8668852f1eb43a08a1d1902117405982968827072c29f8413149a16ec02b867f0de612a2209c53f0e823a0c28b41318cfa08e4368849d19f20bf40338cf500120e94539817b0e5102360e587070a7e32345ca85e509a60234442888713ca204433e849d130e31dc0e5853f14f602140998131016603e469b838517a2104a24ec23906ba1b446d382f716ca0edc60f408d8a7e072c2f284d30bbe16ec5ca8c8d0e0e11240e6832714f619f4255808d07ce26ac3c383850de6370c254879d16ca0f840ac817508272bdc1d2408d88920c9c2f284d3172a0a0c4c3808d04721b443d582f70ee22d944034297874a09044e2418792fe05a46b381cb0f1a35540c388d911ca236c4a4888d13ca23a42248335065e0cfc4c384130ade15e4693829713921eb2209c9870da2359c0e5870702d214fc6b7878d1aaa2b7c24e8ba90b7e1fc40398a0110f6245c4e2841308ba1dfc28e85150f562ecc33186f6975312ac3d687710efe28743ce89ab08b611741db85991016271469a8a3c95bf261c36881690f1a0a5c52689c900ae1e7433f83b6852f1dfc3bd877d082607e643e88aa830f359c0e5853f191a061c4418885110e25244748811107e2b7c2b7857903f22714663833f00a600d406380b90a260a8414b8cd90cbe198c129863113961a543ce87550e9a1dc45d48654998f1c1c66385bb13921e746938dc3130e1bcc69bc3e7135527263aa87710f56373437189c91395331e2f187ad09be1dec69b88b295bf359c6b781871106252444381cb0a7e32343838b950bca2b7c19a833f140229ec25689c495bf359c0c388870a7e072c2ef85bb0bca2e544418949102220fc646870715be27142568a7b006a3974150829701f2197c331825315b3272c3b5848115b22af2256c4ad0962015256fcd67030e221c29f81cb0bca2e546b7888313e62524408883f110a279464687070c2e280463b8a7b00a600d472e80b3018e02e414b825305163a2412b8ade98ef322405983e7155929ee26f88b3116222ec3ea877b198d280633b898703f2280430583b6830f359c0e5853f02d235bc6aa802d08920c9c19a832f067e29ec2b78579030e261c02b86d11a4e19fc3ac878518ee30a41d049c98ce22fd20fccd6518ae1d543c289c8830f1c1c3c685e309be22cc45888770faa104c0c383cb002607e403b808f130e34dc368867f13f929ee0e58449067e0cbc19a853f191a1c1c0b4878d172a))) (q (q (ReplayFast.packedGroup 6 0xfae38b871b09621372169c11900f501a616882d316a6002403484a880b7016c4e941d1837a030c096405b87fa016a0e3c1c7068a112202dc96b0802261c4cd840303a2016a143c0171c9e0f6c69082c9059e00240ec828709510e5e1648324850f019c21e41d1867224fa093cd1d130d038e201896512d625b43f1899a80b7274c1fe89d3139e25fc0e880e3050e0d043b9800f0b9a266c4e28ea30cce0e5c093805a872f1dcc201896d13960d0420a84170832106c20e89ab134e1004223838506721db47278987072e2f5c3c784a90ade01ac706848483a325fc0e8828788020fac201828683a3003c2e6899b138a3a8c4b2866708020fac2018987135625b4180899f03ca005c4d3841903a215bc7258685830a12b60338008850f266c4c389ab067225da071c9d301c6273c143897f03f6269a143c401133634044c340e381c6274c14389ce863b1614357878e850f190474089c512fe1a8c2ff86eb0ee60d046ce871707a6111c48d8927123a27dc3ee88e9127a0a1c5fc40e381c60c744c084ad13a10c764e289cf063a32ac6ce40e381c6274a340c76f1621038e071899a863b0d044bf40e38706100c200831d156e267c52e839f01c639444b346698da23252159c1bd01860aca24eca8d1b91104e3458614879318ac38b871508ba0d1449041b5844a199c0648341107620f441f894913c223a46dd839b0e861d1c1bb87ab1a561f2c3778e2f036a32c2132c4eb09c2370456541ff83fe329a02dcc5b08921bbc0da81c700b638fc2bb878e824f0d043338889115a1c7444288e91932221c41f877318b61bbc02d878f0aee330c373800f0b9a22ac45d88a5107222cc1e48ca909b9016e3338341001e17344a389411286223442188c111d622b42248c990e3a06d40e38127053e01cc41b805b04c90f263338883110a27cc47483af19321f2c07e837f0765016e49d894713e622344218449195a06d40e3805b0fd90e5e333894712820e5c3ee88eb04a632641e4826501f220d441b8d9100e600d409543978cce251c4a089431086230447588ad195a0a7c64c871d006a19a43f6858508ba36443e384f30a35049e0948127191219a2111c1590c9605fa0e8c7730f1e0d0462d86ef1276251c4a18949111a22b4224871d031a074210bc3f90dd619941a0800f0b9a085c3b8873f0ef61df456588a1117601f445889090446096c24e87ec8447199420986450d7623ca10bc3f90dd619941a0800f0b9a117c6c6895512a2223442188ad08921c6c0da81c70d0208941118217072e1a1445984dc8d0b22bc3e386bb09e62562340c665068238e4150825b0cd300d43e242878c561e3c143850d0a2604ca325c5930b4612ce4058789095112b60fd89a889570e1446f449d89ba06d44be408d8cca023221ec5a30309104e6eb8b711b050f9e39987350d7e1c121aac383078a029c6424349803a0a9a19acb3b00fd0aa633e8355065e09b4154432f8cfa0d546e9807a85c31dbc58f8a68852f2a942d085910952370c6a142959b6e146a087c10f02850116022814485232d444b641f7848a39420e6ca631d0903ee5138a531ce202b407d417981520f720bac4a70f122f2a046c2210d4e0f4a03fcaf712fd015611b8aba801f26fc22185031aaa266c02a8213074e003c03f897f12da299c614400f81660cbc0e583490a7e15f40078327052a1122007c32f0a7e072c1a480b30afa0234221802d00aa0cd403f83e907fe05a428189d3042626ac4bf89870f0e2f8c69380a10da2132c4e784a902ea154c00740a19a36258c17e82f701e6133403682c9015201d421f8df080ff110c2818055066a0d24197802d13a6072c29f8213074e02cc14b807f0ade15c42bc80a1002607dc0bc81cd1106222c4a488e1198e26ac4e7877f157107361098d47064e0b841a089871b9e273a050c05506920cbc2218213066a274c1d380b300fe15e42be856f0a7e0a5c0e587870f361f040508883111625244708cc712d90286059807f0afa351c170833880ff14fc14b81cb0522023403f81331a8e20344078811068225244f288dd1a1a02842f2400f96b628d400741758a7e072c0e6807f1abe1f543ef8449149a16f400788e511b61f744f2813302ea1472007c1cb0a7e073403f8d5f16262b044aa87dd001e04ca1a4c055082e26ac1c28213073d0cd622185031aaa0cd44cd433f985225b219ac33500a90ce64c3830112d90a4629f8297052201fc6a34335842637ca197c4431acd0156221850300a90cae0638d18863b100c4ab840112d639bc180895a860b13fc08b85348603005c61442e793121e3a02acd5500aa0b9c20089d285cf0b9c20189d285cf25b44cd8a7113a6261c00b8c291cdd0b8e5ec84cd17a60c744fe42b58b5a3562159c9ed0891015602a89be847f0e0c1d1823f045e2bdc534811709fe2cec058831f08790a5614a807f911623840e5853f011a01fa14bc1cb00a60cfc4088e2e852b221c445881111c2391c09941cd868a136c51b844882eb00441a08038811b16fc5ca8a4d11b627945ad407f8a7e17946468883110a25244f2853f16b63224046405b9a1232ca02ac05b082e106420a8d6f00aa15bc2be89a7135625b41c187871be2362c3ce815d0671015603f8d6700b6106c20e8417083210546b789a713560e0c6f8815312fe0cd402a807d02ea) (ReplayFast.packedGroup 6 0xcec4c3823916da049407f87d3113e11fc5a589c518f21b5c0504125876604ac1b7874706fa0dfc01782530556295432f89c50c8611fc44d87c7002238c2028c069037a05a43758153134e1d9c00785cd083202344bf805b023a117c3d787430e7e1dec3be82f307660ec407f80fd024a097c13085c111a2233c46987cb11761fc402884d9068a071c3f7888a85e71e1c2e685030886219c43589f311d222b44418449064e0cec4c382390f862db417983058f2a0282179c79d18f21a544e286610791074603480c3037a272c02d82f3068a0ccc19d8987060a25544a689510fba279445481d1026603fc3e9889f141e11fc0088b4b0a3a106c4e243058dd61d9c00785cd083201a422f87af0e861df418280ff11ad0c1643281d085e701a406181bd0dd61d9c00785cd08320acc22480ff110622144a489e508be1ebc3a0877b0efa31f46408a4084e325fc5338c25185208fe03f83a682a70234221897f02a61d8c3b2823f1395054e034805b070602344bf81fb12da06f40a98d1b130e0cec221800f0892220c3b7894905e608fe13883551ce208fa179c38313961bac3d785bb190a151c18241fb984a32120a9c415082e26ac0a98df0811b02340fd8a83001d07ee0468a83011a01a41a0805b0f1a047428189a7083207ec4e5876b05e625b42d283df1356004c3bf81af0892220c4f98949122a1eb43d5825308750f7e4b6876b0e0e0e143c38a531ce21e746148add0c22080c26442f383f6272c3b5841900d20d040de8449110627cc4a484810a8e1ffc5e381c4811b0d0402d80690e0e110c04687630e761d944e583e505e626fc3e08d47110a12044f288e917e625b40988987112a2714145866d04ee0f7c6148599190e0faa179c3e5011a1d944e580690682016c3c6811d0a060bcc26185a5002606bc0ec844904f2221447484c7130e225414544c783b209e41c187c30bde17a418281f7074a30a430882c70421130e046805b0eca272c1798c1487d7324c5d642f387060bca1f2c08d0eca272c1c1805b0e0e140c2218415082e26ac3c384c30f821f84429408d898e003c034834100b61e3408e8503011a1db41f289ab0efe0fac4b685a5002606bc0ec844904f2220c4a487ad0f5610ee2dd86e30902151c4ba43eb92e60f96046800f0706016c179c7070f0e130c21d843900f60bcc4b685a503b21e7456e83e50eda13ac240854719f617cc57a865d0a5e1d6c308800909522a24235803d0a550f9613b8c291ce10bce21c87870eda05a4240854719f62bd40d282f30f321e742d085e709522f0c307868f12050bce3c38add0d1a12a436d8a9f13aa0b5a046c4c7001e01a41a0805b0f1a047428189cb011a26ac632895507d222344b684490b4a06bc009408d9396131c007805b00d21e1c1f2843b087201ec04682f312da16943ce8c3f0b861bca179c787070605a40de82f3140e1e643ce85bb0b4216442f58305095205946498e63001228f401483a4811b01f402d85cd06822714046898707d625b419c85a503b233921f5c6650dd601a41a081bd0892220c44487c5115a11fc44783ea87cb016c1c1834107ca1752263c41713561a1420a800f00b6130e1c1878707b637c43b68707103625b469085a51c9e1e745ee8add095220bc26184c7153e12042a3865d092618440048c2916e5206e3b681690902151c67d8af502ca04640d38bc28d0b105c4d58415001e0e0c1f2805b082a0d042eac78705061dbc6ab8117023237c41c189cb138a02344c38bdf17ae07dc30a8009074a289c07485d487cb016c3c3815b12da0bcc3ce85a10b220ffc254832397ae261a179c6d7056b0ffc4c3415b8f0e169472782b518ae12a202dc70700b6056c0e6c0191335056e383805b0ece269c4e9896b13a6100c4b68401130e0ce40ad819183ee2db20adc1171c7501a60348019133601a43b389a712ca01a43b280de8127272c04989a681bf272c049c549012501a603481910e0e016c007896512da07942d289ab13ae0f944cd80df030a05fc548806b0ca633e40ad82f318d612a2034c191039a003c383806900b506260c4818d0e860eca034c44312ca25b40f285a500d235ec19180170ca72d4c34240698b4a07943c383851c96037c40d83db0f3a194c1d2828700d208146f2481b8f0e0e1406f879d030a0e940bf802505e6055c61a8c72832325cc1fd896513360ffc73f8986821325244f986ef04b204220c7c94913e606440c78ad507650a5622e86a5052910f64bf8be912c9073621e81cd12ca26ac4b6899f103510f6383843c90370f944cd41cd839a25ca297c60f12bd128e251852e90230cdc04645658a8615923d1c7670f4507ee3b281fa896f1da425b480b8ede2ffa403c73b196d14be03a852e8fff1d9c72047e98eca35ca1e9c66107a51f8e39d8ca28fc31e1c6c545658ed615923efc42918651f563b28a328f8b1d9468247a38846215a3b8c76f14d104063b68100855b090c15647298cc233c214bc7b5052d12de33184b68e4f1d944d2411f8032047a35fc38b15911aee2a78aec8cdf19bc43846b3871a241226ec01911fd12c600c88f8860b1dbc18244858eda2ce2223c319131d10f60e6805b001e25943c3878d12da16944cf899b095e3a2c5658b53170507361c581cd12c910763a2851a839b0fec1ff8987039a266a20dc56f18f1)) (q (ReplayFast.packedGroup 6 0x25b42a58051133604044c381d9166d040602880d587f2266a028c15b001e03542a5878d0a0600b4146896d138a0e0c14b80ed147e0c6c506879d139e2d9c555875109f625fc109869508b6119c23781250012199c31986df130e080c4758689123e09fc4e5848319a900b6016875302b6003c281844307060ffc4c38051012e169c5188aa71c5a1dbc3b08613181a1ce40924097812e349a034c46f001101462a1800e805b056c0348753005a0d0419d897f1a36261a016c9c500a20e0c0ad800f01aa152c2ce802d037a112444488ad07fe261c68d879d12fe1a5436386db0cce12a438b84f90dd607344e5876f16f903562a5859d012f1d5c5738aa680a3003c06a82b4801f056c4dc8051139e07144dc8051139e025c33b815b0d9204044b681cb001e00643b2899b13960f2424080d7190d072e36487b513c616941048aa7041d04064dc8051139e025c33b815b0d9200b408089bf001e14fc39d80190eca0f7c4cd89cb0b760f242408e0e812f26e402889cf02b6025c0e2c9a70ece0a5c0074097937201444e7815b0886071404b899a838b07144dc8051139e056c016811d08860e0c0e5896d052e003c3b289cb0ce233ec2408dab090a0edc61483e4839707144dc8051139e00b40de80c3020226fc007853f0afa1cec0e58b5f0a2d04064dc810102b5072e3b2835b1395071629e89b900a2273c0ad802d023a110c0e2899b0706075414b800f0e761d944e58671090236ac24281cb07d625b20e5c297137e072c1c183ff17e60f7c4c388c70b761b444468e0f0892002409281f7064e25820e2c9b900a2273c0ad8443012f00640e2809687d70edc6148c8707cb0e946b4800883ab056c29e89b900a2273c0168415082e26ac14b8df1137e003c3d8873b0eca1e944e58dab07be25b41db81d487bf030c6a4423188da19ec23c83df04622984708800887bf11b428f8a7d0a4e183453042f3832226aa111c5651395054e2cf854b002e29845b38bfb08de054c00441d98b3e0bcc00b843914c207641114191870a28b40fb839e817f02fc09540d58a96105420b89ab17ae03540c88bdf07a31d5c3c583548323073427d8c0d03210f2602a8c9316f200220adc9d302b6274c201840112d60ace1c282b286b7120467d8671090a124424c800908d637221aac521069b119c25443458eb618440e6431b87060c6a199c68d07c10c16365863e8447005c0c2822309590bce18280170b5201ac23a82f2863728b4642430587162f5c72784a885e7002406c8e0c85670ce41d041538c96054a143c78b0ec109c6302864284cb03ac0c242178da61cd20e6cd511bd506d630586bc81ab163c2cd409381aa35c2016c1b5039a2594049899b0032110c016854d093d0396072896e841f1ed464f4201805600220f4c3751355074600b8986839b024c6f641c78da2261a0e2c7b507f20fec4c3896d0da225e20dac9b9036a01444e78093133600642218965005a0a5c4e941b58126056e1fe899a825317fc4288b0c81c716a42cb84b281270e54049844301c625944dc89a701ce1d9c016854d0252274c5578e71182904a64b28395012608044dc412583ee0e8a091c4150dc6316a071c3950126259455b80e71371024e07187650ece266c049896481c7038c4e9800f02030144034c297139d016e357862a80a3014459b805b00320146028899a80b70494028805b00d204742818443001e266c4b68101095e16943c380170246054c004806702520d6c1a6807b03b2055c0c041538726056469083e106360b3c0ec843f0302088c0d6806b0a0212a2094c23b00ce2f8c17a82fd05921b6c0ec8b550951048e2d287871596054c0f4806106b606040c2815907a203d40138bfc8203016c007812512da16940348051133603242e681010f0e1e344bf834107f2261c63c89c515a6048c224858d110a34a434b89e113ca16ec45f839b134e1d2456582650b1607a45f5412392fe01444cd834100b6003c092896d0b4a1e1c03480c902020fe44c38c79138a06d450a81230252269c26e893916ad04a602d800f024a25b42d2878700d201444cd810112fe0fe44c38c79138a199c1a081b5142a04a4629845d08b606bc6c18253005e1e3410b826513961db449789cc820301440e68419082a049402d878700a201a4007899b12da269c06486bf071634841ed815b020212bc0a9c38b1c9e1e1c6908acb002e0a1c5eb835b0012303c4b14101938a10644d3899b082a25fc1a08ad30cce268c1298a1b06322104080807b06ee0de4005807d192d04960288752811b1a44107861480a30234050897300d206f40b4805102a6269c3b3800f083202344bf805b023a140c0e38449110627cc4a481250a7a19d43ff81c50b761d6c65087ae838f110c193833b130e08e43e18b6d060a08e45f18b6d1c8a1e1c3b5879d0db612a449985c309fa15b40048a27144a007429d864f0c9a0aaa092c05b0f0e01a406181bd00a21dac0a989a70ece003c20c82b3089203e444289e5024a1e643ce856f0bce17ac566412580d2054c4d38419056603e40288767001e016c1ff89870d8e1b6c25485c309fa2af2028c08d00a20286138896c80a325cc03480c3037a05a40a989cb0dd6269c3b38419011a25fc02d811d0a06110c3c381d100a225544a68951111a1f7443788e91152071c2248d5f064e) (ReplayFast.packedGroup 6 0x113a499c19d03362a12498c76b090235b2071c15901c51b1616786c505f524be3b78e1c92472cec21a827c924332d414f80350f99246633b8a7c922f08bc13586731b512426371865c920b19ec58a404583da011241bc675106d240e306800891ff18243b048f98ee6199435583370dd6316a479c59b1355223644688d783b62b9226cc48109b123262a18c1291731e1c6f3842f160a114c1a98dc486ab28c41aa402184020082459c6c31c4122c63db8b7a915f10a43778b81096106ee099812f03762d6244ccc2d1131098e48a8acf04c603f463f48998ede0e343b0488f94ee0f72446c30908a210d460d449f866e127a086c10d077d222e22783dd02ae2e7a189c02701e10c0e2298313033a2bf20c9c8af0d7100de12e837300320ed45de819316161bfc1818083006d047e12e85ff06e60064064811f117e311c42080ff10b2217c23f89f70fb2227c6d986ff006a1f4a444c68f0992076c5a7418787220b440c3488786ca2e6a0d2c0070596005c0d2415b82b612c239bca7700f62a5c22744a39a1604446e543d58982132c033815702e22d3c39b82fd13be0b241eb83d5094601ea092c99d024a25a20c6c5bf031a177a442c5430a61220e0608d388f67051c20a8df084cf19f427682668237046c29b46418b761eca046c6410119147e28f89ca8a0314044e541cd839a272a1a2c34513950f9e32083e688271904209488198d2272a43bc6411bd10c8619089ca90e32acc4e548659a2e272a337c66f1395121624289ca8d671acc4e548579786272a429cdfb1395213e44c89ca909b2af44e548399c8a272a41bca211395196e32d89ca905f30c44e5482397ea272a40dca931395204e6d189ca8fff36ac4e547f1967a272a3f7caf313951f8667d89ca8f8b22044e547c39972272a3e0cbef13951ec632089f08f5b2be44e547a595b6272a3c9cb0f139509d613a89ca84f309e44e5426f84de272a135c26b139509de13b89ca890312044e546fb8df6272a37ec6fd13951dae3b589ca8ce719cc4e546758cea272a336c66d139519c633889ca8eeb1904501427d8c8209f2140c6410501197632e89ca8caf195c4e546558caa272a32cc65913951c0e32087028c1f183c4e546098c12272a382c6410e091d8e3e58762818b0314691476d839217923b1c87908191d4e32f845b0c5619d42ff89ca8e77084c40947398152139a38ec4c908a60d9453b46f9809604443488a6f18351bde3c38bd5104a306a379c75d153200a461346ed885e0e2c1ed46e589b61b861a1871c85e7251447782f28d9723145ad46bf8f9a290c1a08c608d7b0d0445246918a922e720b6c16d08051a3e22c845306be29da2cdc68d03ce369453b859a8d1b114c22c868586d629da0f0c1e303c229dc68140e381c605fa327cda508060b240b782f88c9b006449145738eee15cc3c7464b8d563012324c3371639042621481088c2b007c04d46118efe29122f7c6f7123216f42df8107114615fc2f281c90fa506c607f81b1025917a61c28e7114a610cc5818153135d17561c28a8a8b370d5c228458d91d222522c5c57d102d15b63c6879286230ba418882d68acb11642298437173d099603382648a8f03840c2452f935a32ba295c1c9006a179404582a08a3f19c437c872c88cf16a42338dd08a03182459544e78ace2d0a26cc4ff021614da1b1caa506c61e0c51844c988b211440f68a76826b04d40538d12898f094c25844c3866e2102259c6ed04b61922257c343053d12b63bf8ccc893f087414c44838b0e1e3c4a280c3118a147223cc677161111d60778a0488df116c675446b90ee1032224c3430662290a21fc7750d3a1e3a21dc7890ec110e600b895a839b1dac27b8761070e0732138c6e504e1106e53b8bdc88330c7c1534417859e243c17c44039b4a0b24732440185aa0f6a1ffc0a9015604c21fec747116d083e19b820e87f727dc4f986eb0cca097450543eb8f521ebc1818d5a87d3036c5b641cb8706072a1f2c203040e0f021efc6c514b10f261c78be486c739344dd435b89961b821a0c22b1b610cee4fe806100f506f62bc85710a2606f2199c4ef14d90c166c2862c85e71e3c39f88b6856b13b459041fb933625fc4b6838303f50a5e2bc8b3484ff0dcc1ba899c84cf012424a4261961a344400d42179cea2eac3cc421189e2145a107c66704420a620ecc4e706c6085a04fc18b013d07564d689868397045c55f40e981d2381a0e2c68f153d06f666c862e830f099c108415b86161eaa0a9c7890665035606a8cd90c5e365431541318f1238da092c01713050406234830481ab15dc664402d88e62712007c15b001e140c3c6802d051a03544c383fb13360fa417940d5801e056c01685030f1a0ffc146409787620ecc130825f16b100b60ad800f088600b42a18097130e0354007802d0a86110c0ad8097130e2abc0c3402d805a003c221810113360fec4b683f9130e054c59b410182b6003c2a58aaf12da0ffc1f4805185e6261a016c00f02b6110c01689930202261c36b80510b4e28c4553860b14ae2b1433b87c082030b6c6bd815b001e00b4281838300a2169c5188aa71c5a1dbc4984051801e11cc016c15b001e140c3c68443005a25b414680510202261c0988d270f821e44553846700d6347a080c0d5005a25b40ad800f0a862aba028c00f005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee4500896f08ad044e4cd80c90aca27146fa867b001208bc089874f151e16e2117c99b019215944e2867b1c5208f42dc402192b2214c4eb896512fe08bc4cd8021137225e415389a3082a10bc4d5838f077e15944e2867b13bd15964e7877f13360dd400c85ff0cc2159429f8b6312aa25344a8886313ca20c445489f507360a5c10d8806877f2e245d0438f885e0e364d5899b06930fc44e942a7845e266c4bf82a31a160e2c4d58043054e08ec2dc4021845e25fc4ac82a310a6275c4f189d313fa0efc50182a1071e0e34685811900420d2422785ab03ea1672501c9fd00920a9c4d1875f071e0e346858201004e34ba500c1f30f72115a4fecba117120a364cd842f13560dd43bf8ba1082a274c28189cf189e255443a89fd130e0fbc4b6828d03ce01840c28a0114c2051c1168a22940316ac0f38e0093fb10bc4f8c3ed1355278e117899b12b2278c4f6c42f016d278e4cd80b70716268a19ac407133508be19a838312fe0a8c4eb82a7045e0e8c4f18c29003a2cec079422f92b225fc3b7822e854725644bf82a310a5279e03f8b3085472e7c21b8359130e0d9c1a9832713ce29d41df82a313da38ac4e249ed939e0bc4598899a93cf04645cf49e3981a33da429c95910a625fa1a4cd0b1202009c1a449df886e2e845cf8b8693b30fcc0fd49d792fe1be44ac402b84ce00ac19749d5807e381201dc0250075043621b810c93a3012c2a88142939b1eec4e747ef812626e227dcd0b0fdd01a627d806884d730b4135895a937b152c27485fa92bb26f4455416182c20f624abc089039e177a21cc95d12ae10e4530490586a6306a0bcc0ab02f1090e1218904811302242ef49698f6e11e22eec04b0a9e0512044c0890bb919563ae86548acb1ee42b2896903be2e7c2284081825a020409749cb88521eaa0afc393111e057c03d441d8196118420e8d2a93931f2c66c821906fa09543fd49bf887e32643c7873f0c5634ac22e885c93770d7c02f82fc935b29dc22a474387b60f842198b0082e305c420146cb8a7e15ec0648eb10e861ba45ad418b8a7e15ec06482250d46062c3658eb09353089c61d49a580322daa4cfcb591b261fb2257c035095d26761b986ff17820ed24c9c4151779263e21789a2931319ec53e42a18ede2e845d78bda80630d0c01882a0930b29dc1ed49838bfa19724c0c1df0b8e17e24bec07d012d25de2fa84c10bf11a06129868092d72b0c5178b6292d32e840f985649267114422981df173d0d761ae8b2091a31dac2408ba68be31a0c2f848cf8aea3102449c42f0d1e11444998b4e910b077c0f9807a8f2721bc567453380920aaa0eec1dd0aa204443c984810a6609e44b44563822207c40a184a3008e2e844bd41dd8ce2154427487ff0ed612044b5879310261264234827509522cb45d381dd0ac51ec62b385ca8cd713a4338868309020bcc4b585fb09322e946e442f38f7607cc0ef82f28b1f13e42c789d88adb06dc52143c587062e4a1a2c76b09ee221201cc893007107361a281cc810302040e9427f92b22a9c4be8977119e30e446887870f620f1413f8b41135509fe4b082130f0e1d343ac8e170ada06bc4bc898101f219ac13f839b10b227cc4d581c1134d26064d589b912ca0dd429f89e692f32bfc4dc43c58f6225f44bb88d104261e0c3c383c51356269c0e0886713c222fc1f683ef0166261c4b6806b076e2cba1e2c97d12ee0a0c468874d0eb204441e247b18f62266a1e2c3c5078610d44bc497d98721f145534979840609f24bbcaa712fe19ec61c8755164925d65d083c292c31ee44b0497383e62e823d8c9730cbe2344123824104261e1c4d58c9312fe261c3368677139e0cdc4ba87b1134d25d61bd842318311ec63d88ab692e730e462a48d18f0a1d5461f8c4d154d03c60b480f0919f1e0c5188472911b223418446478e8e0eac32345c589d6124a2b1c5c50be505362b1814c8ad7279467745698ad215ac3b0427191a2233c44e88bb08fe09c24b7c1df00f508be1c1822f04d22c7c7048ba1173e0124153496b89021a0c24849698a92171c03d8b2d09d612624b3c66d0c122b12442c481110925862d0879e86ab0d542ce879a85e701ec57286fb0e65047e331811e812f1da404b41298ed204a20c5c6a305e506260c5818882131d9c084418f8ece063a47cc76511f1151e0f18546896719942594933833e24ca26cc54909b1221e0f68886895b1d9c25646118ece18421aac54b06a903962a780e48f7b1edc4ac45cd8b9a1ef20fac5cd03e916d62e685b48b6317342d845af8b9a16ba2e5c5cd0b9516ce2e685b28bf317e44df45f38be626fa2fbc5f7137d17d62fa89be8be317c44df45fb8bf626fa0f7c1ef137d07ce0f989be83bb07744df41df83be26fa2e1c5c3137d164e2c989be8b2316444df458f8b1e26fa0f8c1f1137d17b62f689be89d713ac4df44e989d226fa2e3c5c7137d17162e289be8bcf179c4df45a38b4626fa2d0c5a1137d138627089be8b3f167c4df41e583ca26fa2d2c5a5137d1eee3dd89be8bd717ac4df454d8a9a26fa2cec59d137d1ed63da89be83d707ac4df47b98f7226fa2a5c54b137d257e3618ac48dab1b543e243558eae1e0c3c2835492b71dac24086588a0308f42804959801e26d235ec09f1bbd1ade35e86b6927f11b42a78a4e921f243c17a49398c9e) (q (ReplayFast.packedGroup 6 0x1abc0aa88a3115612b440f884b12aa2534161886f10ea20c41e78acf0146338a0aac37b0ece16f43088955129a21bc4188acf09de13c407c88c9137103a600789b504ba094c4b6836112b612043ff875d185a195c074833f0df61c7c40b8da5067605540bf4223888a271433389cf001e26d432f825d04a60a0c16d88b91336088c2cd87b713a62484392896f87ea26aa490c25304ba197c22289c511720a0c33389cf0446166c00789b50f6e241620589d28e4b0e144ad8481185a195c19f8725074a1efc126459b920a25b4205859a92231d746168e84920b266c00789b502d20b6c4ad84810eba30b432b833f0df60e946d28c5e8b372a944e942239172266c22289c50cce273c00789b50cbe0974111896d0b36274c3db83b70e871e0c726459b801e26d412983a9120a105421189ab070a166c3dd8743071e055c57289a1144a2b623a1c74307b924164e286b10ade1d9c47fc7730f1e24ec4a487ab0dc6120432b459b801e166c4da4223844623e61f989aa8e871d544ad45b381f22132111c743001e26d40b48445138a199c4e7825d0f761edc11185b28e8722e416d8445138a199c4e7865f04ba094c3a1822313711d0e4cd8385001e26d40b4850312b612043358755185a195c2d98b91042e238c3a148b9888a271433389cf04ba101c4e987ff11720edc202896c9173003c48889b4916330b43ad85431192088c70c45a18b22168425444458c2e09742224235846a261a445ca6514ba33cc429cc93074d205e61680088d532a8c140457f8afe1aa23f4c4eb0be5181e18680890fd90236303808c8f7b309c4c347b198a2261a3b1c1bf0186162c4c6812c8e9f15ec3c747378ece10ac64d8d9b1b1d1c761b089868d5b169c45844af875a12bc4d48b588d57253c4a0876708462e143c785bb0ade17d223bc75f0eae13f427f83db17be00241678477095119e6375866504ba1da4355833711f21c5c214842b1236249c4f98843077a24822dcc7c71935163e2bd89e511d224f47358573137d151e20a845088cf07c43dc845284d717fc22e88068227044c2f242318b7a354a089c5550bc503962b8851481c31454279808b89e22172037c7570f061e141a68526805b26e44c380e1136a01bc01683550b56150c50b8b6909ee104c553889914c100b64f88113139e16ac045897f066e0bc4016408b8f0e287c1aa8113139e16ac13589a7011627142368c3f04622bc2045c01905e2384c330832d11ce23ac4fb8949123e022c5a540e1937216ac4cd8b4519a633d40768e0a80df26e407085ab136a151c528846701ca2b44037408b8dd611fc44f889d0b1e2b0c38b808b09aa1f4c2158d5c8b1f1a6c3568e231aa62292135c26b085e0e2c44545698042269a2b2cc2f10b910063c483910801158e3aa860f0f3239d436f4539920a1c7229ac5bb01f2215a24dc76b0a6238543ad87570cba111c1ed447d973e2dfa1f3c1b708560f9a22bc583102d10ee6878c36882713dc4988c4b03f50d563dc835483f71dac0fd42a98f8e0aa21f6c54b0b1d0f9e07f818f0b7e06621c7c1a70f61016e21f878f0d5e22aa00ac74509e6016c06a400d801a005414e431b86fa1d8a134c71704d21c5218cc087197d0c0e2dd85f285c30dfc63142a9993632ca152c7a90f5610ac2e042a384fe23fa136c7bb08a609b422842a18aa2158a146c30308a106760ce807a84db077c572426b8dda0e2c6d28319131d07ee27b854303f509a60458b4c80d301a4294425784ee30b4338895a84a319d413541cb8ede072a117c5bd0efa32341868089031a073a0fdc481182605d450c41cb8c1e10ea0d5c6650a71066e12e8ae113f2376a0bac1ab0b95023e029898d148d023612b8a9480931654578403b92fe28b4533807f181a0e9a010c03b12fe023411c898712b200841368049110a0e5415189d9045d0236598803a809300ec1ca897f004209b412989590546214c4eb8965011a26ac3bf804913a607ec4e18b3113ce06fc4e282a50636072c4dc84150afa25944dc853f022e13fc3b78765149a16ec29a8e0f090e11f404789cf0cc21fa2047c7b707cd012604689ab007625fc1ca802104d2012411c89d9130d023601d838312fe256421781cb190901261fb833f074d00ee4bf89d710a60a8c4ac8021011e023401d8679011a26e4236838f174201242768543093500ee4cd89b904d209b408989d312263694227843717420aa402484ed00762efc12841138f7a0d8a047c97f13ae214c1518959004202344dc826d0226274c0ba828d16ea113c27b82e1133625fc010826d12b236944b68853054609a4047838b0a59023e3b7823b0542023c4dd8e270f22104c3b0417584da023408989d313720a346f783ed07161e1c1ee844f0dda066c54f817500060b821f6c987077f27c44cd411393360a9c2178112871f37d417042a7816e266a117c44f085e26aa046c08d13a6266c4f6808d13a6266c1368113881237bc4b6408d933602343de88b9135629ac5a0408d92ca266c064850304d209b412989cf022626ac217838b0f0e37bc117844f0e6e1bb41ee896d0a7e023c2be82a705ae0e3c71382fd011a38f43b78568871f084c11e84bd138a23d46ed42a7885e0e2c3c384a5094e2f742d8879c8227266c1368113082a0b841e583ed130e35e45a0411392ca09a41368112845f) (ReplayFast.packedGroup 6 0x1b7e16d88e28db7358c4c346d985b62a7a36bcd35130d1b4e46f89868da3229c4c346cd9296261a363cae9130d1b065a78986843f087c4c3466b926a261a32acbd9130d191e5ea89868c872e3c4c346419776261a30cc825130d181655a89868b372a044c3453b94b6261a030c061130d017e02f898685df0bbc4c342c7858e261a174c2e9130d0bae1758986869f0d3c4c342cf859e261a166c2cd130d14e636389868a5f0b6c36f406780ce261a165c2cb130d0d661ac8986849b0b6c126436d85b60db216bc2db05ad0bee17d898685f30be44c3406b80d6261a28fc6d9130d13d636d898685ef0bdc4c342fd85fa261a259c6c1130d12c636b8986847708ec4c3422d845a261a119c233130d09161228986849309244c342398472261a1afc35f130d0a362178e1d051a2a82222cb0d12e203e460e8646880715ec4f288e91792397a1f4c9e511d2145c3a28c3c879f1cdc1b7435186a2261a1d9c41512fa29da1cbce1f1bb50e3e03c81db17310bd62a282f485930b244c342f589ee28446a8800885a31e1c1c882d1130907b629c84c8807f0bd425889a5082a03e44db8ae903da29e401f802302810dae17a898686c31dac26c84810cea09445758008810f136c38d80870bc10cee3bd8cc4863b050c053814486031d6c35d893e801b097425b822511fa218c437884316ae003401b42f38a5e261a176c0e719262d82171c1cf162501ce039890c85b31b6c3db836105c6087a161c9f3129224543d5825312110a3e19b8d4a85131a9c602424798f2261a11ecba108a1088e1bd892883c313a433882f283b3091c4c34199849619b458a4171927a279422e8b97063905b6531898682c71b344c341618cf608f46ea41158cca1bac26a89f7129208c407487a90e7e1dec66b864281d3199437584db09aa16fc3fa860500ae388c25940e38ede1a4408884d90082219400440cb8866058200bc01702e2079c6d2840302da0b240ac816f121e080448085270eae2612051c94913e616fc2158ce1031e06240cc409989021972032c36b0e5d018e14782890cbe0974129800f136a11144e28667139e088c4c3806300ca266c04c89650146274c4c3800f136a10244b683f103c226aa051c361043e1b4428f872d0e6a1bec27184ed183612a403d84550aba156c0d4884c8133266c00789b506c2047405180cb13a6087c36884510a3e1cd40cf83b709d202640fa40cb801e26d405181af12b622c44dc885b0cd5028e0078cff136901960318445138a199c4e7800f136a088c4c38361051e197c12e8253075201944d580a314ba25943b5895b090213fc4588657137219ac37186fb0a7e032c22a8441022a380a065c77f0846003c4da8767035e36944b680c3180e04cc07c880d0a76252432040a384ba197c1478445138a199c4e7822300c601944c3825301461d744ad40a383ee003c4da8e7d06c200142408657074a1bec01182d880cb261c00789b506c2094c032838503ee028c2408657074a038c014801d0e421252051c009102e2e32032c987001e26d41c2884f06c2019427487350da612a43c5816307c20bb41f4866a80cb261c00789b51112094c1d482c3130e003c4da888912ca0e1442783610ece105453b84ed03b21cd439984a90da21b8c3c5816313a60f843b982ed0f560fa45b68955137202cc19c87dd0a7e2c9a031c445138a199c4e7800f136a088c4c383610ece197c12e825305061eec3db89d301d2213c05f896d0812266c06580a30aa616f42548063089e06445c28a771372253403284f113ca24b45f989648197003c4da87bb089a032c0fb8a5281970ea452e82c2814711144e28667139e003c4da87bb0f6e274c129825d0cbe1d9c111898701d2032c3b9836104b2018c22788ff14ee1a7435780a300fa015c64842c392b613fc3aa83c7144a0e3c426426583ee2db4071c1f706a20bf40118008817f003c4da884f06c2005c05f80e302aa12a40ae878b04ca002403382fd004e05f2132c3931a42223c219843119ce2edc1808dc682ab0d840358b1b02aa371c06b8c8e82ab0d8458d806b002e002410080271a3e0f540be40e3801e26d4065884f0f6e274c34a86d30e3e23fc254841502ba393c4838654817f0d8405f40cb8f6e274c3dd83610ade160c2bd896d137202d405fc64f1b4a113438f8396816b005c530826501c60022051c94d0446003c4da80e9079611144e28667139e1edc4e987730f761d9c147865f04aa1864311869d0d5e22ac43e80a3016a20c41b8837f06e621744cd840d129a27944aa87dd0b0602fc4b28b491a0e26e205fc1bf017d02d632f8445138a199c11180e90c32188c00789b5139e1edc4e9869d0d5e028c45d869512aa21bc4c387bb06c21d9c3a483b3082a326c065840913360e141a880b51d0a259205ac1c3114a25543ee828f1cba04ac29f80b509e9032e34a8987001e26d449c896c81472554431894d001e26d44e787b713a61dcc4c3876704ba095412980f9075620c427780a310ba002c065896d002e00241c9815502b2266c4cc80b08197028c07c88a5129a279400789b5139e1edc4e987bb0b0613d43d280cb0a7a14720aac38512da0ce44ff40e9801e26d422289c50cce273c3db89d30ee61eec11189870ece197c12e825504b2094c4d5837b08460fdc1f8899b01d215bc47f86190d3a))) (q (q (ReplayFast.packedGroup 6 0x16b44b6415d82ba25b20b9c17312d905de0bb896c82af055c4b6416f82de25b20acc15912d91aae3cc8b070f3d194e11286528c0f0634303464f8ef21aaa01bc225006d11163a2880686d31da422240a38ece028a015c369005504563b2811481d31d9407442a58ece0a920dcc429037105c62c28170851f14fc3b141898ece06220cec76f03390a2633382888357199c147408d8eca0232072c4f101c900e63b281aa8023004401c458b8a7e162a20cc44b0831063e215818e84e708d413942d9894a0b620d2c39103490666304819883970e2c0e546018c16257a2fcc9951bd516463c185f88577164415d41018cee0402168c07705a1091e13f824689b31dac26c43c98ede0f22188c205062117e63618b76840f19944d389b913360334103434b8b4e20220c9c34b0326215215dc7b90575151660d854501262e622f7c6950d621e644e9420786e6087419b8d3e816b081c28187ef0169043e02585491baa2e7c0ed810e8a47093c1b58d7705f90e8e2918d3307451746727896c8b87366c14c41e58af615bc2c381e512d916663ac83a489271204249459785960f820f7c55103dd06160c2896c83df011c0f781448a6b29947424509910229740b680088773184429a83b886af0d5c22886fb063e195a264c3f11335115e3118e5f118e23043ee88dd193a233c22b4483837e14fc06184831b7a116c40788db026637f422b43b793360e144e987b71a9e32545dc8dc284af25b412b8c29156d05562be857b02aa25b20a7c93d13ca21cc211837b0ece14fc3bf80c3018e02e44b683b7106214240aa8b8518e212b421f814f060e17ba0aac15513a50ede3a286030c02186c3e885d10a2907463dd842f080e22c205fc3f1080e02fc42789aa82ab1edc3a187b7076e2a9205fc53f138a089414180190ee615ec1f884070812358436584bd13561c744b686950d3a1abc46d894d03a2193c0aa84c9031a12a405f89e9125637e20bfc17f12d90c2634185c30bf109b63dd830912e609b2276c4ed18b90f5608e83d512250f8e4b2853f11050e76334899a86270f8c4d541e1933610244b68597002d02d61038a6101560e74189401792da266c1f880b5002e26aa05ac40912da0fc405a89aa80cb13b403241dd89d207843dd84810d06077424c85fb009a23444e3453b8b3225b21e2c4f90f0a0f12143c38b050d09162cb896c80470914416801d004614ec1ac8b1706d51d463ae88170742009c1cf42c38ea21d6c3bf82c28c2711c43de41e583ca184a2f8c40907e223cc4b643c187821ed42c884e90b8617c21e1c0c3018226421e0c81f12b106761e083c304f2067240fc7b50e86370c4b084a88d3f180434f862c8e7b00643b3898a81db03b44b6414f8ee60dec2118ccb0972053c40f805a8e2329dc1ec470f89ee150c38843ed88da0fb4179449d8922127424c45198e8a186c28c4669880e274a279c04b16fe219413784f300110b7616e85bf0e1d17de1ac8458832f065c13442cd8e060b320ddc1b1115e06ec6d08a0e87f307246d08132805b0fe4016459f8ed61cf2016c405005a25b2279cc1b0639100e2cf896c858f1ce42fb427384e60b1c5f3401591d227942bd84030a2a089c00a41eb83d625b2176c66909e50ade3dd82b704d9039e236854f01ce2a1c17647f1932a34b23e0c1630fe11e0627b88c882c30d640b0473d84a2136400446b98df60b243e046b383e2191a354c221041e0a3c45b82530dc6260a349c78112151a36304827f16622adc1e280ad19251a160fc840c8943128435c465393c223a449e839b1b5e1cf43c74641859e0be220bca9907b90f5620383f112ca26ac0f181d10c262d4c320800900ce05f40ae83d5095212cc20b464187260564098817d00c201ac53b86410951184e0e88b531716194a216c42f0d650c3625c85bd061a10b2235c46b193513ce0e38799001e1e0c4da82d9154d0bce11a82f289931c743278735116213b453b42b794ee07cc346412984421dfc33185ff04ba0704211837b10ce21ac0948cd11152349415b87fa88f71a541f442b5856a1a1426442b588a6235c264400d8cc60032157c6a9055d047e112811e84cf1f2c0db87cc805701d415a8267005611ea166c613059a1a4a05dc4f30176145a083c53f18b612ec3738107124a23842c5426b88c209aa45cc1c9193503866308633166618bc35281bd0c06038242dc461018e2cca034c0690a451d7e3c1885a87471d7c4ca824507451d7e3af823307450c5622c8bc5062a0db201fc03f130d0b6616c898682c305844c34017802e261a458cd03130d09961328986817f02fc4c3415582aa261a05ac0b5130d158e4ea898685b70b6c2b1402d85b600b223bc477130d22ae7138986901320244c3435d86ba261a453c9bb130d19a633489869127224c4c346c58d8a261a444c889130d22064ee8986834b06944c345018a02261a337c66f130d21964408986907320e44c345e985b617a242dce35130d1bde37b89868de71bcc4c3464f8c9e261a427c84f130d1a3e347898686b70b6c1ad43d587aa261a20bc417130d0ffe1ff8986904b0b6c4f747f59c7a261a1efc3df130d06460c88986826304c44c341c585b60712329c653130d07de0fb8986895712ac4c347a597c6261a399ca8f130d1cbe59f89868e5b258c4c3472591aa261a38fc2db135d) (ReplayFast.packedGroup 6 0x142c02989e916b20ae43fe407f8cd2003c4da812900fe25fa0cfc33f149608fa03fc96f033e01fc06b8e70833f0e1433e86cf074e36a4714833f041626120b4c45908a2079c53b4129856a259400789b50cd2274c1b187b70e4214fc2b381bf02d20a0c0948413134d04a64e2802b0cc60e543db856701861d9412e812913560edc3c384150bde11ec6048867101e0ca41d881330362365a0b4c9d3001e26d43db856712fe00841b3845908a20f1c0cf844100ee05a22b3caa50d761e0c5f642b5939e159c4828567001e26d43db82b511f1159e334800f136a26c400f434583f6159c1a2410d84a6043239cc7b711191cae43889648cd3266c20286688e1307ac3dd87088e47011c27d4721939e0d8c4dc4709880626f2334c99b0cd2003c4da89cf077e1edc3c386ba8e0326e471685431261159e122856702fd1bee1d38a2d03ed05be0b783d88d1303ac0044305927a23a4182434f86be1b041a7815702be1a240be438780a60a5c6178a4316b23664630402392fe08e436d8a53004633d2089c12d01fa2d643e583f909b6044c633426784ba17fc1b98667044a2d5c420885910be27dc47684b70e1222da126c4ef0b65047e4d3811f12c9068e2be80cd0cc62d5c42c886110be27cc46287d911da107401b413b86b21fba043ce6b010e099c2ef40258a7e19842ff88bf10c2217c46288ed052e30bc630885b1892229200fc1e317ee0e8473883a7070e093400f8025027606140be856103451b3e3ac8a67067e0e822b2c57d018602ec2b246c3933615a44bc88be8d771e64552853b1b85177655485dc855f2b1c15746ab941e267a345cafb09510a461c987b481bb0374148468980ce0022342c2830ad1195e6bf862e813701ec596809a8cab09ac28e42c78b4a061416381808a5f1e6473a86890a5d185664a8e750a5d17ce03085d90e7206122f4c50912c9139e49e88e91b0e1e3c21f845d0eee1de4342425f82fa0f740338a98811f14fc047405f80c206140be815d02b216bc32a805f04bd12360db85bf1499097e1658008827f079c0eb8a770d821142057c4030a9a2aa412f8145027e05fc24680af09ce17ca2b9c1570ae50b8e2218415174201f41718a9c8bb71a2c344882289db0e4429b44e589ea1b0a248c15d0bb2060453b82ef85de0f62235ca251099111e2d2879e879f1e143cb43c78f0e353c2f48c9485b31ec44b98490853f078c0c2813b02fa14ec0d1412183720a7c6cd8121079d0a7e6cd8073053d06e60298b5d182e11ac6a64073837201ca098c54b05b102663b5838507b20f1c09882c9088e1d543808098893b16a403581848933223c0ab807a892b03b4738423d8f62075c0f386c1047912462288453069e221223cc1f31a89104e1c181188787055c1ee43bb85f20bdc012806c80bf017c26584c10c2a0bf21d1c2490a3e229a01ec03d09ca026a1cfc4ff048600220a6c4f70d7607ec1a284d90ed62a6440b814c86c316ac0768b6886af150c1b08412839b150c0e688d103f50b660768403074501365d2804c85af256413dc2b70f760f0416b871d04f60b4c4e942d7856e0f0410b42d387ee26aa13dc1eb08b1085e4b789d28273150c20940cb98b2125203cc4a700f20b5c0654119873e0e84412802701e500ae240876b005501362488dc9093100ae02687850f6e1e6c2ae855b027200ac10b827b109a04641dd8ae508a109ee3db867106ae09ea10bcc2d179900ae09c87b706c611e41378217005601ea10bc3670f6e085c1b387b708a104e602687850f6e11e41b186710f32195c390849d0a7a196461686fb0f36156c2ae853b0ade0f0409c888d12ca06fc707884d001203e416987bf007a2cc424a83c308b604b440789e50a3a26e209cc04d0f0a1edc33887990cae1e6c2b086590eba071c2538c2d0df60b5c1f08723027229fc03d4217833e116209cc07508821142026c6710f6e04e410b800309021d0c25484e30d9e2334276879f0fa21bec2628495009a223413d87990eaa1d3432c41398f6e04e43a18e75095104e661687b70ce21d343c387830952138c36782d909da1aac3e88481090a124424a8321027216641df421780121edc33887ff090212a427186cf0bb61cac3df87d10e6a1bec38e821712b609ec5988809880a266a10bc755042d0d8e3db8362900f0574582447b8f6e0bb43cd87990ade11ea3f7c1e308b11f463398b228bb716b43cf45d980c206022d9c5bb0b6515ce0c082eb07b10d1e075899484bf2aa4201852880231a8c3c7857f0ae60fc433084070bfe1c5426d85d90bb6097c40688e71bc618ac1cc80110265097e33087170bfe00644f989f7115e375c1a3825f10aa21146c088ba832f1bac49d894313ee252445689db0c6a065c22f4537859606940ae83e082eb05d429b47bd81f234f23dac15902611d8e02080dd028902065ac84dd08560202361c06b05f907d6084843a837703040dd416982d207d22d8c1690b6116d60b485b481e705a407940f782d203da036c16900d905960b4816482fb05f44b64181830225b20c1c18312d916962d2896c8b47168c4b645938b2625b20ebc1d712d90186030896c82f705ec4b6406780ce25b206ec0dd12d903ae075896c83cf079c4b641e383c625b22d5c5ab12d90346068896c81b303644b640d781ae25b2035c06b12d916a62d4896c8b5b)) (q (ReplayFast.packedGroup 6 0x3ee4e9800f136a037c3dc807f0e0e024404a801f050603ec4d3810705b60f2c08c868309021dac09e82530cba14bc3ab8d6d023620942cc413d80fe27141078a49122904663dc81f1062a119a083c07f13f6271207dc3830542046206fc00f136a024403f8095066e27141108283003e1a9c1e980df13560e1407d89a7156e04642168cf281f7024406f89ab13a6271404a822100fe1a9c19b83d31372007c00789b5020e03ec4b241078afa06fc061853f0cce1a9c1f4880f107a014c096832b1816083a07dc76b070a1e1c4888a5d14a63a1c3b0820509fa0f6c1f0843302c9037e4e28095044201fc353833707a6007c048828301f6269c1c180df023103ee3bf89c5012a088403f86a7066e0f4c4dc801f0cce1d9c21180fb005e259207dcc5b0dde15f40df853f149a12342de8106805f024404a89110efe01fc4e286a70ece0cdc333842318b61b8c11084810ed6152432e825301f620ec473891b053618cc144802f027903ee4f989490771025604a803b012102564bf89d3003e003c4da89b901220e5421e80950f7224cc1e389ab07e6007a04ac0c312fe003c4da853f012a1dac07d88f8824712043b38151019503ee53387871ce2294c1c280fb15ee183c054871e819714fc0df857d0186203445e88d9026614746ff858a812b01fc4bf89c50d4e0fcc4d587871ce2294c1098af707a637740bc832d067a239c47784151292231414b8d5c8123202400fc00f136a067c0f580cb00fe1c1c4e282c703560a0c40883f51356007c4d3876f051a24bc217827704f2113c19f836d012202541d384eb030a209410085eb0925007e16380cb00fe27140d583f50cce0cdc4088283001e26d40cf87730d4e1a0c240801f0ed61d9c1d489ab070a2ab4529833f1ada30b410182050eae197409183da83570284163419f8196067c1fa89ab080e12544cd419f80fe1c1c065878d0b9a1dcc4e2800f136a1a9c4dc857b0e9e24ec4a08943128a252447588ad11c2067c11086670c96225467e8c990dca06ac34f84d50e8a1bbc02b8b85082a0b444b2853f0526364430342d183c6114a0cfc2c7138a01fc35380cb0ee626e43a7897f0ad20b44128819e85a31d9c4a188ad128223ac49d894913ee01fc3b989c50d4e1bac2ff86611bc618d44ed87170e2a08c416e42c7866a032e00789b5019607ac4e987b90b4a111c3cd8d4f154e138426782c68587208c2ed884912b50ae65d189d081970ae4065836113a50ae64cd80cb0a0600b44e942a98e022da2114c97f12ca078c2ee40cb938a01fc00789b5019608a435389d3137202841418811066e007c4b282a9134e2cc455b876f104a0cfc3a8827707ca1204497865d082a26ac371877f0356316c2c6891c855301fc4e288110d4e12043b582a91076239c48d86a8855301fc4e2881109021d9c19b86a7021205444d582b5055223c447583e7123e12ea154c07f0212271411086a7187a3264319869f0e7e118422e82a8856b252463a87b309710aa64a489c518da04a412cc0711bc108a633380a081970aa4065807f023a27144cd8229001e26d435389d3137225e429f82b505720cdc629846108ba06dc4d38259073636ec1df83710e8e0ddc217878707ba22dc0a388e711d631d448f8c2b10b9096611486a710c2217c46287d911da22b4617849f193206ac636830b1ccd06de29f8c5308c200641b98b5710822164430885f04b209544f98815118a23b41c381b7186d0ae64dc853f023a266c4bc807f138a08a435385690d862164430885f13e6252440a88c511da22b4617862d07f222bc636873f1bc10ad64e2822900fe1bac40880250ad1032e15489c500fe1984333865f023a266c1148019001e1a9c4dc89790ad21b0c4bf853f10b2218442f87d713e6252440a88c511c223b44568481052e14640a8863108b6118415a82b905861c6426985d701950ad629f8019056a0b4438584db0f521ebc3bd842908563112168c53f185e1c642f186ef0dce07242b642c38dc61e9c263865a857316fc29f832d067a1c3402b86ab1ab60ae434342b5867a1c4c38685e3036e0faa154c96500fe0ad44e282c3055225fc16889d28083010439142d1801e26d40f1807f066e27144cd822909021dac2a484d901c6269c1b983bf0f0e1d8c40b800907220b4424c8047028a02cc5ab884110be094c456865d0dc606aa161c66712fd0ad615482238cea088a154c9c5133608a400c807f0d4e1ca43758ddd05e2136c26a88e7065a27dc4a48b4b046211fc11fc89b113e22ec3e9877b0b7e18d2111c48112ca003c4da8549021e012c25f407f939e01fc16b420b8efe088a0aac48102a325244f984230c222b3c16185b282531f3c42e881d02a2029203fc9cf0252102c094866900fe26e407683f5155901fe03f866902521dcc4e286b10e9e25044758c030ce212040aa89a7090a0cfc55b4155938a01fc09486b10ee61d3c4a088eb1806230415a89651276251447087ff0ce214fc334800f136a05547358947108625244f9822105ce1184141878d0ece085c11f820b193214ac154420b938a1ac43b9874f12760ad44b2853f128a23844a380a30fba0884173846108ba2504031861b041508fe1c28767075212043b5853f0ee61d246848cef0c0e02cc2dd83a506421d543ad846b0e3d082e3b389f30a7e0ec41da89290852) (ReplayFast.packedGroup 6 0x2adc0b68c0c82b71bac47388eb1292247c43f4125824a0022089c01f022505163c481a482870ed41b7837f0e6d04c600f813082532fec2768128826b25fc4ac801f0076266c0898409080607ac05b835901ee041c09441138226274a094c18502fe019c0ac800882471ee42fb41138f72167402c410781b21a2207bc4ed0c861e2c3c4806b095103ce5d380cb82ea14c2022c01f0ef61dfc4ae403f92fe003c4da801f06b2008c3b9878d007e27144dc8569004225942bd87670a7e011438386a301ee17343a7876b12762514240894911c20634065899b105a02cc22c8547052604d43f140cb93722594351874f128a2384523853f0af625044608e6b128622b4475893b13e625e41b98297185e009445786be808b00fc00789b5003e0d644e780450ed619cc065899b105a08e448b8da90b360cfc137801d01e613fc053832f091606840d6844e819700fc4b285691372008c4bc80cb004626e42bd89c5007e259429f856906e6033c1f88773081225e41ca876719d6397c34e86af117a231c43183e70d86086c30f8c7b0251032e2bd89c50a7e0dcc06787670ee6022c10d86290c421d3c6de893b128e2504433880f11b6253417083e711821f941a087c703921f3464d815a811714fc3b3857b0ee6271436584bd0d3a1874433894d011610a40ad4045939e003c4da801f0cfa01144e285ff137200fc4b2853f0ad21d9c0118773003e25e41b980cb0dea1bc40458ceb1cbe1abc45e80d312520b8427886b6811715ec4e2853f06e6033c3b3877308ba034c10d86290e9e24ec49482e10115034e29f857b0ee6358425e880f11b6253435e89e8819727143b98373004a17fc29f8767003e034c6758e5f0d3a1abc45e80cb12920b8411886b681a727143b98373004a15ec29f80cf0bfe1d9c22e80cb043618a43a78dbd1276250440788db129a0b8446087e50f561f1c45c40cb8af614fc06785ff07361b2c62488610d3a22944628c2e804b14fc0128ceb1cbe189437440258c4e188c365402392fe274c011800f136a007c33a8025008b266c4168a670db6166c00e8cbc804b19d400789b50056273c4dc803f12ca14fc2b489c501920dcc24080250afa048c06580cf008a086c0698297020e1b9c2b240d3837e231c46087dd11ba220c09989c101fa034a083c767129208c44e2821b06e614fc2be80cf0192007c5f9829701762d6c65287450aca0d043d5882b108e10a416040458afa06fc064853f117e12f4430880f11b6231444185df049a2fca012c00f136a00ac4e782510cea007c01289ab0f0e011411d800902b20e4c3da888f17da079c2ec40458f0e0d6427282b11c521e94254804314ee057420b40258ad200fc4b289b9138a12043b5837301920e5429f87670efe108c0a8882f101a216445e891b0bfa1b0c14b8c2f1b6a086c01289f5008a184419d85d318462172022c77f0ece25544a6886f10ea0e0421082630f92217415f8cce804b271410d80c90a7e0a5c3bf80cf091a28a428e83410c4e21741fc86e7067628e4414402393a601144e786eb003e003c4da803f12ca15a44dc8359138a041c012899b0046129425387830a7216c43ce40258afa030c0df86610a7e0dcc01280cf0436044a083c6eb12ca14fc00f89d30ad22714050899b01920dcc01282130456086c2728107135605a43d28bed0952057427e89371032172424881e7089a046e03d811985920f62089c57d02262fcc28e8c2f194a09ac47e89f70fba21bc48d81ba822719842ff88bd118e230c46089f70fba22b446e89db0225041e37589c50cc217fc3b3877f095a041c4a689510af220c44548444820f1bac4e286610bfe1d9c3bf84ad129a25444f2883111521952022c00f136a1edc00f81c706ba138c5538798807f25fc01f800f137201144da801f06b219d42b1859e808b15a402280f7938a17fc3b9801f0d4619840cb874e808b007c284899b136a0f544e7403f92fe26e401f811d044500fe2a4800f136a046c2be801f0a12266c0668359020e00fc4e28569008a084c115821b1562094c6ed88f511f623dc4f288e1129e2d6c05d89c10b72117a01fc11d12fe088c00789b50a7a007c08380450df2007c1ac853d0a12266c4e282130d0a2ac412987751bb623f4437803e808b012c00789b50236007c08381190a12266c00c813d0d2a274c1f789ab0f0e03dc1c78045028201ec53b810b05920f643ce856102c903de44483590e5a03dc0bc844d063904f64e285ff0dd637741e988e711d627dc4a4891f169636cc1188ac308fe135426d823e823726d437c801f06b2078c09d86c7009605140a181a913a60374116860509ca10641068aa70a6e110208cc01f020e271432f866112fe0d642b184f2820f273c4bf89d300421c7433e87b70056012c157845081f71ee423c81f10571037e33a86830902094441b849709fe025602180088123312c6a880f080ff398c719840080eb1bf4192402f8f7204641e38466803f007c205800f136a274c04a8283012201d41aa807f005e269c59888250ea20f140fd402f80fe003c4da89d3012201d41aa802f13561e1c0e6402f875201fc00789b513a601d41aa8139005e01fe03f80951022271203ac00f136a274c04880950506007c03f870701be1ee415d80fb13561e1c1c28d4f192a185420d815300ea2c0c0b288250749)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c00c808108aa00743dd89cd0a7a14342828ea30cce36bc47388f111d62524431891f073621fc3a386eb01be1f8400580f4803b00a42b4801f009a013c00789b503d615bc094833915a6266c05285850aee0f2c4d389650ee61e344e281d1139e3a8c3338c5308c2141c06f85ff0039037e4e286670c5a23ac48f88e700322524494837706f22174373887e803b271400f804d009e00c400789b503d615bc0948339133625940148569014a269c0e889cf0cce314c230845b085e02042c285770716336404e80f500ce009c00e8683090206041b585c505920f5c24c40818ae61b02026c029134e15a4052804f1356020426489ab0ee61e3400789b503d6007c4e2839504da273c75182d90cce1e3c2738941123a23ac06f804d0bd61f84092c1f7166102064d58029134e15a4052804f099215bc4d5878d001e26d40f5801f04da273c751808111ce246c02680df938a199c3758de30e2e0c9c142844f082a0e5a040c01f001e26d413689cf0ade26ac026894913ee0e0c4e28b631bb6105412989a2809b0e0c0f581250d062e842f987e88053259405287730f1a013c4e2800f136a007c09387bb139a3a8c09a814913360324014866716ae2164430885f0fae27cc40a88ed115a25041d78daf19321e3c2868080805302943c6801f001e26d40278127026a1eec75189cd0ece0ea43b989c512fe037c3c7893b129200a42ff8661032d00a6341801f0062003c4da835901ee07ac33a8481005204a42f6804c81bf007c027800f136a04d44bf835901ee049c0a4899b06e602943c687bb1d4627343b383a90ee607ac4e2856f0252037c29e850d0a0a054c47389b3003e19d4498875b09fe0b0c396800882a727144a489290bfe00a206fc01f009e00c400789b503d604d42b78129024e05244cd837312ca02943c687bb1d4627343b383a90ee6271406f880d10b222f4473891b0d8627d40a98627165213bc34186611261054e10d8373019236e404085070c42214206fc01f009e003c4da81eb026a15bc09480a50b0a15dc09389cd0ece1dcc4e289f71292037c375866104e20a9206fc949003e013c00789b5026a25fc1ac80f7014a1d9c1d4877300531a0c240876b1ada1d6c27f80df005200220a4c1eb070a0ce409485a30b2612a43da81f7074d04d605289ab099226ac1bd80a50f1a003c4da81270f763a8c4e689650ee627140a98667026a203445e88e7123624ec64c83af0f1e330c2bb816b0a1a14142878cdb0f9e217446980fd159e219c43487f3129e05242e0861082d7003c4da8127139a271405283af0cce1e343dd8ea319320dec3b987df12ca013c0b580b90a2603520b5c767186e330460b81d310d2253c2134153809e0282093c00f136a013c0f5801f0d1e049a094c18502fe01ac033815902ba12a40a28008824f003c4da804f03d6007c4d58153024e232c2748308824f26ac093800f136a007c4e2871d09d204a439a88fd0ce221bc0e04153824e02943b9878d1d4604d40a9893b1411054e05289cf024e2714333878d1d460dec211876712ca003c4da804f03d604d434188e7123617ec32783af09a621a43708cb2824f003c4da804f03d6007c2fb897e81d70a4400440a5803e003c4da804f13a602663dc85a500b1013e027813302ea269c00789b5085e0e2c2c3801f138a224c4e6892f04a63764092404f82660364093813302ea067402782d7070a259406182830ece0ea42c387730f1a003c4da801f138a273c333878f127625044a189f71292230447588ad0e4e107414a8c990d0602940a980990dba10c42658885033d013e0ba8133024e25940ce80c305061d9c1d485870ee6003c4da801f138a05ac3dd89cd0f1e199c49d89471282250c4fb8949104e230447588ad0e4e107414a8c99009e1dac3418481014a02640cf85e70a62112c27f8264814b27144fb87271292199c3b383a9028e28940528857182603ac2dd84ef0ab1067e20a8a77170a13ac181416b82ea04cc0938965033a003c4da801f138a05ac38e84e902521cc439a88f50cbe19c447485ff0c5a084c17b82c9059e1c120b5c0c305061d9c1d485870ee61e34018800f136a007c4e289cf0f1e24ec4a389f71292209c3938683009e05ac46885b7098225dc4c085bb0d822d1c5c2416b8d0617d42fd85c709d61b044d6404f801e26d400f81af03be221436084310592026417c8147009e05aa0cec78d001e26d415b8ea2824f04cc0ba801f12fe1024093899a832314b44cd417593560fdc099413593e61d9c0e081548267007c00789b513a604c63dc875f0b420162040c8af0102368418c813282571e1c30c412989d21cc439a86e3096e19c2092c6d103e60672089c42f089a004a077cc9d021206c452140eb938a21743e3833b18560d0c64d40af803e27142ff86eb13b609a2018c03112b101a62fc80ef00d100c600f80310a9a07c40ba8403155204a405740d98812266a018c1750e12273c0ba8131133607ac00f84030a96044c22183f1135604a405980eb08720364018842f06460f442768106806304d44e286a30cce089400c87730a06007c092837316ae194c3ef886110be1f5c407883d129a23b44a08c611cf222dc64c878f0e8a12d42c485570aaa2e1421584af0fee118c018803303a604aa0bac11305a6007c0ba8409022505d60c8899a82cb) (ReplayFast.packedGroup 6 0x1044308814b12aa040c3c9403192ca078c00f89c510ce23d44a6872709b2005430889ab0f0e13b406e800902520d3c0338bed0a721902012c01f0bd2266c1b989c5019e002c28180010046199c00c8ad3001e00944f288e9097a28a40708bb308ba00c43be80448063000400789c50016007c3ef88310c0633643e585bd10f2200420886110296254c4708956804b007c2f4899b06e62714067800b0a06000401186670032274c0078867107a236c4a68037045e005464185df011201140c487df039d005600f85e9133625942dd85490ed6120442b85311c2a03e43ab84fd159e13743fa89ab082a20641ed82cf17d900064ac801f002a000420483f7133626ac21783c90249005601889650002269c012870700b6013c1fb8014809f2714027800b018602940df853f0af61dcc32f86630902120c34e845680b72714027800b0186029429f857b12aa25344a987dd13ca24f44708c9d185e10fc620858a802b1d9c06180a5001614fc027857b0ee6271400f806313ca24f466880150b1e02ec5f98c2f087e016c66c86290e92217442582550ff60b1418389ca80c72714027800b0ece030c05281bf0a7e003c00f8867101e20f446d8c9d036204b4195858b00e603f460584df053234c445a402580161dcc3c68ea30e9e002c4a3893b0062259429f894511c2013c2bd80a30ece27144a088c11cd6250c45688eb13e61e344e78ea30cce04241d786e51932366c5ac81428003007c012823d004a002c01889650a7e013c2bd89c5134e01d438385f10002018c04c80d501150266005803112ca14fc4d3804f004a01d42f88707000202644e2866300c615ec3b9800f003e022c433886d13ca24f4470809a8117007c38e891502d226aa03ac04f006225943b3800b0a7e15ec3b9878d138a273c751818b0cce163c3a78867101e236c4a6893b128201d40c68a47021223ac06380b90f9a32643e5402580161e342e680250116013c4e28663017e095c4cd40bf938a013c331865f0e0e00c44b28503001625e405f408b8f1a002c2e683a90116266c00f80d3956e05b419f40a580161dcc4e286af08ba33aa045c707001600c44b2853f009e15ec3b98503001e271400c83f1044a25e46298d610d9612f422e84610c3a1a74407883d129a034c35e830d19be22946248671017d00963c6800b0b9a1c1c012899b006225944d3804f0a7e15ec4e2800100c6029404580d590ce27946de86230a39022e00f891501160ce44d540a5801600c44b2853f134e013c3c685cd0e0e0094000809900c6266c059808b1ad6029204cc04f00c6002c2bd8773001e271400f8955129a21bc4f2893d02e2245404c40a581662714027803112ca1e3400585cd0e0e269c01280010cc6018c4cd853f0af61dcc007801f0116219c4f2893d013705c40a780998e9e10fc206862310f603943e7408b922a2ab2000c04f001614fc007801f138a022c04d800111b2239446d89f30fba026204dc04f001614fc007801f138a25544a687dd10de02664f28cd10371000604589c500021abc34e804f00161d9c29f857b0ee6003c00f818d0132279449e8cd11cd633bc617805b0e9222ec452885d10fa226c4e4840d08fe0f3415e84ad04c2228a04cc7670016007c433880f00a627a420f8429081a12e40fc408b8002013c3b3800b0a7e1dcc00789c5003e031c05c808b11b2239446d88e113e625243ee884307ce279400a81210c3a18a428580351cba1d2c1d5829c811702e40638001009e1d9c005853f0af61dcc00789c5003e022c4aa894d129e21bc42180150c3a18a4285852b1066305c18d408b8172031c3b3800b0a7e013c2bd8773001e27140c680990c0608641be808b106223a45d940998172031c4e286af0d3a002c29f857b0ee6364442e85bd0c0d022e41e88670ece002c00f852b00e6170a000c04f0ece002c29f857b0ee6003c4e2801f0b1e1d3c433880f107a236c4a68941031a23047358075018e000409084d70ed901d600587730e9e2504460804f0a7e003c00f89c519d611840dc4001809e271400587730e9e25044758c990a7e15ec4608e6b0b1e25343b388db031a24ec41e880f10ce003c00f80c701aa0484000850b0a5621ec310820b08190096027803112ca269c005853f0ee6140c4e282251d1e25e4012808b18a500c600780311369013e281803f001500c6005878d003e14244cd8409003b0f541f881e30b9a1a3c4d5400b806226e400f800b0a12266c00c800f136a07c44e2804f0d66269c04c8ad3014a037c4e981e502461eec4e68ea30cce066c00e83050166219c41e81290aa2168c2c985ed133a12a41298789059e05141a7812707b2055c0bb80750135049e0f78a768247007c00789b50016222402740df8f72169422384910fe9029600f800b0a12266c20481328133007c00585091336003c4da804f03e225fc347835902461b1c4e98a770812018407b888701ba17b4094404f803e002c28489ab13360d2400f800f136a026400f800b0a120642026c40913a500a61f7899a8017029400789b5009e07ac00f8965005215a44d3804d085e002c0a4899b15a6032400e89cd1162273a00ec773138a1a8c3c789471282218c47583fd0735002e018800f136a00a44d3804d085e0f2c2b480a50ee61e3402781eb003e27142b785770b0a04a405983391336)) (q (ReplayFast.packedGroup 6 0xe640964031803e00dc00b803b133601144e7897f016e1c744278839020e00c4027c129093a09142544045806e005c01d899b12fe02dc00f835900161c1c2e68168802f274c01b801f000e013c4d389c5072a066c1f889ab0506007c00b89cf0b52091438e8044800f00dc00f8007009f266c020c0ed0df5008e0eb81e70d8229dc03d82c902de0be2003c395001600dc00f801707e216a412289ab0952213c2e6813f0d1d000e02089650046007c005823d03c61be432380371552173455b871d089e10d45d0843700c206140be824502ce000c0038522804701044b28023006e007c2f489d3134e08a44cd801f03c62aa424e89c50506066c00b89cf07e2091438e89ab008b12a446582cf028a0bdc3928067049d01064b28bb1006f00044dc403183ae079c03d8a770d7100960308a76804725940f18001001626e45548344802b20d43f68035068607fa009c42f10ed000600089d3001e26d400f8031004a0054005811d003e140c00789b50002274c01182830026266c5988ab703ee08cc05680a716760f2418f827d086e21342e5855b02260162009c00b138a005400985030002008c33381bf018615f4012876f075214fc08e8225097a23d440788db07c6162c2ba85df01f206542dd80e9109a1204277804f17e631b4463880510c636ec08240258002274c00789b5003e0094018c9cf0f6e0bb2012c013002a271400585030002008c4d38767037e030c2be853f004a00dc3bf837b19da1f7c2408151101a00c410c843a806f002c281800100460054009857d037e030c4e2804513361d9c29f89d3135600dc020821900b62d6c029405b917a231c3ee81f480a7271410c82270186002c0df857d0a7e007c05d82970a2e15946528cd90f961d2437388470fbe0b04328843a808b271400588e713ee1c9c3b58481009d0106029804515c60102029c9c50cce3184061800b0afa14fc39f8b5b116e22f446386a50fba03ba027c53f11e223bc3ee88c511c204b428b85df01f20cca022c9c50cce030c005853f18da010445e88c702121f740298de0808327143338c610186002c29f8001001e007c14b87cf10f6103a01bc00b185e0ad445e40138016005429f811d003e140c00789b50002274c01189c5006e034c4cd8ad312f200f44d583750736218442f88c511da004c14b8c2f139e087c0158bed188619fc2504013802a002c28180010046007c00789b513a600dc069853f023a266c4bc89c515a600f44d583750736218440a8053003221644a484270cce314c020845d0a0e15bc2b8801303ae079c03d82ff0d26290a020c00b0a06000401189c50cce00dc00a853f023a274c00789b5003e0064112897918a612f422e880f129a014c01e89ab06ea109c212839b10c2217c46288ed185e3184521403d8f0e04ac2768b05071610bc403815902ae126419180090d8201840f3803d095100de00789b50002274c01b89cf0f6e159a01bc01f004a266c0b6833f07420e9c1c481f680631d9c005853f0efe108c246837b0fbe2714333883b117a2364473852b1cd6216c3f68d9b18da16f43d140258016140c0008023138a199c00a89a70ece14fc08e800f044a25e408f8373036e314c5ab833106861174230885910c2217c24089f3102a23b40a88cb318c2027c6224015803e17a44cd8015000225944e9800f136a009437b852c804b007c2f4899b002a0334005857d0a0600040118ad313a6003c4da89c5134e068c5ab802b10b2218442f89cf02121f6c46288e111da22b4333841d18c20a54012877d11421f9c01880710366063c02e40318efa2714333800b1ab6112461081c30e361e842f040258002274c00f85e91336002c2818023002a271406689a716ae216443088c5001e26d40d1802b139e199c2be885f11da0a545698c6107de26ac3c384810ed625942a488ad11c204244a48019004a31b412c89c50cce0a0c0058c6f0892308403e81c30e3629dc2f086e30b76126a012c9490016154c2de84f10ab212e40658147153500564b28503001e26d40f1800b0002008c00f85e915a6266c4e989c5002a269c37b87391356273c1ba8667004a15c42bc803113c223a44fa839b017a06f2018c019001620f44a6842518e200c42278415174201f454e4031803e271419386c1021a360a012c00b0a06000401189c512ca003c4da89d3002a269c39c89cf0cce007c2f4899b0dee26ac1ba877f00322b4c01289e111d20e6c0598bb3106217fc020829f00ce018427d402592ca003c4da800113a61ce44e781e3138a23d4012853d0ec6038c68586811bb5009600089d312ca007c00789b50dee26ac2f4899b0032002c4a68c710e72273c21288db03c608bc1718549094625ea00ac9650a06003c4da81e3003e17a44cd8019001600040118ad313a627141b98015139e1c7410f802b0f6e2fb42ff866304ba115433f8415062e2ef4433886b11d21f644548c430c5e1bfc6d9845d0106064a00ac01f0bd2266c1b989650a06003c4da81e3001600040118ad313a6271433380250ade00c44d58ced002a27844748b57017a27d40de401590ce253400a861080631e1c27680dd0251009600585030002008c00f85e913362714333837315a6274c00789b5004a00c44f088e913ea2d5c05e8bb30a2236bc31786a50e7e180c66c87cb0f8e16f44008879100a) (ReplayFast.packedGroup 6 0x5861d1800082b70e7c0004101820200020aac5350001054e0ee800082a3184c000414f8b2200020a6cd3b0001052e2ea800082931f0400041478d1a00020a2c3ed000104fe1398000827b092400041399476000209ac8b3000104ce0b0800082570c0400041278e5e0002092c6d70001048e258800082430764000411f83aa000208ec88b0001045e2808000822712ac000410d846a0002081c247000103fe369800081e719bc00040f183320002077cbb50001039e23b800081cb22ac00040e385460002070c9670001037e13f800081ab25a400040d393120002067c6c50001032e3008000818b090c00040c19232000205fc6d5000102f630480008177206c00040b98de60002057c7c3000102b63368000814f1eb400040a590260002051c2f30001027e3e28000813732bc000409987be000204bc1b5000102464e180008117324c000405580aa0002044ca3d000102163998000810711cc000400380060a2a03ecaef000101ee532800080eb0ab4000407384120002038c003197501be61f800080d32fc4000406795160002031c63b00010176125800080b308dc00040578cee0002029c471000101460018464809f147c000404d8c6e0002022c6390001010631e8000807f18fc00040378c1a000201ac60b000100c60b1800080531b24000401f8482000200dc469000100662368000802f19ec0004015981a2ada008c4f9050d0036000899b001a039c4b2400f80022974429400d823a002e2818701000f1c3c00040038c2e000600089b9001a001c4ac801113a60004390800b138a0084331801f02ca266c1128019000604f434a800f0a590046003801f02ca00444cd400d800e1cac003801f02ca266c001811d081200344e9400f803e25641c5842f0f0e2064191834b0a8100363b7801f02ca000c00584f70f0207ec240854301e6045c0484007800226e44d389c5002a001c4cd895900060004007840913a61c8413386eb01820032007c00f12ca005c003899b12fe000c2968007002a1cf400f89590f0e0d2c0f680010e420d64001801b11ce00a451885950f2a0b3c0a283bb00ee1512014c4f7003e2564025800114a20d644e282f51032148455186950ea5006e4e286610dd6002c4ac801f06b227dc4a48b4b1bb608c423f8253113a2ac463382130279003e00a8017000e1cf400d800f1355006e0148002801f002c00181bf138a007c4ac80010e421984375897f06b2003c00d885910be27dc4a488ad169608c423f889d18ce02bc2df842b01fe063c3fc401b8a8613dc3c380031336030408e89c5003e256400087210cc20dcc2ff80c5117e084c3d28a3110322da42908d510d2a03c422d81790c56390c1d94017800e266c0268002802b001c4cd80030a5a00544b2814d00150056003899b00160474008813913a500462048002800f2564000801f0076269c003801113a61c8467680508023000c1698959003e000c0058583138a00ec12e8dd9139e1c740008e2d0ee6198c2ff85430022239c49d878f0d2a0d446068b6d0e761492008c959003e000c0058583138a00ec12e8dd9139e1c742f480011c5a1e34331876713e627dc1de801b08fe226c00881fd06a21f1c34a822713520c1441e401193ee27cc2a18385138a00ec3318003001601a46068525098a16d42ad8bb9082a0da2003c00713a6002c00f85090271001e00182d3001607343c581fa8007256400f800b138a000c0038011006e00c42d58165002e266c1ba80190042199c5698015006a377475488e711e20cc41a189f71292218c0468c71018a36ec4f54035938a17fc333801906ea002c34a879d0eae00fc6388034807f25544a6886311d200fc1cd4035938a1a5c35286eb0cce1dfc00584250c6a08c4734805718421c6c01a8e59124d005600f8007002200dc0b280210062271433385ab00b2266c00c801706ea1dfc001800b0752000402086950fea1e442a984f91132041c57d845b1b5e239c47888eb1292218c421891f18e210940628dbb002a1b943e387cd0c061932020c0110ede007c00380370b561e743aa87570f061e14553806b00de0d34083852109a209dc24784870cb100fe05986568023269c00380310022007c01b80170b5627143b38ced007e266c020869509ea14e40aa866710b2239c5ab8daf0166116c3454041801633b43ce878503f500fe01b801f008100c600087208023269c0018007006e007c00b8011007e00c434a803b133601142118375001627145b1896b12aa136c431886f018a025a022c007006e000c2d5811d00020aa201fc00b138a19841ab897e8063001c01b85ab0f3a2c6455340178b5626ac0428787103213b43fa81070922057422682ef03050046005801f007e273c2d5821e800f274c01b89c5002e001c33187650ee600441d48443003e05944cd80310d462b841f8815a8063007c008816513360fc44d5801f02ca00c44e781e1119500c600f842f0646008c4e7804f0e3a041c16583d902e60be200bc0210023274c4d3801f000600dc00b803b1336110c0188011139e25fc05b871d01ee041c02281d703ce008c03d8a7711960b240ae83d8808b1c74094804f09660b3c17c806102ee1c42008c6eb138a198435185ff00161dcc000801f032e1e3c008891b124e24744fb89490fba23a46ed845f0c6a378c1d685cf0ba6))) (q (q (ReplayFast.packedGroup 6 0x2c0a582d28003000c007800b003213dc04180070a8611d406d8001002a269c4bf8c0d19ea022c060809b139e132c2da84a70ac2157c1ad8ced0b2e26aa00ac01f01a5003e06c800b8016003c00a800b13a6266c20381eb026600dc4bf89cf003a191c05b401d80061dcc0f589a7008e265c4d58415003a168c2c984a9023e1b343c48401059e049406e8164803b03c405a811e8017005400e800b13a6259405089a700a201544e786790005015600a801d00a20adc10b40518142002c4d382b3006e26ac4e7804799da000a00ec01513a6266c203899b003a00dc4bc89cf008e014405b842f00d501464cd89a7000609741b9866503d61dcc4cb8ced082a26ac22783270d8202cc42081570b46164c10983d909520bac067404792fe008404a80b6806f015c03a401d8032152c20181450a520d1c2904015802a003c4e9899b080e0072019c97f0096005c2a4831d01de043a00ec99b13a6007400a402b8ede04443488549008e128c4ba4025802e11f200ac003002a002c4e989650142269c01b80250cf2273a012c02b002a002c4e980a1134e00dc4b2896f0e0e002c4d380a1070a294c02c808b067e0564001809d0ed2097429f84ff016203e401280c7006604bc6a0880f0e9215aa012c0030ee61da412e853f0af601543c78025117a0144463405580061da412e893b128e01464f987dd1cba050a012c0030ee61da412e853f0af61a8435a8025076a21ac4368869102a23844a78e5d031a0b9416f89e90dea10a418740258e920df40128514806f031401b89cf00060acc021cced135500de018805700aa018c0044025912e014200ac38d073a0052011c6df01de000c0ae86df094e005c011807900122e7c02182ab05021b64732402382ba1e2c2538017006e061c1c8849906ca14cc36c83e0802b00ac2818015085e0034191811f0952008c00d805f0eaa01cc0a880a300821734004845502b2029200ac0030056259429f899b0192274c2bd8503134e02544bf8025023e008c00a80cb0b5e0204109810d027a12f4004886702b22ef420a83d905d2113a040c1010b990096001853f0192274c2bd878b02ba13b405380250102084c09e84bd0012219c4c98178810302040ae850302761a3c0bd80990062173204cc78b05fa02e422583dc812b005c1ac8139007a03dc04c84a90f16057404a8431023102560018017050214cc155815f0129020605a8023019500ae01589b880c30e14253878b01e5013e3ba8532807b04e400b804f023500ae01580ed000d00ae4e9899b0056101c01b8019021a028c0208245016a02da015c107000d001601a84a880070014001814713a6000c002838301fe102c005cb31156e035c045400392b2027c0058005077e037c1c580028017027c005813112b1002e4ac809f0016001401580610009002e04f80050056002c4dc89650a7e266c0028979013e040c2b78123007a07a405e80ad015e0134109845b16de0e6a035c1eb001a0c8c08f84a90b4601ac0c08081022e04a202fc42f0716186458283c309320564360805f02c203d204fc9d3133602ec2038757013e0a9a05dc0bb13a5027e002876f017a0a1c0e5811f013e12a205dc005133602ec4ac83f11356000e21780bd0ede1d8405686ed1046000c0e280e681770e2c05b4061815a02f409186f7017602bc0a884fb021a0804030804701a20a7a015c0bf0ede002c05e81230262040c0a8802b1a16038a08bc2fd004e056407a406380a604f401f400d871610bc2e84005801a256400280118f72037c15d806f0f31003e5fb800e800b018c0028707002100164ac8063001a00144e740f382ba1c7c529406380c6052c4d5828301420fdc4e9406380c6274a078c12901660374165810d05ed032e34780b3089e29dc030866b0bb1018e4cd8063080e047c0654063933602dc4cd8959001a1e2c203840900c607ac2c9816302ba05fc03080b9111d03863dc80df0b4a1e6a062c38901ae049a052c31107b1001605680a5000a054a059c35f14ee020203ac7bb09d21c74018873480c7164c05a402b8aba16c2006c959001a018c03a802b0021018e4d3899b017a02b403189ab08461dfc3b58481105d018e00689590056004400680bd018a1dac128815b01c20022006c959022e03cc4e980f119ea00340aa8964801b02b43b9800b137202f4052800d00b2300434a8063016611ba08bc99b13a6101c4e980f3022d04ee0948025023e16bc03582fb05fa05f41eb82cb069d00963c5815d04be00940be411787e226ac20480bd015a02944118003021a13b413a81491d4103ce4e9828301e6052c16980a081e7274c4cd84071336274c3b9800b137210242bd81170d2a00c43c785cd128204ec460896512f214fc72f845b01e5046e00d803e81c30e4c07140118022003203ac67500cf019c533882d071201d400440cb822e003205ac15d0922029e0f381d714ee046a008c0bd015a0b0a006c76b017a02b42408321015d002e0a6800b0032153c05680bf01960124254400b80161dbc053800d13a6101c005800d13a61dbc05e80e1023e004405b40a780320384053806f09f22bec05a80e282cb0d3c17b414d93a60534203800c82c705740c0414d93a600340538409021a04f44ca8107003203842938245023d0056011868e801b00344cd8015015a0532000c9030001) (ReplayFast.packedGroup 5 0xfc0348041091217f43de40098002273c3db802900123254296400b800a000428180190a9e04ac024806f008200b409e810d0015002606f879b0f3214ec0374005800a0044000400786aa0002002c00512ca001c0488b3100f60174045800312461dc2003c003000203544e786eb000e26e429f89a7001206fc2be80c3001a00544bf866500720cdc406883b11b2246c687812d042a15d42c0871701fa1a6c42e400d8006000406a89cf003a044c021897e8013000c06a89cf014233b44d5838505660184037881917da396c381814f05aa0cfc5564007800e269c55b807b1819001e001800101aa273c01d8ced135600040418007146201fc6064005804e000400783a90ede25944cd8021137225e414180050062273c00480030afa06fc29f811509aa203445e88d900e20f8c735889119c2200c082400980060a3c07c80130a590016001853f1336008400080df0062273c3758665000a087419b80090f3a15bc25e88f5107a236c48e808d093e192438d825b022a03a445e8086801301bc00683be800b000c000803101be048c081853b0b5a2fb400281510046342c004813f0599008e3b780df026d003e0018027006e25944cd89a7137225e41b9853f004615f4202800f12fe33b401c880d1042216445e88d9036208445ad87df0fd500e60018665037e27dc08a8109011a17944c6843a801f000c00b8001024600f41ac813900c6003c07240238006266c4d3837312f2008c4bf866519da09744d58035043a130a01ac00101be048c08184ed17da00d40a880ea8047000401c804500de008c1df4045802e0a0c4cd89791372037c3ce856f17da00d403e804508b6084c28e8a130d8500e600b8001010a040c01e853b000900de4e7803181aa0002013c0010062006406f84f70106001c3b785950b4e001425487610112009c6854031800600c401b80190a0600040418007139e28c44cd89a712fe0224676802d13560ffc09240318032000402b8030806f000409a8a31010500c606f87b700521ab402683cf0009000600089d2801f0bdc027806c8017024c3f84001801e002c000840b02422cc44d3801d12fe011c08989aa803f000c12e866513ee0fec3ea8a5f007100760908b31002b005c0334001800209ec4e7400193a6000408e800e8003274c005800f00020e0c20580fe8003003c000801512ca269c4bf89b90016007c4e7840b0242007200fc003018614fc12e8769037e023c33286eb003e0234322805b1a29007e3b980c30a7e160c47e88f511ee1f744f2893d1b7a253c0d88c2f0afe1a6200ec00300ae025c38e81010062018c17e806d00ee1c140324015801e)) (q (ReplayFast.packedGroup 3 0xba001c00500120a84001800100120f044e7800701c204c4006820712fd0026002811d0012266c002802b101614b40f140098006269c4cd80090dd6002c006897f0cca097419b849f107620fc4fb87d5123e03a438d400d9336000c002804b002e0a0c00080df0a92043c01980ef03c6306c0ed810b06a600940a083ef055e1dd405480ab0625002e001899b0012269c00589b906e6001400080df024604cc081897f19da26ac01a80cd0a92007c42c88bd117e084c00785b10036133402080e50eb61d741af86c1001a069c447400f800615bc1b9855d0ac2156c006845b00a6146c54c874107ba10544cb400d8006) (ReplayFast.packedGroup 0 0x12b200040028009078204c400180fb0542))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h92 h94 h100 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3408,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z833,(R u30 Z1515 30),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z339 7),Z3613,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z969 u67 67),(R u107 (R u100 Z1799 100) 107),(R u37 Z2703 37)⟩,⟨⟨Z505,Z3801,Z505,Z505⟩,(R u7 Z1135 7),(R u121 Z2109 121),(R (R Z2856 u103 103) u127 127)⟩,⟨⟨(R Z702 u94 94),Z3997,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u57 Z1254 57),Z2344,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R u65 Z65 65),(R u65 Z65 65)⟩,Z877,Z1565,Z2551⟩,⟨⟨(R u1 Z398 1),Z3661,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z996 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2762⟩,⟨⟨Z548,Z3829,Z548,Z548⟩,(R u71 Z1174 71),(R Z2164 u122 122),Z2888⟩,⟨⟨(R u71 Z740 71),Z4044,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2369,(R u63 Z3225 63)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3512,(R u100 Z182 100),(R u100 Z182 100)⟩,Z905,(R Z1605 u127 127),Z2594⟩,⟨⟨Z452,Z3710,Z452,Z452⟩,(R Z1044 u5 5),(R u101 Z1933 101),Z2783⟩,⟨⟨(R Z596 u92 92),Z3876,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1200,(R u107 Z2250 107),(R u57 Z2924 57)⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,(R Z1389 u92 92),(R (R Z2404 u39 39) u43 43),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨Z287,Z3569,Z287,Z287⟩,Z935,Z1732,Z2648⟩,⟨⟨Z479,Z3762,Z479,Z479⟩,(R u30 Z1087 30),(R u100 Z2048 100),Z2803⟩,⟨⟨Z641,Z3954,Z641,Z641⟩,Z1223,(R u101 Z2311 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z795,(R Z1498 u94 94),(R Z2459 u64 64),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3427,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z847 65),(R u30 Z1519 30),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3617,(R u7 Z343 7),(R u7 Z343 7)⟩,Z974,(R u100 Z1852 100),(R u101 Z2729 101)⟩,⟨⟨Z522,Z3810,Z522,Z522⟩,(R u7 Z1146 7),Z2124,Z2863⟩,⟨⟨(R u7 Z710 7),Z4015,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z1271 121),Z2351,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R u65 Z70 65),(R u65 Z70 65)⟩,Z882,(R u63 Z1571 63),Z2560⟩,⟨⟨(R u65 Z418 65),Z3668,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1018 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2767⟩,⟨⟨Z564,Z3833,Z564,Z564⟩,Z1183,(R Z2169 u122 122),Z2899⟩,⟨⟨(R u71 Z748 71),Z4048,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1341,Z2373,(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3524,(R u100 Z186 100),(R u100 Z186 100)⟩,Z909,(R (R Z1631 u28 28) u64 64),Z2619⟩,⟨⟨Z456,Z3733,Z456,Z456⟩,Z1051,(R u101 Z1938 101),Z2790⟩,⟨⟨Z611,Z3880,Z611,Z611⟩,Z1205,(R u107 (R u100 Z2258 100) 107),(R u57 Z2928 57)⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1393,(R u107 Z2421 107),Z3321⟩⟩,⟨⟨⟨Z291,Z3575,Z291,Z291⟩,Z945,(R u100 Z1750 100),(R (R Z2673 u36 36) u60 60)⟩,⟨⟨Z483,Z3776,Z483,Z483⟩,Z1103,(R u100 Z2054 100),Z2810⟩,⟨⟨Z652,Z3963,Z652,Z652⟩,Z1227,(R u101 Z2320 101),(R u57 Z3014 57)⟩,⟨Z799,(R u30 Z1503 30),Z2471,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,Z859,(R u30 Z1524 30),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z363 71),Z3632,(R u71 Z363 71),(R u71 Z363 71)⟩,Z982,(R u100 Z1865 100),(R u101 Z2745 101)⟩,⟨⟨(R u107 Z529 107),Z3820,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u71 Z1158 71),Z2132,Z2875⟩,⟨⟨(R u7 Z720 7),Z4025,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z1279 121),Z2358,Z3186⟩⟩,⟨⟨⟨Z153,Z3481,Z153,Z153⟩,Z894,Z1581,(R Z2566 u58 58)⟩,⟨⟨Z436,Z3689,Z436,Z436⟩,(R Z1022 u92 92),(R u37 Z1908 37),Z2771⟩,⟨⟨(R Z571 u28 28),Z3841,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1189,(R u107 Z2217 107),Z2909⟩,⟨⟨Z759,Z4074,Z759,Z759⟩,(R Z1363 u28 28),Z2377,(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨Z258,Z3540,Z258,Z258⟩,Z915,(R (R Z1654 u92 92) u94 94),Z2639⟩,⟨⟨Z467,Z3753,Z467,Z467⟩,Z1060,Z1957,Z2794⟩,⟨⟨(R Z623 u5 5),Z3884,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1212,(R u100 Z2267 100),(R u121 Z2937 121)⟩,⟨⟨Z780,Z4163,Z780,Z780⟩,Z1487,Z2437,Z3327⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3589,(R u7 Z304 7),(R u7 Z304 7)⟩,Z952,(R u100 Z1754 100),(R u100 Z2679 100)⟩,⟨⟨Z487,Z3783,Z487,Z487⟩,Z1115,(R u57 Z2070 57),(R u63 Z2817 63)⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,Z1235,Z2330,Z3105⟩,⟨Z803,(R u30 Z1507 30),Z2482,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3443,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,(R u63 Z1560 63),Z2542⟩,⟨⟨(R u71 Z369 71),Z3642,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z992 u28 28),(R u100 Z1869 100),Z2755⟩,⟨⟨(R u107 Z538 107),Z3825,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u71 Z1167 71),(R Z2141 u58 58),(R Z2883 u64 64)⟩,⟨⟨Z728,Z4030,Z728,Z728⟩,(R u30 Z1305 30),Z2365,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3506,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z901,Z1590,(R Z2589 u122 122)⟩,⟨⟨Z444,Z3696,Z444,Z444⟩,Z1030,(R u37 Z1913 37),Z2777⟩,⟨⟨Z587,Z3868,Z587,Z587⟩,Z1196,(R u107 Z2221 107),(R u57 Z2920 57)⟩,⟨⟨Z768,(R (R Z4137 u60 60) u124 124),Z768,Z768⟩,Z1367,Z2381,Z3306⟩⟩,⟨⟨⟨Z266,Z3563,Z266,Z266⟩,Z922,(R (R Z1658 u92 92) u94 94),Z2644⟩,⟨⟨Z473,Z3758,Z473,Z473⟩,(R Z1075 u69 69),Z2027,Z2798⟩,⟨⟨Z631,Z3940,Z631,Z631⟩,Z1219,Z2299,(R u121 Z2941 121)⟩,⟨Z788,(R Z1494 u94 94),Z2446,Z3335⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3601,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,Z1758,Z2686⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,(R Z1126 u94 94),(R u121 Z2096 121),Z2833⟩,⟨⟨Z689,Z3993,Z689,Z689⟩,(R u57 Z1245 57),Z2340,(R u57 Z3112 57)⟩,⟨Z809,(R u30 Z1511 30),Z2486,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R u30 Z1516 30),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z340 7),Z3614,(R u7 Z340 7),(R u7 Z340 7)⟩,Z970,(R u100 Z1847 100),(R u37 Z2710 37)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z3805,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u7 Z1137 7),Z2117,(R (R Z2857 u103 103) u127 127)⟩,⟨⟨(R Z703 u94 94),Z4000,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u121 Z1265 121),Z2345,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R u65 Z66 65),(R u65 Z66 65)⟩,Z878,(R u63 Z1566 63),Z2553⟩,⟨⟨(R u1 Z402 1),Z3663,(R u1 Z402 1),(R u1 Z402 1)⟩,Z997,(R u101 Z1891 101),Z2764⟩,⟨⟨Z551,Z3830,Z551,Z551⟩,(R u71 Z1175 71),(R Z2166 u122 122),Z2889⟩,⟨⟨(R u71 Z742 71),Z4045,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1338 u92 92) u122 122),Z2370,(R u63 Z3229 63)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3515,(R u100 Z183 100),(R u100 Z183 100)⟩,Z906,Z1606,Z2615⟩,⟨⟨Z453,Z3712,Z453,Z453⟩,(R Z1046 u5 5),(R u101 Z1934 101),Z2784⟩,⟨⟨(R Z597 u92 92),Z3877,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1201,(R u107 (R u100 Z2251 100) 107),(R u57 Z2925 57)⟩,⟨⟨Z773,Z4154,Z773,Z773⟩,(R Z1390 u92 92),(R u107 Z2409 107),Z3317⟩⟩,⟨⟨⟨Z288,Z3570,Z288,Z288⟩,(R Z940 u3 3),(R (R Z1734 u33 33) u36 36),Z2651⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,(R u30 Z1090 30),(R u100 Z2049 100),Z2806⟩,⟨⟨Z644,Z3955,Z644,Z644⟩,Z1224,(R u101 Z2313 101),Z2999⟩,⟨Z796,Z1499,(R Z2460 u64 64),Z3353⟩⟩⟩,⟨⟨⟨⟨Z35,Z3430,Z35,Z35⟩,(R u65 Z849 65),(R u30 Z1520 30),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3618,(R u7 Z344 7),(R u7 Z344 7)⟩,Z976,(R u100 Z1853 100),(R u101 Z2732 101)⟩,⟨⟨(R u107 Z523 107),Z3811,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u7 Z1148 7),Z2126,Z2865⟩,⟨⟨(R u7 Z713 7),Z4017,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z1274 121),Z2353,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,(R u63 Z1572 63),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z421 65),Z3670,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1019,Z1905,Z2768⟩,⟨⟨(R Z567 u28 28),Z3835,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1184,(R u107 Z2203 107),Z2906⟩,⟨⟨(R u71 Z749 71),(R (R Z4062 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1355,Z2374,(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3525,(R u100 Z187 100),(R u100 Z187 100)⟩,Z910,Z1641,Z2620⟩,⟨⟨Z458,Z3735,Z458,Z458⟩,Z1054,(R u101 Z1939 101),Z2791⟩,⟨⟨Z615,Z3881,Z615,Z615⟩,Z1206,(R u100 Z2260 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z777,(R (R Z4159 u60 60) u124 124),Z777,Z777⟩,Z1447,(R (R Z2432 u103 103) u127 127),Z3322⟩⟩,⟨⟨⟨Z293,Z3577,Z293,Z293⟩,Z947,(R u100 Z1751 100),Z2674⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,Z1105,(R u100 Z2055 100),(R u63 Z2811 63)⟩,⟨⟨Z674,Z3964,Z674,Z674⟩,Z1228,(R u101 Z2322 101),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z800,(R u30 Z1504 30),Z2473,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3436,(R u1 Z41 1),(R u1 Z41 1)⟩,Z864,(R u30 Z1525 30),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z365 71),Z3633,(R u71 Z365 71),(R u71 Z365 71)⟩,Z986,(R u100 Z1866 100),Z2748⟩,⟨⟨Z531,Z3821,Z531,Z531⟩,(R u71 Z1161 71),Z2135,Z2878⟩,⟨⟨(R u7 Z722 7),Z4027,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z1280 121),Z2359,Z3187⟩⟩,⟨⟨⟨Z155,Z3486,Z155,Z155⟩,Z895,Z1582,(R Z2567 u58 58)⟩,⟨⟨Z440,Z3690,Z440,Z440⟩,Z1023,(R u37 Z1909 37),Z2772⟩,⟨⟨(R Z572 u28 28),Z3854,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1191,(R u107 Z2218 107),Z2910⟩,⟨⟨Z762,Z4075,Z762,Z762⟩,(R Z1364 u28 28),Z2378,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z259,Z3545,Z259,Z259⟩,Z917,(R (R Z1655 u92 92) u94 94),Z2641⟩,⟨⟨Z469,Z3754,Z469,Z469⟩,Z1064,Z2011,Z2795⟩,⟨⟨(R Z625 u5 5),Z3885,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1213,Z2276,(R u121 Z2938 121)⟩,⟨⟨Z782,(R (R Z4165 u60 60) u124 124),Z782,Z782⟩,Z1489,Z2439,Z3328⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3591,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z954,Z1755,Z2680⟩,⟨⟨Z488,Z3784,Z488,Z488⟩,Z1121,(R u57 Z2074 57),(R u63 Z2821 63)⟩,⟨⟨Z683,Z3982,Z683,Z683⟩,(R u57 Z1239 57),Z2332,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z804,(R u30 Z1508 30),Z2483,Z3388⟩⟩⟩,⟨⟨⟨⟨Z61,Z3445,Z61,Z61⟩,Z873,(R u63 Z1562 63),Z2544⟩,⟨⟨Z386,Z3644,Z386,Z386⟩,Z993,(R u100 Z1870 100),Z2757⟩,⟨⟨(R Z540 u67 67),Z3826,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1169 71),(R Z2142 u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z733 71),(R (R Z4031 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1312 u28 28) u58 58),Z2366,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z179,Z3508,Z179,Z179⟩,Z902,Z1591,(R Z2591 u122 122)⟩,⟨⟨Z447,Z3701,Z447,Z447⟩,Z1032,(R u37 Z1915 37),Z2778⟩,⟨⟨(R Z593 u92 92),Z3873,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1197,(R u107 Z2222 107),(R u57 Z2921 57)⟩,⟨⟨Z769,Z4138,Z769,Z769⟩,Z1384,Z2382,Z3310⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3564,(R Z269 u5 5),(R Z269 u5 5)⟩,Z924,Z1712,Z2645⟩,⟨⟨Z476,Z3759,Z476,Z476⟩,Z1076,Z2031,Z2799⟩,⟨⟨Z632,Z3941,Z632,Z632⟩,Z1220,(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨Z790,(R Z1495 u94 94),Z2450,Z3337⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3602,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z964 u67 67),(R Z1763 u97 97),(R u100 Z2689 100)⟩,⟨⟨Z494,Z3791,Z494,Z494⟩,(R Z1127 u94 94),(R u121 Z2100 121),Z2839⟩,⟨⟨Z696,Z3994,Z696,Z696⟩,(R u57 Z1248 57),Z2341,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z810,(R u30 Z1512 30),Z2487,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),(R u30 Z1517 30),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z341 7),Z3615,(R u7 Z341 7),(R u7 Z341 7)⟩,Z971,(R u100 Z1848 100),(R u37 Z2712 37)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z3806,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u7 Z1139 7),Z2118,(R (R Z2858 u103 103) u127 127)⟩,⟨⟨(R Z704 u94 94),Z4001,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u121 Z1268 121),Z2346,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,Z879,(R u63 Z1568 63),Z2554⟩,⟨⟨Z410,Z3665,Z410,Z410⟩,Z1000,(R u101 Z1892 101),Z2765⟩,⟨⟨Z555,Z3831,Z555,Z555⟩,Z1177,(R Z2167 u122 122),Z2893⟩,⟨⟨(R u71 Z745 71),Z4046,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1339 u94 94) u122 122),Z2371,(R u63 Z3230 63)⟩⟩,⟨⟨⟨Z184,Z3519,Z184,Z184⟩,Z907,(R u30 Z1608 30),Z2616⟩,⟨⟨Z454,Z3713,Z454,Z454⟩,(R Z1047 u5 5),(R u101 Z1936 101),Z2786⟩,⟨⟨(R Z598 u92 92),Z3878,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1202,(R u107 Z2253 107),(R u57 Z2926 57)⟩,⟨⟨Z774,(R (R Z4155 u60 60) u124 124),Z774,Z774⟩,(R Z1391 u92 92),Z2412,Z3318⟩⟩,⟨⟨⟨Z289,Z3572,Z289,Z289⟩,(R Z943 u3 3),(R (R Z1735 u33 33) u36 36),Z2654⟩,⟨⟨Z481,Z3764,Z481,Z481⟩,(R u30 Z1091 30),(R u100 Z2050 100),Z2807⟩,⟨⟨(R Z647 u69 69),(R (R Z3957 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1225,(R u101 Z2316 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨Z797,(R u30 Z1501 30),(R Z2461 u64 64),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z851 65),(R u30 Z1521 30),(R u121 Z2523 121)⟩,⟨⟨Z360,Z3619,Z360,Z360⟩,Z977,(R u100 Z1857 100),(R u101 Z2736 101)⟩,⟨⟨Z525,Z3816,Z525,Z525⟩,(R u7 Z1149 7),Z2128,Z2866⟩,⟨⟨(R u7 Z714 7),Z4018,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z1276 121),Z2354,Z3158⟩⟩,⟨⟨⟨Z87,Z3469,Z87,Z87⟩,Z891,Z1574,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z422 65),Z3672,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1020 u92 92),(R u37 Z1906 37),Z2769⟩,⟨⟨(R Z569 u28 28),Z3837,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1186,(R u107 Z2211 107),Z2907⟩,⟨⟨(R u71 Z751 71),Z4072,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1358,Z2375,(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3528,(R Z188 u67 67),(R Z188 u67 67)⟩,Z913,Z1642,Z2623⟩,⟨⟨Z459,Z3746,Z459,Z459⟩,Z1056,(R u101 Z1940 101),Z2792⟩,⟨⟨(R Z620 u5 5),Z3882,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1209,Z2262,(R u121 Z2935 121)⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,(R u30 Z1449 30),Z2435,Z3323⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3578,(R Z295 u69 69),(R Z295 u69 69)⟩,Z948,(R u100 Z1752 100),(R u100 Z2676 100)⟩,⟨⟨Z485,Z3780,Z485,Z485⟩,Z1109,(R u100 Z2056 100),Z2813⟩,⟨⟨Z679,(R (R Z3977 u60 60) u124 124),Z679,Z679⟩,Z1231,Z2325,(R u121 Z3040 121)⟩,⟨Z801,(R u30 Z1505 30),Z2475,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3437,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,Z1553,(R Z2537 u97 97)⟩,⟨⟨(R u71 Z366 71),Z3635,(R u71 Z366 71),(R u71 Z366 71)⟩,Z989,(R u100 Z1867 100),Z2753⟩,⟨⟨(R u107 Z532 107),Z3823,(R u107 Z532 107),(R u107 Z532 107)⟩,(R u71 Z1163 71),(R Z2138 u58 58),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4028,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1288,Z2361,Z3198⟩⟩,⟨⟨⟨Z158,Z3500,Z158,Z158⟩,Z897,Z1584,Z2574⟩,⟨⟨Z441,Z3691,Z441,Z441⟩,Z1024,(R u37 Z1910 37),Z2773⟩,⟨⟨Z573,Z3861,Z573,Z573⟩,Z1193,(R u107 Z2219 107),Z2911⟩,⟨⟨Z764,(R (R Z4076 u60 60) u124 124),Z764,Z764⟩,(R Z1365 u28 28),Z2379,Z3304⟩⟩,⟨⟨⟨Z262,Z3546,Z262,Z262⟩,Z919,(R Z1656 u94 94),Z2642⟩,⟨⟨Z470,Z3756,Z470,Z470⟩,Z1067,Z2025,Z2796⟩,⟨⟨Z626,Z3886,Z626,Z626⟩,Z1215,(R u37 Z2278 37),(R u121 Z2939 121)⟩,⟨Z785,Z1490,Z2440,Z3332⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3596,(R u71 Z320 71),(R u71 Z320 71)⟩,Z956,Z1756,(R u100 Z2683 100)⟩,⟨⟨Z490,Z3786,Z490,Z490⟩,(R Z1123 u94 94),(R (R Z2086 u33 33) u43 43),(R u63 Z2824 63)⟩,⟨⟨Z685,Z3984,Z685,Z685⟩,(R u57 Z1242 57),Z2333,(R u57 Z3110 57)⟩,⟨Z806,(R u30 Z1509 30),Z2484,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3446,(R u65 Z63 65),(R u65 Z63 65)⟩,Z875,(R u63 Z1563 63),Z2547⟩,⟨⟨Z387,Z3645,Z387,Z387⟩,(R Z994 u28 28),(R u37 Z1876 37),Z2758⟩,⟨⟨Z546,Z3827,Z546,Z546⟩,(R u71 Z1171 71),(R Z2143 u58 58),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4034,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1322,Z2367,(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3509,(R u100 Z180 100),(R u100 Z180 100)⟩,Z903,(R Z1603 u127 127),(R Z2592 u122 122)⟩,⟨⟨Z450,Z3707,Z450,Z450⟩,Z1034,Z1931,Z2780⟩,⟨⟨Z594,Z3874,Z594,Z594⟩,Z1198,Z2223,(R u57 Z2922 57)⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,Z1385,(R u63 Z2385 63),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3566,(R Z270 u5 5),(R Z270 u5 5)⟩,Z926,Z1729,Z2646⟩,⟨⟨Z477,Z3760,Z477,Z477⟩,Z1077,(R (R Z2033 u36 36) u39 39),Z2800⟩,⟨⟨Z635,Z3944,Z635,Z635⟩,Z1221,(R u101 Z2307 101),(R u121 Z2943 121)⟩,⟨Z791,(R Z1496 u94 94),(R Z2456 u64 64),Z3339⟩⟩,⟨⟨⟨Z334,Z3604,Z334,Z334⟩,(R Z966 u67 67),Z1765,(R u100 Z2692 100)⟩,⟨⟨Z496,Z3792,Z496,Z496⟩,(R Z1128 u94 94),(R u121 (R u107 Z2102 107) 121),Z2845⟩,⟨⟨(R Z699 u94 94),Z3995,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u57 Z1250 57),Z2342,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z811,(R u30 Z1513 30),Z2488,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),(R u30 Z1518 30),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z342 7),Z3616,(R u7 Z342 7),(R u7 Z342 7)⟩,Z973,(R u100 Z1849 100),Z2722⟩,⟨⟨Z520,Z3808,Z520,Z520⟩,(R u7 Z1145 7),Z2122,Z2859⟩,⟨⟨Z705,(R (R Z4014 u60 60) u124 124),Z705,Z705⟩,(R u121 Z1270 121),Z2348,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R u65 Z69 65),(R u65 Z69 65)⟩,Z880,(R u63 Z1569 63),Z2557⟩,⟨⟨(R u65 Z415 65),Z3666,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1017 u92 92),(R u101 Z1901 101),Z2766⟩,⟨⟨Z557,Z3832,Z557,Z557⟩,Z1182,(R Z2168 u122 122),Z2896⟩,⟨⟨(R u71 Z746 71),(R (R Z4047 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2372,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3521,(R u100 Z185 100),(R u100 Z185 100)⟩,Z908,(R u30 Z1609 30),Z2618⟩,⟨⟨Z455,Z3715,Z455,Z455⟩,Z1050,(R u101 Z1937 101),Z2788⟩,⟨⟨Z599,Z3879,Z599,Z599⟩,Z1203,(R u107 (R u100 Z2254 100) 107),(R u57 Z2927 57)⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,(R Z1392 u92 92),(R u107 Z2415 107),Z3319⟩⟩,⟨⟨⟨Z290,Z3574,Z290,Z290⟩,Z944,(R u100 Z1749 100),Z2660⟩,⟨⟨Z482,Z3775,Z482,Z482⟩,Z1099,Z2053,(R u63 Z2808 63)⟩,⟨⟨(R Z651 u69 69),Z3961,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1226,(R u101 Z2317 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z798,(R u30 Z1502 30),Z2464,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z856 65),(R u30 Z1522 30),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z362 71),Z3620,(R u71 Z362 71),(R u71 Z362 71)⟩,Z980,(R u100 Z1861 100),(R u101 Z2742 101)⟩,⟨⟨(R u107 Z526 107),Z3818,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1151,Z2130,Z2869⟩,⟨⟨(R u7 Z716 7),Z4019,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z1277 121),Z2356,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3479,Z141,Z141⟩,Z892,Z1580,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3674,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1021 u92 92),(R u37 Z1907 37),Z2770⟩,⟨⟨(R Z570 u28 28),Z3840,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1187,(R u107 Z2214 107),Z2908⟩,⟨⟨Z758,Z4073,Z758,Z758⟩,(R Z1362 u28 28),Z2376,(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨Z247,Z3530,Z247,Z247⟩,Z914,(R (R Z1653 u92 92) u94 94),Z2636⟩,⟨⟨Z460,Z3752,Z460,Z460⟩,Z1058,(R u101 Z1941 101),Z2793⟩,⟨⟨(R Z621 u5 5),Z3883,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1210,(R u100 Z2264 100),(R u121 Z2936 121)⟩,⟨⟨Z779,(R (R Z4162 u60 60) u124 124),Z779,Z779⟩,Z1473,Z2436,Z3324⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3579,(R Z296 u69 69),(R Z296 u69 69)⟩,Z950,(R u100 Z1753 100),Z2677⟩,⟨⟨Z486,Z3782,Z486,Z486⟩,Z1112,Z2064,(R u63 Z2815 63)⟩,⟨⟨Z680,Z3978,Z680,Z680⟩,Z1233,Z2329,(R u121 (R u107 Z3041 107) 121)⟩,⟨Z802,(R u30 Z1506 30),Z2480,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,(R u63 Z1557 63),Z2541⟩,⟨⟨(R u71 Z368 71),Z3641,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z991 u28 28),(R u100 Z1868 100),Z2754⟩,⟨⟨(R u107 Z535 107),Z3824,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u71 Z1165 71),(R Z2140 u58 58),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4029,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1293 30),Z2362,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3505,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z899,Z1585,(R Z2588 u122 122)⟩,⟨⟨Z443,Z3692,Z443,Z443⟩,Z1028,(R u37 Z1911 37),Z2776⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,Z1195,(R u107 Z2220 107),(R u57 Z2919 57)⟩,⟨⟨Z765,Z4135,Z765,Z765⟩,(R Z1366 u28 28),Z2380,Z3305⟩⟩,⟨⟨⟨Z263,Z3550,Z263,Z263⟩,Z921,(R Z1657 u92 92),Z2643⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,(R Z1072 u69 69),Z2026,Z2797⟩,⟨⟨Z628,Z3939,Z628,Z628⟩,Z1217,(R u37 Z2285 37),(R u121 Z2940 121)⟩,⟨Z787,Z1493,Z2444,Z3333⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3599,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,Z1757,(R u100 Z2685 100)⟩,⟨⟨Z491,Z3787,Z491,Z491⟩,(R Z1124 u94 94),(R u121 (R u107 Z2093 107) 121),(R Z2829 u39 39)⟩,⟨⟨Z687,Z3990,Z687,Z687⟩,(R u57 Z1244 57),Z2335,(R u57 Z3111 57)⟩,⟨Z807,(R u30 Z1510 30),Z2485,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3449,(R u65 Z64 65),(R u65 Z64 65)⟩,Z876,Z1564,Z2548⟩,⟨⟨(R u1 Z389 1),Z3651,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z995 u28 28),(R u37 Z1885 37),Z2760⟩,⟨⟨Z547,Z3828,Z547,Z547⟩,(R u71 Z1172 71),Z2145,Z2887⟩,⟨⟨(R u71 Z739 71),Z4035,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2368,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z181,Z3510,Z181,Z181⟩,Z904,(R Z1604 u127 127),(R Z2593 u122 122)⟩,⟨⟨Z451,Z3708,Z451,Z451⟩,Z1038,(R u101 Z1932 101),Z2781⟩,⟨⟨(R Z595 u92 92),Z3875,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1199,Z2236,(R u57 Z2923 57)⟩,⟨⟨Z771,(R (R Z4150 u60 60) u124 124),Z771,Z771⟩,(R Z1388 u92 92),(R u63 Z2392 63),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨Z285,Z3568,Z285,Z285⟩,Z932,Z1730,Z2647⟩,⟨⟨Z478,Z3761,Z478,Z478⟩,(R u30 Z1085 30),(R (R Z2034 u36 36) u39 39),Z2802⟩,⟨⟨Z637,Z3951,Z637,Z637⟩,Z1222,(R u101 Z2310 101),(R u121 Z2944 121)⟩,⟨Z794,(R Z1497 u94 94),(R Z2458 u64 64),Z3351⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3610,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z968 u67 67),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z2700⟩,⟨⟨Z499,Z3795,Z499,Z499⟩,Z1129,(R u121 (R u107 Z2106 107) 121),(R (R Z2853 u103 103) u127 127)⟩,⟨⟨(R Z701 u94 94),(R (R Z3996 u60 60) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u57 Z1251 57),Z2343,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z814 1),(R u30 Z1514 30),(R u57 Z2490 57),Z3403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
