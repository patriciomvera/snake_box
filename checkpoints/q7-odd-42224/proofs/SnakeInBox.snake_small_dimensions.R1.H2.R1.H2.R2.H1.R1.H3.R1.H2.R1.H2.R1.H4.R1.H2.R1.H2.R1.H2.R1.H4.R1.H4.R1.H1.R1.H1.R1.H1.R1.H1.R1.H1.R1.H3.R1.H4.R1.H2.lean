import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2292739 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1499191) (lf 3211543) (lf 9518817198302440767492)) (node (lf 46732801122323) (lf 35738289143856) (lf 1884167) (lf 46732801122323)) (node (lf 4228128799) (lf 6107603027) (lf 13892943916) (lf 4228128799)) (node (lf 6715398561535624495238) (lf 9445746397716005191888) (lf 1884355) (lf 6715398561535624495238))) (node (node (lf 13221601413) (lf 12953395353) (lf 3277119) (lf 13221601413)) (node (lf 117108525703317) (lf 112713432342661) (lf 10201194520) (lf 117108525703317)) (node (lf 53330676293663) (lf 51682885648406) (lf 117659824472116) (lf 53330676293663)) (node (lf 3984766962290204688420) (lf 16175177901) (lf 1884239) (lf 3984766962290204688420))) (node (node (lf 6198790635083801870468) (lf 35738221912093) (lf 3252619) (lf 6198790635083801870468)) (node (lf 84023517438318590189256710) (lf 1679437) (lf 13423050780) (lf 84023517438318590189256710)) (node (lf 106113677893777) (lf 119311307448473) (lf 12214845494) (lf 106113677893777)) (node (lf 35737416605713) (lf 2105565) (lf 1966310) (lf 35737416605713))) (node (node (lf 927837191354318982) (lf 69823350956091) (lf 1105978) (lf 927837191354318982)) (node (lf 10404368998033204142098) (lf 778319) (lf 1376335) (lf 10404368998033204142098)) (node (lf 3557138469) (lf 14832803997) (lf 13893107776) (lf 3557138469)) (node (lf 3557187603) (lf 3252619) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1597573) (lf 30239925518358) (lf 3178785) (lf 1597573)) (node (lf 46730922074117) (lf 12953559217) (lf 1032199) (lf 46730922074117)) (node (lf 10805829787) (lf 51132995510293) (lf 15436447788) (lf 10805829787)) (node (lf 1400875) (lf 6644342821) (lf 1597566) (lf 1400875))) (node (node (lf 73735) (lf 279256166205636650) (lf 3260747) (lf 73735)) (node (lf 117108525670533) (lf 127008023060679) (lf 123155503644696) (lf 117108525670533)) (node (lf 53328528777233) (lf 122060287959190) (lf 12080627764) (lf 53328528777233)) (node (lf 3288719403) (lf 1957999) (lf 1695870) (lf 3288719403))) (node (node (lf 95118293082253) (lf 12953559221) (lf 10201653272) (lf 95118293082253)) (node (lf 6715326495144419672198) (lf 7315496973) (lf 123155772080156) (lf 6715326495144419672198)) (node (lf 123708011454609) (lf 6376104027) (lf 1638458) (lf 123708011454609)) (node (lf 132504104607919) (lf 8523726942) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3288604689) (lf 69823350956063) (lf 1105987) (lf 3288604689)) (node (lf 1286173) (lf 1827023) (lf 15033761888) (lf 1286173)) (node (lf 99517145063587) (lf 69825498701911) (lf 15436611648) (lf 99517145063587)) (node (lf 3959840803) (lf 3350935) (lf 3959840803) (lf 3959840803)))) (node (node (node (lf 1597587) (lf 12282405033) (lf 3326247) (lf 1597587)) (node (lf 46732801187861) (lf 565315) (lf 94568200896536) (lf 46732801187861)) (node (lf 14966579355) (lf 50583239688212) (lf 12080070708) (lf 14966579355)) (node (lf 10994736874783114616866) (lf 15973802150) (lf 15034024032) (lf 10994736874783114616866))) (node (node (lf 1237127) (lf 35738222026805) (lf 3178845) (lf 1237127)) (node (lf 7822122132367603810436) (lf 972888033719779464) (lf 11275567132) (lf 7822122132367603810436)) (node (lf 53330676293657) (lf 123709622509781) (lf 13087719478) (lf 53330676293657)) (node (lf 4228243499) (lf 1153054011731837136) (lf 14228111444) (lf 4228243499))) (node (node (lf 253969) (lf 12685058221) (lf 1376391) (lf 253969)) (node (lf 17593863946260) (lf 14832738501) (lf 11544100908) (lf 17593863946260)) (node (lf 3422855203) (lf 53332555767885) (lf 15033172026) (lf 3422855203)) (node (lf 132503030833297) (lf 17248952545) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1204243) (lf 69823216705567) (lf 1105999) (lf 1204243)) (node (lf 86322065875085) (lf 1513254010252525584) (lf 98967589650476) (lf 86322065875085)) (node (lf 99517145063557) (lf 123160269275294) (lf 1638595) (lf 99517145063557)) (node (lf 33538661720085) (lf 3244301) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 12282306713) (lf 3309873) (lf 4630585349)) (node (lf 99516339626131) (lf 1614019) (lf 105563317338136) (lf 99516339626131)) (node (lf 8191210140627843104918) (lf 120960574849172) (lf 13423247412) (lf 8191210140627843104918)) (node (lf 26941055131685) (lf 130857387475110) (lf 14227767375) (lf 26941055131685))) (node (node (lf 1188959098322862084) (lf 33539064504349) (lf 3318163) (lf 1188959098322862084)) (node (lf 30238650343447) (lf 745539) (lf 10469457948) (lf 30238650343447)) (node (lf 123705863954585) (lf 123709622509721) (lf 116560447045686) (lf 123705863954585)) (node (lf 16040452267) (lf 1153054011597390000) (lf 14362329174) (lf 16040452267))) (node (node (lf 1433745) (lf 1564735) (lf 12080701492) (lf 1433745)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 12886278208) (lf 7969714099905612644488)) (node (lf 1351717) (lf 15101305037) (lf 12885450816) (lf 1351717)) (node (lf 7084346957107568115856) (lf 141303352131776) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 84672462880915) (lf 105565935485086) (lf 14362001415) (lf 84672462880915)) (node (lf 8117414157133615939732) (lf 123709085556881) (lf 11543273516) (lf 8117414157133615939732)) (node (lf 127004935774371) (lf 53332622934048) (lf 14362894422) (lf 127004935774371)) (node (lf 32988905898004) (lf 3260687) (lf 32988905898004) (lf 32988905898004))))) (node (node (node (node (lf 1106053) (lf 34638307680279) (lf 3227927) (lf 1106053)) (node (lf 29139004497941) (lf 35738289143840) (lf 1884295) (lf 29139004497941)) (node (lf 6375612447) (lf 5704933395) (lf 116559775957036) (lf 6375612447)) (node (lf 11342766245) (lf 9445746397716005126304) (lf 1966147) (lf 11342766245))) (node (node (lf 13221666949) (lf 105565331554456) (lf 3350935) (lf 13221666949)) (node (lf 117108257235077) (lf 117111478853765) (lf 13892780056) (lf 117108257235077)) (node (lf 35736342732825) (lf 47834259308566) (lf 123157382692916) (lf 35736342732825)) (node (lf 8707709976289488486564) (lf 132507057627309) (lf 1884367) (lf 8707709976289488486564))) (node (node (lf 24740957921293) (lf 33538661785629) (lf 3187075) (lf 24740957921293)) (node (lf 84023517546408279781031942) (lf 5436448837) (lf 13892812828) (lf 84023517546408279781031942)) (node (lf 123708011454621) (lf 123709622395033) (lf 12885426234) (lf 123708011454621)) (node (lf 1369121227842879504) (lf 1941693) (lf 1884286) (lf 1369121227842879504))) (node (node (lf 2214731785) (lf 35738356211743) (lf 12885426183) (lf 2214731785)) (node (lf 10404369013426501148690) (lf 909391) (lf 1695912) (lf 10404369013426501148690)) (node (lf 3557072901) (lf 14832738461) (lf 116561118134336) (lf 3557072901)) (node (lf 3959873587) (lf 3260675) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 1204359) (lf 34088551759894) (lf 3277089) (lf 1204359)) (node (lf 46732801155093) (lf 12953559201) (lf 1106046) (lf 46732801155093)) (node (lf 10805829783) (lf 50583239802948) (lf 16107536428) (lf 10805829783)) (node (lf 32438747504683) (lf 565285) (lf 1638479) (lf 32438747504683))) (node (node (lf 188423) (lf 279256166205636634) (lf 3178833) (lf 188423)) (node (lf 117110136348821) (lf 7896134315035445444742) (lf 15436283928) (lf 117110136348821)) (node (lf 53330676293661) (lf 118761685827734) (lf 12214288438) (lf 53330676293661)) (node (lf 3288719399) (lf 69826438324271) (lf 123159530176596) (lf 3288719399))) (node (node (lf 95118293049477) (lf 12953559213) (lf 10469212167) (lf 95118293049477)) (node (lf 1253401) (lf 14027432133) (lf 15436316700) (lf 1253401)) (node (lf 8265006124671624741008) (lf 1810525) (lf 1695802) (lf 8265006124671624741008)) (node (lf 106114751766697) (lf 8523726910) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 5436219409) (lf 34638576148511) (lf 1597575) (lf 5436219409)) (node (lf 18143888236565) (lf 1958095) (lf 1884328) (lf 18143888236565)) (node (lf 99517413499043) (lf 53332690001951) (lf 16107700288) (lf 99517413499043)) (node (lf 3959840787) (lf 3178761) (lf 3959840787) (lf 3959840787)))) (node (node (node (lf 1597603) (lf 12282405017) (lf 3309867) (lf 1597603)) (node (lf 46732801122309) (lf 581699) (lf 98966247473176) (lf 46732801122309)) (node (lf 12819095703) (lf 120960776315076) (lf 105565196386356) (lf 12819095703)) (node (lf 96218878664867) (lf 130857387475110) (lf 1884360) (lf 96218878664867))) (node (node (lf 1368199) (lf 35738222026797) (lf 3195229) (lf 1368199)) (node (lf 7822230218758660702340) (lf 972891882211819656) (lf 94568469331996) (lf 7822230218758660702340)) (node (lf 53330676293649) (lf 119311441764553) (lf 13423263798) (lf 53330676293649)) (node (lf 7449468971) (lf 1085498367919390896) (lf 123159664394326) (lf 7449468971))) (node (node (lf 9961593105864873607174) (lf 12685058205) (lf 11543085063) (lf 9961593105864873607174)) (node (lf 17593863946248) (lf 15906480325) (lf 12080971828) (lf 17593863946248)) (node (lf 6644080675) (lf 53332555767837) (lf 1884218) (lf 6644080675)) (node (lf 132504104607913) (lf 17248952513) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1543675923) (lf 96111964126363120197550110) (lf 1695879) (lf 1543675923)) (node (lf 88521223348365) (lf 123709085556937) (lf 100067101294636) (lf 88521223348365)) (node (lf 99517413499013) (lf 122609909481630) (lf 14227767363) (lf 99517413499013)) (node (lf 32988906012708) (lf 3162383) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 2483200005) (lf 12953493673) (lf 3178813) (lf 2483200005)) (node (lf 117108525670547) (lf 1630403) (lf 10201096216) (lf 117108525670547)) (node (lf 1318945) (lf 990910679573102740) (lf 12080242740) (lf 1318945)) (node (lf 33538393350181) (lf 7449960547) (lf 14228774996) (lf 33538393350181))) (node (node (lf 110511187370117) (lf 33539064438813) (lf 3211631) (lf 110511187370117)) (node (lf 47832447000599) (lf 12175328519692063703106) (lf 105563585773596) (lf 47832447000599)) (node (lf 123708011454623) (lf 119311441666201) (lf 123157516910646) (lf 123708011454623)) (node (lf 16040452263) (lf 679987) (lf 15436873824) (lf 16040452263))) (node (node (lf 1302663) (lf 35738356244535) (lf 12214255623) (lf 1302663)) (node (lf 32437673631771) (lf 15906480269) (lf 1376323) (lf 32437673631771)) (node (lf 29140078338083) (lf 15101304989) (lf 13087801408) (lf 29140078338083)) (node (lf 3691421747) (lf 3162371) (lf 3691421747) (lf 3691421747))) (node (node (lf 1220629) (lf 105015575691422) (lf 14362402902) (lf 1220629)) (node (lf 8117414155484147122316) (lf 132506252353737) (lf 13087637548) (lf 8117414155484147122316)) (node (lf 127005338443943) (lf 53332622835744) (lf 15033172035) (lf 127005338443943)) (node (lf 12685058197) (lf 3293455) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 1204357) (lf 34088551858214) (lf 3277079) (lf 1204357)) (node (lf 46731190542357) (lf 35738289045536) (lf 1966087) (lf 46731190542357)) (node (lf 4228112407) (lf 1744981) (lf 117659287601196) (lf 4228112407)) (node (lf 11879653543) (lf 9445746397715736690848) (lf 1966275) (lf 11879653543))) (node (node (lf 13221798021) (lf 105565331456152) (lf 3195211) (lf 13221798021)) (node (lf 117110136316053) (lf 918844288368394372) (lf 116558433779736) (lf 117110136316053)) (node (lf 53328528777241) (lf 51682885550102) (lf 15436513332) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 15906480301) (lf 1966287) (lf 8707709976289488486540))) (node (node (lf 24740957888517) (lf 11658630518499585654812) (lf 3219847) (lf 24740957888517)) (node (lf 118207768879251) (lf 6241787981) (lf 116558702215196) (lf 118207768879251)) (node (lf 123705863905425) (lf 1008925627905638552) (lf 548922) (lf 123705863905425)) (node (lf 97318524526761) (lf 1810621) (lf 1966206) (lf 97318524526761))) (node (node (lf 3288473609) (lf 69823350956087) (lf 12886007872) (lf 3288473609)) (node (lf 87421711769747) (lf 1712335) (lf 14228455508) (lf 87421711769747)) (node (lf 10773132750418740527108) (lf 1826911) (lf 117660629778496) (lf 10773132750418740527108)) (node (lf 3691405347) (lf 3285391) (lf 3691405347) (lf 3691405347)))) (node (node (node (lf 1335431) (lf 104465886920854) (lf 3309861) (lf 1335431)) (node (lf 29139004465157) (lf 9445602264933595480224) (lf 85772107743256) (lf 29139004465157)) (node (lf 14966595743) (lf 50583239802900) (lf 11543756844) (lf 14966595743)) (node (lf 32438613270563) (lf 59380205125668) (lf 14228717652) (lf 32438613270563))) (node (node (lf 319495) (lf 279255615845777434) (lf 3211601) (lf 319495)) (node (lf 117110136283269) (lf 972891882211819716) (lf 16107372568) (lf 117110136283269)) (node (lf 35736342700049) (lf 999917878962077846) (lf 105565330604086) (lf 35736342700049)) (node (lf 4228259887) (lf 1648378493627121710) (lf 15436775508) (lf 4228259887))) (node (node (lf 112711552966797) (lf 12953559197) (lf 10470088732) (lf 112711552966797)) (node (lf 18143619768341) (lf 14832771277) (lf 16107405340) (lf 18143619768341)) (node (lf 2617548835) (lf 53332555817045) (lf 14227767354) (lf 2617548835)) (node (lf 132503030833321) (lf 8523595838) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 10805715085) (lf 69823216705591) (lf 1638407) (lf 10805715085)) (node (lf 2213753419977885646860) (lf 1712209) (lf 1966248) (lf 2213753419977885646860)) (node (lf 99517413531813) (lf 69825498701855) (lf 12885934144) (lf 99517413531813)) (node (lf 1482805) (lf 3211529) (lf 1482805) (lf 1482805)))) (node (node (node (lf 873787397950718084) (lf 12953510057) (lf 3244337) (lf 873787397950718084)) (node (lf 83417800140907063963435012) (lf 680003) (lf 100065759117336) (lf 83417800140907063963435012)) (node (lf 14966579351) (lf 120960776315028) (lf 12080144436) (lf 14966579351)) (node (lf 11678343330) (lf 15503769766) (lf 1966280) (lf 11678343330))) (node (node (lf 1630343) (lf 35738222026781) (lf 3277149) (lf 1630343)) (node (lf 1237015) (lf 630851) (lf 98966515908636) (lf 1237015)) (node (lf 87046200935750735069642768) (lf 119311441764505) (lf 12214460470) (lf 87046200935750735069642768)) (node (lf 7449468967) (lf 9445818464107209818288) (lf 15436791894) (lf 7449468967))) (node (node (lf 1187975) (lf 12684992669) (lf 11543830572) (lf 1187975)) (node (lf 17593863929864) (lf 13758931085) (lf 12215189558) (lf 17593863929864)) (node (lf 2886000675) (lf 12839366271999406604316) (lf 1966138) (lf 2886000675)) (node (lf 132503030800529) (lf 17248821441) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1812111379) (lf 105565935550638) (lf 14227767303) (lf 1812111379)) (node (lf 103914386137229) (lf 132505178579145) (lf 11543199788) (lf 103914386137229)) (node (lf 1368103) (lf 1843297) (lf 14228676692) (lf 1368103)) (node (lf 32988906012692) (lf 3211535) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 4630814725) (lf 12953493657) (lf 3195197) (lf 4630814725)) (node (lf 117110136283283) (lf 5704818693) (lf 13087473688) (lf 117110136283283)) (node (lf 35736342749213) (lf 1761367) (lf 13893009460) (lf 35736342749213)) (node (lf 59927477755949) (lf 7449960491) (lf 14362001487) (lf 59927477755949))) (node (node (lf 110512261177481) (lf 35738221977645) (lf 3285391) (lf 110512261177481)) (node (lf 47832446984211) (lf 1679555) (lf 10469531676) (lf 47832446984211)) (node (lf 106113677893785) (lf 123709622493385) (lf 15436529718) (lf 106113677893785)) (node (lf 1450033) (lf 6577340466) (lf 16107962464) (lf 1450033))) (node (node (lf 1433735) (lf 35738356244527) (lf 12214919222) (lf 1433735)) (node (lf 32437539397651) (lf 8707854109071898083468) (lf 1597608) (lf 32437539397651)) (node (lf 3557072931) (lf 14832804045) (lf 13423345728) (lf 3557072931)) (node (lf 3959857203) (lf 3195139) (lf 3959857203) (lf 3959857203))) (node (node (lf 29138736029715) (lf 1581121) (lf 15033171975) (lf 29138736029715)) (node (lf 8117414157133615890572) (lf 132505178546321) (lf 13423181868) (lf 8117414157133615890572)) (node (lf 127005875314855) (lf 53332488618016) (lf 15033983072) (lf 127005875314855)) (node (lf 12148056213) (lf 3326223) (lf 12148056213) (lf 12148056213))))) (node (node (node (node (lf 1335429) (lf 34088551858198) (lf 3244315) (lf 1335429)) (node (lf 29138736029701) (lf 35738154827808) (lf 1966215) (lf 29138736029701)) (node (lf 6375596055) (lf 51132995624981) (lf 123156845821996) (lf 6375596055)) (node (lf 792726454291169416) (lf 9445746396616225063072) (lf 1032259) (lf 792726454291169416))) (node (node (lf 1105927) (lf 105565197238424) (lf 3244363) (lf 1105927)) (node (lf 99516339626117) (lf 1630279) (lf 117657945423896) (lf 99516339626117)) (node (lf 35736342732817) (lf 122060287959238) (lf 16107601972) (lf 35736342732817)) (node (lf 8707709976289488437388) (lf 131957301805228) (lf 1032271) (lf 8707709976289488437388))) (node (node (lf 9887797112474236461060) (lf 11658617006051033448476) (lf 10200743943) (lf 9887797112474236461060)) (node (lf 100615985488019) (lf 6241755205) (lf 117658213859356) (lf 100615985488019)) (node (lf 123708011454617) (lf 1008925627771322520) (lf 1597498) (lf 123708011454617)) (node (lf 132503030849709) (lf 140753327849660) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 5435957257) (lf 69823350956079) (lf 1597447) (lf 5435957257)) (node (lf 10604470418) (lf 1695943) (lf 14362673238) (lf 10604470418)) (node (lf 95119098552483) (lf 69825498701915) (lf 123158187999296) (lf 95119098552483)) (node (lf 3691405331) (lf 3293443) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 1335443) (lf 12953510069) (lf 3211559) (lf 1335443)) (node (lf 46731190509573) (lf 1597507) (lf 11275534360) (lf 46731190509573)) (node (lf 10671579287) (lf 46734747664404) (lf 100067638165556) (lf 10671579287)) (node (lf 58827831877675) (lf 15973802182) (lf 14362935382) (lf 58827831877675))) (node (node (lf 1122439) (lf 1548349) (lf 3342673) (lf 1122439)) (node (lf 6641530511650192507012) (lf 936859236700815496) (lf 10201579544) (lf 6641530511650192507012)) (node (lf 53328528744465) (lf 122060220711062) (lf 12214362166) (lf 53328528744465)) (node (lf 7449485359) (lf 132507192058031) (lf 16107864148) (lf 7449485359))) (node (node (lf 774704907479523460) (lf 103915996946589) (lf 1376263) (lf 774704907479523460)) (node (lf 144128933447761928) (lf 15906513101) (lf 10470015004) (lf 144128933447761928)) (node (lf 2885984291) (lf 51133398294557) (lf 14362001466) (lf 2885984291)) (node (lf 132504104607917) (lf 69826371108926) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11879587985) (lf 69823216705583) (lf 1638535) (lf 11879587985)) (node (lf 3394471143134332092428) (lf 53331750395921) (lf 1376382) (lf 3394471143134332092428)) (node (lf 95119098552453) (lf 105784551419033653416149022) (lf 1638467) (lf 95119098552453)) (node (lf 33538661834789) (lf 3326217) (lf 33538661834789) (lf 33538661834789)))) (node (node (node (lf 2483101701) (lf 12953510041) (lf 3260721) (lf 2483101701)) (node (lf 117108257235091) (lf 811075) (lf 10201022488) (lf 117108257235091)) (node (lf 14966841503) (lf 118761551593620) (lf 13087703092) (lf 14966841503)) (node (lf 1417261) (lf 130857387475110) (lf 1638526) (lf 1417261))) (node (node (lf 1122313) (lf 33539064504365) (lf 3277151) (lf 1122313)) (node (lf 30238247673875) (lf 876621) (lf 100066027552796) (lf 30238247673875)) (node (lf 106113677910173) (lf 123709622509769) (lf 13893025846) (lf 106113677910173)) (node (lf 7449600047) (lf 1153054011731607728) (lf 16107880534) (lf 7449600047))) (node (node (lf 1302673) (lf 864795044384964764) (lf 12080021511) (lf 1302673)) (node (lf 14563877001) (lf 15906611405) (lf 1376314) (lf 14563877001)) (node (lf 11476967587) (lf 15101305045) (lf 1032250) (lf 11476967587)) (node (lf 132504104607889) (lf 141303419248833) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 10403111059) (lf 105565935550622) (lf 14228185172) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 132506252353741) (lf 105564659515436) (lf 6936696433977169445004)) (node (lf 1324083581831888902) (lf 53332690051105) (lf 14362001475) (lf 1324083581831888902)) (node (lf 29140413874196) (lf 3244303) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 10000375941) (lf 12148088985) (lf 3277117) (lf 10000375941)) (node (lf 99516339658901) (lf 117111747322053) (lf 13423018008) (lf 99516339658901)) (node (lf 35736342749209) (lf 51682885648454) (lf 116560312827956) (lf 35736342749209)) (node (lf 2213825486369090469900) (lf 16175177933) (lf 15033172047) (lf 2213825486369090469900))) (node (node (lf 110512261243017) (lf 35738221977629) (lf 3342703) (lf 110512261243017)) (node (lf 47832447049751) (lf 13826097346) (lf 13087506460) (lf 47832447049751)) (node (lf 123705863938201) (lf 123709622493337) (lf 16107618358) (lf 123705863938201)) (node (lf 35737416622125) (lf 2105581) (lf 15033417824) (lf 35737416622125))) (node (node (lf 1433759) (lf 35738356244511) (lf 475143) (lf 1433759)) (node (lf 50031738724379) (lf 663631) (lf 1638568) (lf 50031738724379)) (node (lf 29140078338053) (lf 121510330736797) (lf 12885549120) (lf 29140078338053)) (node (lf 3557187619) (lf 3227907) (lf 3557187619) (lf 3557187619))) (node (node (lf 46730922074131) (lf 35738356162593) (lf 15033491552) (lf 46730922074131)) (node (lf 2214846487) (lf 5839167571) (lf 11543371820) (lf 2214846487)) (node (lf 127005875298467) (lf 141302345441441) (lf 1884227) (lf 127005875298467)) (node (lf 103366241058964) (lf 3277077) (lf 103366241058964) (lf 103366241058964))))))
set_option maxRecDepth 524288 in
private def p2292739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x122e0ed8206890f0044226447f85320c6223bc01108cd0056243801488e711fc28b446f88921272235c45d09f5119e23284dc88ab116425f444d88ee15d2222c47b08cd110e241844488831134221443d8916110221cc451087910ce22a8438884711bc21942bf88e60afa173c02708450a6e01a829a851f11a414742ab85ce0aaa15fc46b057d004e00982be8013002415f401180220afa00ac5850029145e2be8014893b127400a44fb8a62005226ec55b002912fe28b801488cf15e400a44458b020052221c4bf002911062c48014887b137400a443989f60052219c5710029108e233801485370a6c00a428f851e005215ec2bd00290a6614c80148823108c20843ef88460fba029c43900a5000621c800087c710f41f144038882100a20ec4450c39074622281d087f7111421943f7888a10721f9c44307e5014e1fd805287e70fcc02943e787ee014a000c3e700010f8e1f18000887719542ed42bb85c60aea212c0290ba90b6e1b182da88430d04318441783c6188a0bbc02d02ed0bc616f82f0875b0b8c1d6436f85c20dba01cc0290071030e01580c2818300ac06042e985d218d2020c02f0081032601880c8830300cc0c0437185d20dc2152c29905490dce174837285570a6c155411185d2044203bc03100ed0fe6154838e87bf0fe402943dd800218b42004273884209ca0e8c3dd0001071e0e881c700c109de070800107be101a13ac27700be09d215dc2bb075a1094222843a8817105c21e840a8cc30b5c16c81a48ca7152c32942cd859a0b5c1da43f581160fd2204c40900a50e661d4839888130fcc221840884f7016402b827a865b0aa419644218842014a1fcc43d07f1195e2a8855706d2153a2edc6570bb5197e01b82b28cbb0bfc186465b85d60b9c1cb45db8bb60ee232cc3a90795195e14c829b0559046605a81188cab0bac17283b68ca711840304329816a0d9419443db88860f6c0004651862a16c2326c09105e70bcc0fa464783ba08c40fa46058666181231dc23903e918ae19983148b8f0a0c2cbc25b0aad109e04580d487eb07dc179c3bb06190b7605a8365065d095e05d820681eb003c2d880f5014a12bc05584cf0aae13bc10d82110ada150412d864481eb14a42ab807b003e03d411881d58ada0f4c2e240f58c92155a027c3f500a5007e2d48589001e16c42e382bf01ea14a427785c50b2e0e7c315829f05ea094c128831905ba007c1dc81d5009d03d62d48589001e16c415f82f303da16a42c4800f0b62171c15f831909de17142cb839f0c560bd416e85f1077203d40e9825685e70a7c2cb400f801e13ba09ec3a50c7d02c601b8186801f19342b68597027a16242d482bf0aae17141cf82f5001e1434119863b0c8e16fc21383d101620ee412981bd099e0bcc14346478c9a15b42ab800f0a1a08cc09e82830262087c25742f38236048c17984ae8c77096c32340b187a218ea007c5970b1216a415f82f5073e04f4182825102da17c40e6821f03fe0f0431f81a30766007c0dc80b1001e0652326c13d043613ba167c2cf059a0f1a323c2110a81191611a812305051906045813101a1098e12d82808397096c141413d8a5216242d482bf0aae193413186450ada093432081cb03ba07cc0fb823700f6022c28684af009a04f407e41cb82b205840e546418aae07742c485a90c820afa322c5890b520afc322864d0a52155c11885890b52098c0ee82bf0c5e07d40ac807b02c2143412a804d034e03f40de86468c830efc1d286410ba61432327c08b061d193629484cf0aae08e4325c0910c9307740fa464782360a1a16dc24d027a0f1c16d80fc8c8b0e7c2e2464383a60ee2179c34305e519062d48589045e08e411b84cf0a1a098c214c3a5078d007e150801f05b9072e286804d034e072c27743e585760f94214463f809a069a31ec29f06660c4a31dc427078d18e6015802d041118de04581f888430fe421e84208c6b0434319c06f00c1130e08d8282862f130c25f82be8147028c18b463180760a8c15841c983ae0724030462f83ba08c40f9462d888a0f72315c3c7073e0afa314c06500c60a12088c11106e1189e1dd830e8c4b16bc1e885aa8c4709b4103462185520cba30fc233092d187621282ba8c3702ac302461984da15b230bc2650aad185609f80d88c270da41e6461184a607fa179c2f3070d183e1ad813f0c1b0bec1a183868c1708f411884f48c1308c425c4607814218161b083148c0709440b581fe8c0309442ffc3a1078d17c60e685f08bfb0aa419545fb8472150a2fcc1db03ed17de00a829905360ac22fac1db040917ce17f830e8be30e841dc45ef85520e522f6c5ed039607342b545ed89ee074c28545eb86a60c422f4c21f0442144a2bac5750029179e23b859b00c1179617d83868a8f151c23080148637029418d45e387aa0e1a2f0c26d0799177e02982bb07ea111421245dd86ae0c522edc2d7057d17661ab833f0629175e11f810f82560a0a03bc10f00ee032204bc09706291756029803907e6110c1f543fd815607fa1f4c05307d20ff22e9c16103e5174609d814900c1173e09882828b9b069c0d281570329172e000805307ba11141fa43e180020f7e1f083de8b93076c0fa45c786ba0afa213c359057d0dae00082bb07be1104213426386c60afa05fc0bf06d6098c19083bb040d) (ReplayFast.packedGroup 6 0x2340fc42e58d52013a0c2c1850b4a0b9417583b307620f4c2d48561037a152c2cd82330a02073427146b184b60f9232ac2330d3905be0b786b08b47078c359418589c60efc2d185a5030a195232dc1db04ca08122d1c65b0b451ae608280d08747071c1d181a48d6f0ca41e6441b874a004a0b5c16b08350d7e14f835f06251ad611885508d6709b4102468f86ba14da046c08d0939187603f861c81e303c434746af82be1272331c3d30d5e198a358c04b034d06de1e681b707911abe1b185368d5b0e840d3468d84ca0984295467b87be10140614409881204d2163c67f058d18ee14a863a86df0b841b742c785c20b1a316c2e10c5918ee015867a89bb113c26e417b874605ea311c1dd0c75005600a86228be702ac346409f813e17ca318c3d30c61160628085808d4b16a400485a90026004421e468786ba1472332c031006a0caa155c0350555195e1268363078d18fe0bc83908c670a9418c411182220cba313c16104aa13da30bc12b0919179618a8313013a0a6213fc13304fe08a40a781a90b95177619885dc8ba3024404184a48afb09941e64571821218ca1cbc2a9072d118611d822a88bf0cf42f2441b849e0ff2067c137019d09ee1108542819f135c0678543042a14ac0ed82590442125a12cc08303e9033e11f84d7019e125c12c85510256086429586170505096613d84d70a92058427a855505f6060a067c23f010607d413d84d70aa608fc0918283050e06f412c808302b2076c295817d041a061c05a8037019d09ee11f81f303f2076c041852b092e086426b42458c4e07d20c1c3d10be105060ae83e0826f04dc26b85550a9619942a985490aaa08bc2a585570ae20bd40a082450306144430581cd009a0ecc1d785cc830708440c1852b0722099432c4245845e05ec30586a50a2214ac0ff82650d0e0f2c0bc857c82f7073431f41418972145c11f81cd0a220ecc1d4821107960994295413789ae154c2a1813702ea05ec0be852b043614440ed85f5041209642a1822f0a96118422f85450aaa0f4c0e9828d0ba208842a88497016e050434d854c8283076c04585f90d2e05840ae838b07b617ac20d8244826f150c09b821b0a2104de2a1822f0d5a13d412184b90282058409b414187a6155209bc5490aaa074c09b8657076e0ebc3298141051a085413d46578a96118417d82fd00c20ebc1c9869b054e0aa42a6854f0cae1a8209bc221092e04dc146821504b2044c295848b0bf202ec045854f0a9a0ccc2fe46ad8a86152c2aa854907a617c417a857080c7019c031837a8d57076c0f9432387760c8a354c07f01120742353c04f07ce074424e807d03e91a9630582110a211a8e05283148d430bfc18f40a38546028a209c41309e91a6e2a58665078e152c34d469f824a034234ec54b0ae11a6e1ae85708d330484141469782c607da34ac1db04ca081a31dc0830c75079e0f281e703a11a4e1b483c88133093c04c81fe8d2309b4309430f86060c3a347c1fd034d1a360538099089907ae0f58303077909ae1c483bc8173078c05c826a8d0b09b41e5466f87560f2a31cc29505220c2a21cc63908b50d2626b84e5091e0d2421c4621846e07d221cc43909d9166e130828086930d2426c83d309d90d2627184ed07a213a4277813104c219cc2698669050a0d2414144398b36136431884d10872134c11b868a8873092421c459b8ce6134c27786690962094c21cc3c7073e19c21a4c4b1037a08bc11984d10cde0e8404c80a7069210e2164c62109d506863148684833f04b41f340478342067c164804684d709ac1034579873e121e2cd84868947128c0048578802b0e841d285a50026002400a447788ee13da345c1dd0ae91a261b683cc8d0f026405385468d0b04b406a4579894615e2341c1dd046208aa1f2c235021d0d260b5863f00250b1e1a4830d058e0f922f9c099014e11ba00ac011002910de0ac81fe886b06bc1e5434d869a0de2014c02b0052034a162c24904a612ea161c2c505860c42218c25104a612ca16fc2df05c20dea163c30d058e0c3a1f2c3e5086a0d521b7c34907e60f7c218843706de0bfc2f9830d058e0d52207c1d1081d1a061ea83d30b7919fe14a8291061d097e08f825f0505041e08f810701a10d261808349061919f61b480c28cf70bfc18183dd87ba030a33cc10102060f3233bc2e305c20f22335c36d0cd519c627186708cdf094c27180fd0c060134025866e8ceb0f2c0ba83988ce7022c32346718012004c337c011087106660cc82288cdb0c041a6830c8cd709c41e644878012121a334c2610c8916262b085888ab7156c068466784ce09a41f34665873e15c2331c3c70c6b0e7c29b45d584c2184a28ec51d0ba914de29b8013001200442354571801215c2318c24b0bfd18b61b3836d0bbd188e280850b073e160600485808c3b0c0c18645db8a3a0f1c1cf85d58026004400484548b13004c008800908cd11de1e383a50ac2161400984768827152c2094575811607d2209c5850ae906460008413032116161e383a5001116060088013086515f61d483908af3004c008846e8aeb0f1c1d28571802600442a3455b86520de2243c013090d14c60c585ca8a2f13ec2598233097113ee11a824109e906360c6822889bb138426d85ca897f15ec2cf847d0b9512760ef81e107c10b5e16b82d30631)) (q (ReplayFast.packedGroup 6 0x22c10040bd80a2025c2b18499044601442b38563012e038405e83530932022c336856b02b2118c2ac822f03de13642a182370cd60f3427b85ed06ee0e840d180d50312005c0ae81eb04ee08b205ec0970932159c045856b02b2118c2ac82f3061a0c4430e822f03de00741e6836d09b209ac0928543046e13dc2f683a1034606240ae822d07c2101c05e426b86fa035403382c305e200e41f7842e83d707ac1c4830e84471a2c2a140e180a2025c24c856701c2158a100c1f702cf07742a140e18116118c2ac83f503ee17e41dd81df03c20f34309864f06da0ddc21380d100320f7205ec30106060382051c5750d5e18da028c09700a212a42d586730aa1014604b80a3017a059c02886dc8357019400b86a680a306ac09884270b9e15d4320826500a106ae04b84a1030f059424b4167812e02f40518651046207b404b849702ce080411141678262022c320842700a217fc0fb815d030e09a431d8166830f022c0fb815d0bfe19040b386890c75059e135864e80a30eec0ef81e10c9e0a740e883ed080200e402880bf8cfa018a05ec295052215cc327849a814700ac23a8641088d01ce00d848b00e6028a04bc097017a14a410f809709dd02f626d80970a8215b405e84cf0b2e175c2df40bd812e059c2d886bb09b615042b685970b7e181c0ed85a70b0e122419a81f50b72122c05f86ab017a006c0514167812e003a051c281050617d403481ab05d5025e171832d0652136c171853b0ace0bbc1968367068200fc2a882310b7a16ec0518399039a059c23980f9012d059e0b38179030d028e1a080a287331b6c283436785c61642177c2e3065a0bbc194c21f0a450bbe17185670b56136c29d826508fa167c06581db0916196c35a8281050607d40d5806901fe024420442e3865a087c171851305c6136c17785650a5a1b6430942ef89b60b8c2968329066a181c0ed82ef05c60ca419a86cc85c70fa426d832d06520b8c1cc83670a1e099420c810f0969106619483990c0d0d9e10f860706ce12d2202c0e906cd0e66194832d05c60cd426d84050dad0b8e20c82e307320ca426d860703b609940fa865b0d2a10e417086990bae0a0c14086ab00e612f409981ab029a006c2e5441985c60ca430385a88733136c2974329865a0ca42f483290d6e0e6436c8613091602d42b285690bfa1572194c32907d3087c19640c184ca00b436a80c086531adc1cc83e90daa0ca40f18510865314841328329040d030634b847901810c2e20c83ca818308140608206812b0eec0f2830d06160a7404a447986da1b1220cc28506fa06bc20c43e98d6e11e435b826507320fa234bc133050a01ac1be45ff81261a5a1ccc399065a17a435b8399065a1014196821f06760e6428c44058daa087c29040c185c2030418684050bfd030617080730182101620283df036a0f2a1ccc3990ac611d42b986dd8b3205942a643998d6e0b8c36e85650db20e6236ec33b0ab90c3e040830e85c70b8c35b84798daa11e2171c33b0d6e099401682e10ade05942a442e185c60b841e7439986d20e642b446db82c21aaa27fc4ff08a613e40b284f48d6f136c19686b70daf087c28742418256090414146b78a5e14b2350c49d02b607ca196c32d09d10ca6194857c87d31adc24542ef80f616a40fa42bb875a0aec21f82ef07d117fe17f8303018114d612a85fe873317d43508399079d0cb619684d8883301ac029c0530832070a196c6db0a6a1b6c13286d70afa0d94275832d09bd19d609981c105090cb6154832d016a19d410546db89b6135229ac6d509cd0ffe11f828287c702442e4402d805600b4105402180420a9204ac3e307fe0252297c45b0a5e14d40b2852a8daf13a436b84d88db309b42a146d789b61354132861309ce0cec26f46d586d215f2088c2330a9901e608880788b3b08cc26b44db8432136c27740f581ea007a2bbc16103f1136e10c84da88f3167423c857702ca153a369c3a50b11136e26d84e88d9b0e8c18a44db89b2084c269844f09b6138426b81658c8e05943174367846a1b321a6c3670699039607280788da30a0c1408069037e10220b2c01b04620774130822b04fe0594140431f838e069a149c293052a15dc1b4831e8d9f070414344038806199a366c5a90a211b2e08e812707cd1b2613085508d3309a434c46a186d21a82363c2610a21023604681f2826f08c409b46498a8e1acc324460b8c16144411984f08d671acc22a46c582420de2361c17d07291b0611f81f882cb01d40b246bf86ba128a0ebc1d707711af61b8832e8b170e94251414188da15bc2c5814107cd0e660ba82a7073116a62d4823f0c111aee2b682310aad1ace11885468ca3158c118854c8b53150c11c84ba81f30d742cd406d81f203ec085806d02950d7e199835e8b4b002400880130889166e0088009002611ca2c2c2bf0ae3004400982988887004400980090885158600984228a970e7c17a83b08a03041406943c1835a1a9a1d1c35d0b1103d600780f5078219420c2c1850745106e0c2841a89c706142b84009830a0022008c185002107260c285848027061400941c7830a071a07bc185039101860c2806081cf039c07b40238626008c18a440d86c20d7418b427f84c208c41414165824209fa012c02505490006000840d02c90bae0a685ca814f029c02580fa811b) (q (ReplayFast.packedGroup 6 0x87c1f18526824f07a408e806703d614fc26a8127096e07ec299412784021b5a033c1eb092a12b41e88067091a0d6c29a8491024e124c0a0c23d0db5049e12980ed81da0f1a033c1eb00ce07bc2494067895a019c24b84fb016d047611181e903d608b4135811d024e08f413b82fb03f612c40c184b2824f049c1318276824f0a041418069010205840df81f903e6024c0ef86790432137208ec23f04e20a04141808102c60584093811d04c60f2c0d7814084ef0f4426080c309f909c604886c084d7084c10c84d284c70bec1a183d105020a0c0de811b070a0d941e783a9002a0ed2116c22d0445091e1188554845b0864276422383d207ac1ba8447094212b41e88223092607bc246835b0a6a124411e82258da219e414141ef83d617440f742238422123a09ac3cb05020a0c0d780690cf2070c2058134840b002c001846e83d307a434642018a7e024429982fb047e07e426a8161030613ca0f4c26103d602fc0f485550a22033c25c854903f70f4430741ef895a08fc24f82fb03f2123c0b08183092107ae13e8097000212920f4c213092d079e199861a83cb05b4112402380460c4c14f8584831b07a40c641e182da0ff20dcc0ab0c21067e07e819d80420c620cdc0ad013a11ca0c4c0bb0311066605480fc83130c8c12b417d80461792061c3a1018503b61cf84a281c702b404e846e816f078c2d18229079606d41ce80b7075a104421f40a384d208fc04080850246028c2038667008603b4077834f01c505ee108868c82ef16a425a4171846a057424b821f09ad02de0f180b70b4502f6141828100d202f2039c1f100e5057613e8404803b0a4400e406787a2019a078c1fb01e1029e12780a681f30d5c07c402185aa0082040c08102b307840fa401d811a00740fa415582460ffa0a9c1e7040d04b60968286812b047c04a415183b615d20a6c3c7025f0e7c081c01100121582072c22f0a2e038618b80c786b210a2033c2510742019c1e340c386b6030612a83c6817b040c20440b9823e067a05bc22900ff05540bb401d803a127203cc0c701c9019e1ac84a2800301e4000827d060a0144291809702e212a2000c07909d209f418280510a46000403f80670422154429d823303c60664131400180f213a413e830500a2148c04b84a90af611f4283816d0d92019c108812f0a76154420b85a301720f2c1e680b7029a06d4000815d003604b41b74095825a013a03fc6c900f309f41828051012e01e404a849308ae145405e81310186030403f808901c20004183815102a60ef205ec27d060a0144363809580d6025409880bd02b210dc03c415980f201ac04a8131005201ec060c0c1018704c42e7819b05090306098828501aa18a41e6836d018502f61178282812b01ac03c815904fa0c140288097012a02f413e809700d601e4247809502fa12340ac807b042212540608497079a0ddc1418233095a12440bd84a281830c341dd80c082fb09f404b844702560d4c12080e080f309f4182806680ef00ac33d406d8cc20b6416681b90b99019e033807700da01e40b8c253025e132203cc06700da01e4097c6690aa101e6033806d08fa01dc09780790a7609940b8812d023e05f41e583cd06de06d41d5820507760b1a0bec08900fe0334103820b03ca0f2c0da84be82e314ec132828304661542097c06700da025c23e80770a0e04bc29d82650aa202e420b85a307960f340da822502da057409680cd06dd057623e81ff00f60354314836e825f019c03b8079842213a2033c07700f201b4028822f04a604bc1a9806700d60902033c1310052019c141412f826212e4130828281870b8404f407980f201dc035c2610d1a084426b406784d20994098861d05be0de41be836900d6021406880d50186019c201406b82620de41b4837d0c3a09a41308265025e019c03580d3050e030c12383f7080104be09882df04ce09a413083df083e091c029828680f301b403c83d902620a0c014812f06960f1c0ae8014825f04c4141812f02bb08cc2aa412f8262038623c82e1061501e603b80e100f20d44036813100520a0c170828502ba19d40ce81bf079a0db41e58171025e18b20b8c39b071a0c2414e842501a905760988285037a0b8401483cd07960db41d481af00a618a406a807b03fe00540b684fd0b020bd41d9412f852e0a441c6407980da04c4014869702620a141be8479069a0b8431c8079056e0f2c0d782ba81c301b40988283050a137c1e6836506da0da427380e10c52034c05a82c881c3113c270859d013f10d4029407985e210b4215841d0cde0fca00cc5eb01aa0064135407780a21b1c28c85230a4a184c290865907f101c61cf83c680db025c0288493095201b405f848f00e20d4c246809f095608440bc84950daa129c2f7849e80e301ec18683bb05fe0f2c25383a9093e12ac1cb817502fa081424a406d812e02fc04b848f0952124c04a807106960d4c24684ab00da07fc0b4817108dd01b604b848f0952084424a86d5094e127c154807900ee01b204ac22f04a6185c1414071891e111c24d8493017a05a40b68171092211bc12080710422125404a80c0817f098424b40bd83fe124a028c0e1017a025c02885670ac6126404584630ab2157c2a1826d04de09c40ae816303d60744200804f025e035405f80d081c301442b180970932) (ReplayFast.packedGroup 6 0x17402d8055005e00340018031001600d42f381ab023a112419f80a501b2046c09f84410a8e096c11a8282823b00cc0d5811d08f6015402e805b012a194a0d5c11d08f60684019800d0006002c232821d040a02ec1ea81ab003d047602a805d00b600d42f381a10662199201ac1b508f60474019800d0006002c01a8546836b0c140068003001606d423380cd023906d60da821d089106d6019800d0006002c05d811d0357105c2a341a180b606840068003001611cc019800d0006002c2a38691087900d62f08365006a00c419741a188f600d401886bc8333105c21e415586c20f1c1d282be806700cc22e821508a100ce22e805d00b600cc0188279041904760068003001610f2066c01d0119019e066807b0332019c0d58524819b05542dd811d0ad20f5406681a10b5a0664033852503ce154c32584ca834303340aa85bb034204742b4814706ae178c0da81550b760d5c0d08312833305542dd811d0ad20f540cc41a1819a05542dd83430b2504762a985c300ce149406680cb02aa16ec046833f06ae041618a807b0c8d033606681050ad103362e081550b760f5c06681e505160682066c11d019907960aa85bb07ae04742d6845f0b2504760aa85bb095600742b483d500ce14940cc81e4820b17042a980670a4a12ac0aa85bb0c4618bc265811d020906d61658442835706ac0fa419982aa16ec0cc81b4819b03342d641e785b6110a0f2c68b0aa50756121864c82ab05542e041c383ba18820dac0670a4a08bc1e384430aa60e9411b850882ab055427541af873e195a0aac553035e05540338525047208dc26585090a6a0d8c2214155836a14f4033852503b605542b481c3044212aa0e1c0670a4a05542b481f50106022c26585ad0ba60d843188508836b055410a856883670cd418a41af82aa0f4c2b441ab83ba154a0aac0670a4a16842bf84810b8605942a9410582c21422068c1f503be07e409880d101aa0a0c143810500ca005c1e040cd86ba110a033c1ab0ad2154c0d785bb019a16b400e80670b8503360d5856902aa14f41ab825b03c606cc05284ab04ae03342da41b3835615a40aa853d04b6078c2ee85b50bb2095c25541af835615a40aa853d0aa6096c1f281ab0ad20dd42a981af0b5a000400741af8996170c0aa853d0d2216d430d83330b2506ae10d84ea834301c4221419986b2110a0aac21109d5012e0258198819b033424181950b25048e091808302aa07d4143826904ce077c0fc81ab01a905660b483fc80fb01f40ac40c5818a0caa0c8c22b0452036c06e853080eb040400d822904560f2c1ce814f00ea0642034c06903e50656151829f0ae1060e11e857682f71b4c27b4173857e004c004801105320c4a0b1c361078e0c6416b80090549057e00d81f10d4d054e117815282bb16241b184ba82a7059c0f9413580a215b2093c135024e124a09ac49f0952125c04682610baa0f9425381e70919049e25484a10936111c0c3411f83ba058411b81f2814f093c09a804b014e042407e410780a2007a060c36101810406137822903660f2a072c1d5003d03861b0841b078d03361988312818f02a404d8466818701640ca409f8202140204ac1e304b6095a024c5cd00920182044c211096101a60ed81dd0a5500f601e82ae803b0074007405383ca07fa016c1010d710076063800106ea00b400e805304c219cc12f82e105020a0c1e584570a2a030c03481af020e063417240538aaa12e4288811d0c6e058427a401d805a19a400e80530a2100b6072817b011200b4108845a8113031c072812702f60a04000828300d2047c1ba815d013e06fc170809507f6041c0668089056a0ae41aa8638811302243548153031a0844295409f85c210c40708453013d03861e8811d01c1057603484850aaa0f2c0d78107019a084420b853e824f0394063812302f60a0a051c66701721b3a029c0850cfe048c01480c7050619dc051401d818e048c0428283050e00a406a826904ce01940e18053082a007428d410786de0f32072c0c700020c1406580e50962135c1ad826109860d22072c66909ad031e00080e5046a08bc27d855507a2031c34e40e58002041c26683d101c9041e093822f0002058c2aa82330a16041c03d81ff02da13b2083c001024e058c2aa82330a1609841e683cb090a0dd40af81070422057429f416386b608bc1e883c7073e195400a415f8002065c0b1411d86b604720aec5a3036a06841b741358006012c0b9831e824f0574000827d02ee182c1ad8197018608c42aa811d87a214d2061c0c30a4d024610c84b0803b024400e82448127024c0af81f8811b019c252808d098a07ac2d781fb0b19023603384a503d207ac0b884e5011a140c2d7818305f61632046c57308ea166405b851f02c20a04141808d037e1b2a05bc21f09c9019e08e81e903d6019c05b8127045e04d40b181ef07a2087c061823104020d6c2094201824e07ac05b811d03d2019c09a81ef02c6087c30480c387a212d406184f083df04d40b1821f048e149a0b1c16309d904d60cb823309ae087c3054127816e07a40f58375024e04d20b1c3d109a2030c2584127816e049c0f481eb06ea00b41708224816f05c40b1812703d2047403381eb016e0bec1a183d103dd02de05b854883df0a0414181bd023610ec306416383d20474276812700ce)))) (q (q (ReplayFast.packedGroup 6 0x191c03e81a9029e02e400d83e0822302dc28f84750ae604440da85b0822305942d840b7822202dc25241118b5e04442d8812d0356049a096c5af0b620924093c12d0ac50446272821b0ac604c40d68503022216c40938282836b09f4096c0f7025906ae2bc81aa835b094424382cf09ca17c42d7412d811a11d42b9854d0af20f1c0d684c504aa094c281812d0a3d06b62a682610c8a02320d5c189090d04e606382b2824f09842a640f7812e0552032c0c700ca04e409380f6805b00ac00f4017805a005a096c02d0259051e0168146834b00b41b540b9805a02e205ec02d017905960168164834300b42ef404f805a013a085c02d07cd034602b80d1000204f408583728337028c09e419985120ee20c4c681031106462628575091905562c480110026002407340e981d202ba0a2c155028904fe019813e8313025c1e34187818e0ee20bdc2b305620b2c00440f780c203dc01883b680eb0cec03a402b87a600aa0b3c375068d056e1ba834482970dd40a5415786ea0f620a4c37506e100061c18000828b0e04000413d870e000209dc145000104e60a48000826b04e4000412782760002091c331000104761bf800082170ce400040e1866e000206cc3430001034617c8000818f0bec00040a385ee000204bc359000101de1ad800080cb0f5c0004063867e000202fc3d10001014619e80008047000419e802280570f44015404b80660032016c6770b4d00ae0288135074600ac1178051026a025c24c81ed005a162418c85a90a860b5c16a8237078e03f407d84f707b204240ad804a805b00ac117809700a2126409a81ed0b1216a42a180c7046e13dc0bd804b01c20f640e684d88057025c0008051093215b42ac84630abe005c25d802d03e6189c04b800100a212642b6802d03e600ac03d81350abe118c2ac801709760d840f6816109ee13642c486d3009a012c07e80fb038a0642016c05102cd00ae028816703e9005e03e811d0c46020c09281f501aa07e42e481df002e00b401583690c26018c0db8272805b00b434440518002042c098802905be014402f84cf0b0e08fc04180d080bf01442d480510002042c09882df0d32173c143807d035a099402f84bd05260474041831d01aa019403b405f8002042c098802905be014413f812309710146085801d000204c404b81ed00a216c402f850d003e0f642ab83a104621a9414381bd0095017e08580510b0e000409882df005204b42ab40518002042c09882df005209fc028823d0d32173c14381ad01461514093405180a20d840008097021604c413f81ed030e095420983d9077e1a7402581cd044d012e026825506c204f40d285cd02ae016402f814b009603f404d80d8830f13fc0004127826208f414381c105be00a406880870d421a9a085c001012e126c22384a1030e12ba062c003063101d601980c4800313a40008523043e12a40008523042214ec08585b300ea159c2df80bb04ca06241e5820b054e0ea40ba802e821712a403a8567024e1324085855082d30ccc02e41278002148c03a8567095200742d58127033618142c8412780ea159c254801d0b5600042918169037212a42a884c900ea159c085c6690b7d01d6000821b0a45008e07c80228003042c03a800109d2159c093859b05a60b2c2de86810c85049e28380f90aa20c64089c1dd046e01ec0fa410b800201d42b385bd020f03e431840758d6a041c2df819708fa15ec2a881dd0c5e098403a8646820f141c13e847d0af6167c2df8097024e04b42a840018002041c27480010b7a06640d040c98192044c085828c8343074c1dc859105ea166a0ccc39f0b35000600086810acd00062d580010b7d065605281b28007000c0ca4049800601220bec00302f9061600181848323000c271417f80060a620bcc0030bed057e00182bc82b7000c0e340f7800603da0aac00305d101860018060828f08ec0c8412d846e051c0e0812c828f077411b81f302b607d412f815f04ba06fc140402b80560f720a1c52d096e198c29f413f86660c9a08ec0830d3d039e001827d01fe11bc04b82bd01ce023207fc43d000609f400e844d01b20af408e847f01fe103208ec003003a0af42f9844101ff19a434e40e786ea0cfc07c817281b31154233801d089a1924001807b0106103423f403d85fa00f2033c63f00cd02ce361806680e70fe4033405d8bfa019a02dc17900cd00d60bf806680670aa40334031875e019a017c39300cd009e1c88066801b0e54033400b871e019a001c033006a116400680030016151c017844d004e1194018844100ab08e41f14027801a000c0058547006600d422c846908e2009c359825b0c5e191c039848b01fe0a0a018c055006a11640d0805b001a002c001802f089a00cc01a845902a200c4224405b82860034001800b0a8e016c117823701ce10cc02682be80ab00bc00680030016151c01a845900f602cc323846500630884228402f801a000c0058547006600d422c81a100aa1104018802f00f6191c2e48465045e08dc21983d502a900c6001800b001a00cc0d0833f06620814018847a805f0684001800b001a151c02a84410066199423d802f040a00c605d8198805f00bc018861480ab00cc01a845903b60684017800d000600c40058623047211240fa833f00f6036408d81470396119a01ac1a10066) (ReplayFast.packedGroup 6 0x1b600784b90322047c096400f801e12ec26684b9099e01b404884b700fe12d410d84b080ff09b425e844b046e168c0a0818d012602040c5840f00fd024600784bb099a01b425c819f012212d2036c3d3030a04ec077806d062d067e007820f0975064600784ba812308dc0ee83050122064200fc0ef017e067c05b800f003e06a404a84d902aa03940364095802a02520cfc01f03520d740aa8095843619c2016c02d0a52025427741978286093425b40c38026004400480ff08dd00560618014806b065c01a406d80da0052083c1070029014e02980148093012400a41938a6a00520b7c16f002903c607880148133026400a418f839200520c2c631002905f60cb851682ef180c00a41758be200520b6c193002905ae12a801482b3065c0ec41518b9a0052026c04d002904e61d280148253068c00a4111834e0052077c3a1002903960e68014811f05b400a402789da009c2b580e5011e03bc09c853e81df04141088526811f15ac0bb808f01de12b2047c56b020a023c29340ef8b8a15ac07284cd0cd21552072c0ef004f085429f827d0aaa03942d1868502ea0ea401340ef8ad6041429382110a7e03bc256856b025204c4088855504b6054400a8233050505462b581050a4e03bc256801d03c216ba094c1050a4e03bc256801d0b5e04440ac817d0b290446082811081df087c11080ed8a4e04142b540eb80ea00cc01f814f084205e206fc52d01bb086426c40db84b61862047c06301f21a8a021c0a70086129424a809702a206b424f404381d6005424b80ed091a08ec053849503c612bc13684a30582025c223849b06a611840a08043031a036c06f80dd0316063c0d281a1011e04a407740ed894612b41e981ae81d7128c25680c3874a092c1e981cf00da18c2060c079093102fe1288014814f123c05382150931025e04b84ac814f01e4257409780be12bc0758499012e029c2498631002a047c24b40a7849203b204bc097094501e6223849b011a03ac03c849704c202f424980a7017e12341b080ab0c260a0c253811b0c0a067a05fc49704c20f9407540a78936111c24b80bd092603ac12980bf091901e630f822f01d6023413e8015092e08c411a8493091a0d84055816b00f2055c2c580c080f30e8405384a308de014c026807901fa0614061814a81d70234011849e817b03ac11880bc835b128c35f863c8353180400a40bf817e12ba0b2c39f02a902fe095822f017e0a0a028c05101f218ca0b1c0130012004414d414183c609b4114413b839e0052096c24b00290486162824b096a047c00a41138c46033a080c155003d02a60a082650201013e0908133009d00d600a813b006a09342ae824d0a86094c28983610226031201ac13b002a00d42ae80a907a61652054c1630a9201ec05581c30a3100d609d8361002a00d405483c7018a0e9c34e807b0156070c2ed40a98276008c054803502760d84062801500f614740e1869c815304ec1b080ab0c5602a41e9812d01ca00bc2db4151895e00bc253412d841e14fa054c589006b04ec00a829f006a02a4011812d01ea144a096c361025902a61b083c70a860b5c03d80ab0386144a01ac015006a0a7c1b0831907a601ec05581510a4d026e10a84d2806b0d7c0118361003e0f1c1cf82d700f602ac054809b02be00d40a8c1c30aa900d6290802f0d26143c1d48035004d052608f85428277158c2d783d3016e147c00a811f0a9904b60558318822b0d4c04583f5071617aa00ac4d1002a12cc096813b09ee086c08a84f0802b052409d84f70b02005432b4149827606a427b412d827613dc0a484f102ca13cc268812d0a0605441108490835700cc16e4149827613dc10d84d0825b143427e813b09ee0594279850b00ca00bc022850480cb0f4c07c8065025904ee27a816509e6096c0d586b1096604ec1b0814904620a0c0988491014213f41a0831482930c140a441ab801e06ac281419d804606720a4c4fd0a0613c40558148804b0c6416b802503fd05960b2821509a106a61e9850a808b0ccc022416589ee059409dc13b0a0505960d484f509ee13e422981650357008c27e416582ca14320a4c003029105f607c805102f906a6278821109a1052618c835d0b0104ee066850c822b08e427a40458066017419381150291010e022804303c604ea09cc4cd0d62155206cc03f01b204e20a3c0cd099d040604a8528817b07741308165079a040405e40eb84fe051c0758646828f0984341413b831a051a082c00f0b5e04ec2ca80510aaa003c2d7813b01f2041209dc583090a15540b285c4826b04ec09a8060801f0074182808d001d042e0e081bf021505de2d7801d011a17120a7c05b009504f61b98000825b0144063813c824f049c24680bb082e12e2093c127096a087c25841278962032c11081db03da112c01784bb04ca05dc25c8101017a1782017c61304ca00bc1368126805f184c1b480bb025a0c9410482a702ea1a4c1d4802e825b0eec1018320824f135c13d84968223094c29340f58056055a04ac21101ea16e410f84af043615b42a080950aad03d600785b10222048c07a41118aae150400f800f0b62086c2b6821f095e04c4088815704b61ac41418285099e08cc0de80ab06c218142868319004205b43564111845e171a05cc54d022216ba00dc23103ba08a414082830c5e)) (q (ReplayFast.packedGroup 6 0x9a008c55908c6005c060400f801e149c00d8003000e144a007c0270036001400d8003029100362ae803f0ac9002e09c804c8013006c001c003001a1464005800f008e002c13e80ed0012058400e80c1081a01c40d982ab026e01a4059862f09ad0026015827d01de0024031800f825609fc067400980120f1a006c0470046011c001800d00f2007428882610c260f94290840d06660c4c14f851c801b011c00684d704c20d041f2800e801b0864006400f881a0042006c00d0682003c008c0710629003e34680cb02e2043a006c27d00130d740aa4003800601ac0048047081a09f400785490c2600342c781950181003e040806d081a009420683c7062a067408e8056801b04c40658047010201b4206827d0b9e0a1411981bd0632008402b800f0212052c02c815105ae03bc1528157031d002603580030011002e00085948013165400083e50a91000e001800d008e084413e8009043e0302004c68d02620a140de800900f601d40fe80d500b602c2004c131050608bc065827d00a6090420680c48007003400185d509ad000e0058079008e09f4004800306ba18f418c854f0cd20202006c023008d002e005821309a9002e023800b01f2000c014400b808e00bc02284e68013030c2c4400780360016005801505ea0024005801505ea004400a800500a20924003800b05ea003433884870d3a1474009821500aa11aa006c0c5002205cc1a080e8801700141e183d303320012003c3c5000b00541e980070016001400f801105ea0e7c2a58035078e190c01882d1055e010410b81810019007e003800b002a0f4c00882f5073e190c00f83b0800f001c00a83d300260bd41cf80350092190c1d8801f055a0abc06b8040803f0ea400a80010066007a005c01507a60004016800b00120bd41cf864307620ea400fc69309cd002e00a83d300160004019800905ea0e7c02782a107620abc3218031006e00ec0258181041e029c00f812501a900b600a83d3053605fc0af802d00e6012c018807d030200f40e9806700c203241978117021a0a32016c00b002a00042d2802f0a6e085c059815b055a0ac417e804080170f4c00a8087081a0d74000869b02c600440048013001a002c173828f037600b43478181005e074c222816900be0322016c3d30002085c021820f005a08e400b408780020f1c001839f0626058c19985a5005e14dc03ec0b30ce1005609783d300fa00541e3835d020500b634385da802b00541248518802b00b400a8102805b01f4182802d00020f4c0b084df010e0144206814c810f15bc2368017093e086403440838226010a03ec08302060f4c1cf804f000202dc03e821d0086059c04281250cba156c2c7408387a6000428c81030b1a0e7c03e804f03aa0052027c051009e0f1a03ec34b06a601441e34077845e09640a4806280df018c032c15d078d01360268110801f03ec007406382d6003a028c24d001d0136026800e809f0d8c0074049878e0b440088009002605fa00bc01d002d011e0668048807301242b1402980c60c6a00ec1050002007408f8545026e00742e981df0306021c098802900fa0a0c14381c102c2013c02383db013e0fac01c401d809e0194007801d00920144011859480cb006c007801d009209f4098827f06c205ac07a8412809f020c32380ce808f08f40f981df093a07441f8810b050e0a04099804f0362011a024c01b0a9a01941198235001e09f4328851f045e1394108808f0a720264013827d042209d404780e501de04a4088816f0afa039c1b2817702da105c07880f302320122032c26100ca173c046406584fa1894044405d866604fc019805d06ca02d41bd80d305da197a02fc34101d5015e07e800e806b0bf40eb401f810a020c28f40018036017c01a8165003e03e401180570002046c0de83c7045e0a1c2ae4001803600d40b2805f003e03e408080a300020d941d8801b07520f2202bc05f003600d40b2810101460ee200fc01b006a017c0aa80a30772006c01a815501ee019402f80b7019a015c04b801f0146087c0378031076101be09a80d102b1015e01a855d00be00d42a1801f01460ec41dc803100ee0384045815900ae01bc09e408b806a1594108852d0176036c0f1820680ef028c0a2819a80cb017c01a8089006a006c066851300be03dc1e38155014613640ba816102a5014602f8077032500d601a805f09be031c338839f0332062201ac05f011603e4083827d060a00d40e98065025e0ee41e380a3049200240088173012202bc028408b81260e7c2bc80130012004414d80ef084602cc06c8635012e022c10d8454811705840ed808b03ed024e0e9805f01260ee405181028127074c0c3409181f2018c0b940898172158a040c0ab001d01b6129800e807f0cec01f803302f601b203fc1390ce101c6050800e805b08f40164067867601b2016c243006a003a00dc02d004d003e26684b9003609f4090801b07a6003c2628317081a01c200dc4cf0976019c25a84bd089612e405e82610035019e25d807f0962084425b84cf04ca1964033407f8962022403f8431001e131425d8075043e014a03fc4bb0962084425b821f091a003c2628075001e13142068315099e02a409384c7024605f42e74075814a027405680ff01c501b601f814f00ea05e2007c305001e01b425a81470589) (q (ReplayFast.packedGroup 4 0x140008013003600342fd8010801b00140418000800b0014006801f0a250036002820f0135001600580030072147c00a80268007001c00d80130a5a00bc2b280450ab9000600580050072004c000801b00c61034001847702ae00ac2898081018a1572002c01300020014013840d0309002e00983050009001e0038026800b009c00d800b000a00e2005c0270036011c000800d0016136404a84d28017009c2f48007000217b400d8513018202fc047801900161622006c0270036011c00684d9002e009c1e98001091e0064007401789b2085c26a801700aa135a00bc4d900020f4c007400d801a006c0238017003a010c00c8215032d0076000802700360304077802b003201ba00bc22101bd0036013801b008e0034003801b03b60004060807701de00ac08a8064801b006c0178047000e0032007c07f009e19c2000c0270002009c00d8005001d00561e980b6801f008c007821b001e006c00180210036000c00a801d002e006c092802f0aca00e402e855c8047006c00184d8802b001c00e801500330214092835300310056007801b060a011c00a4021842214b200ec007001e006c001806d003a050c00fc21109b1007600d802f0aca15742a185e10356105a00bc0170086003c10e80178036000c00780158182087c26c40138002) (ReplayFast.packedGroup 0 0x4800b0002001c01c4001800a000406e8002800b000410b80028003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292739 : (runProg 5 (evenMask 217) (s2292739,get4 s2292739 0) p2292739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292739 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1341,Z3424,(R (R u1 Z18 1) u5 5)⟩,⟨Z450,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z3929 u51 51),Z450⟩,⟨(R u7 Z713 7),(R u57 Z2070 57),Z4007,(R u7 Z713 7)⟩,⟨Z964,Z2482,(R Z4094 u51 51),Z964⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1437 92),Z3610,(R u65 Z68 65)⟩,⟨Z479,Z1751,Z3949,Z479⟩,⟨Z768,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4026,Z768⟩,⟨(R Z1098 u150 150),(R u126 Z2794 126),(R Z4122 u51 51),(R Z1098 u150 150)⟩⟩,⟨⟨Z188,Z1514,Z3854,Z188⟩,⟨Z515,Z1905,(R Z3968 u36 36),Z515⟩,⟨Z798,Z2264,(R Z4049 u127 127),Z798⟩,⟨Z1196,(R u126 (R u125 Z3187 125) 126),(R (R Z4158 u51 51) u56 56),Z1196⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1557,(R Z3908 u93 93),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1973 7) 37),(R Z3988 u20 20),(R Z621 u5 5)⟩,⟨(R u50 Z882 50),(R u126 Z2374 126),Z4069,(R u50 Z882 50)⟩,⟨(R u57 Z1245 57),Z3322,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z3469,(R u65 Z23 65)⟩,⟨Z455,(R u92 Z1643 92),(R Z3937 u127 127),Z455⟩,⟨(R u71 Z733 71),Z2135,(R Z4012 u51 51),(R u71 Z733 71)⟩,⟨Z1023,(R u50 Z2551 50),(R Z4102 u127 127),Z1023⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1469 u61 61) u157 157),Z3666,(R u7 (R u1 Z89 1) 7)⟩,⟨Z484,Z1799,Z3953,Z484⟩,⟨Z773,(R (R Z2219 u105 105) u123 123),(R Z4033 u127 127),Z773⟩,⟨(R u7 Z1132 7),Z2806,(R Z4131 u127 127),(R u7 Z1132 7)⟩⟩,⟨⟨Z287,(R u126 Z1539 126),Z3896,Z287⟩,⟨Z540,(R u37 Z1915 37),Z3973,Z540⟩,⟨Z804,(R u37 Z2278 37),(R (R Z4053 u36 36) u93 93),Z804⟩,⟨Z1217,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1217,Z1217⟩⟩,⟨⟨(R u7 Z342 7),Z1563,Z3913,(R u7 Z342 7)⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),(R Z3992 u20 20),Z652⟩,⟨Z892,Z2388,(R Z4074 u51 51),Z892⟩,⟨(R u57 Z1253 57),Z3328,(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1422 92),Z3506,(R u65 Z32 65)⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),Z3941,Z459⟩,⟨(R u71 Z746 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z4018 u93 93),(R u71 Z746 71)⟩,⟨(R Z1046 u5 5),(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z4107 u36 36),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1501,Z3742,(R u71 (R u65 Z125 65) 71)⟩,⟨Z488,(R Z1868 u116 116),(R Z3960 u20 20),Z488⟩,⟨Z777,Z2250,Z4037,Z777⟩,⟨(R u7 Z1143 7),(R Z2906 u116 116),(R Z4139 u127 127),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z304 7),(R u126 Z1544 126),(R Z3900 u20 20),(R u7 Z304 7)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1936 101),(R Z3980 u20 20),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z819 1),Z2340,(R Z4058 u93 93),(R u1 Z819 1)⟩,⟨Z1224,(R u126 Z3304 126),Z1224,Z1224⟩⟩,⟨⟨Z387,Z1569,Z3919,Z387⟩,⟨Z683,(R (R Z2034 u36 36) u56 56),Z3999,Z683⟩,⟨Z904,(R (R Z2432 u109 109) u127 127),(R Z4080 u36 36),Z904⟩,⟨Z1305,Z3375,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1428 92),Z3550,(R u1 Z39 1)⟩,⟨Z472,(R u101 (R u65 Z1692 65) 101),Z3945,Z472⟩,⟨Z754,(R (R Z2168 u105 105) u122 122),(R Z4022 u36 36),Z754⟩,⟨Z1077,(R (R Z2646 u113 113) u123 123),Z4114,Z1077⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1506,Z3756,(R (R Z164 u20 20) u36 36)⟩,⟨Z499,(R u37 Z1882 37),(R Z3964 u93 93),Z499⟩,⟨Z791,Z2256,Z4041,Z791⟩,⟨(R u71 Z1171 71),(R Z2911 u116 116),(R Z4146 u127 127),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1553,Z3904,(R u71 Z321 71)⟩,⟨Z594,(R u101 Z1940 101),(R Z3984 u20 20),Z594⟩,⟨Z864,(R u126 Z2369 126),Z4065,Z864⟩,⟨Z1229,(R (R Z3315 u124 124) u127 127),Z1229,Z1229⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z1603 u93 93) u127 127),Z3923,(R (R Z436 u89 89) u105 105)⟩,⟨Z701,Z2052,Z4003,Z701⟩,⟨Z947,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4088,Z947⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3386,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1353,Z3425,(R u65 Z19 65)⟩,⟨Z452,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z3930 u51 51),Z452⟩,⟨(R u7 Z714 7),(R u57 Z2074 57),Z4008,(R u7 Z714 7)⟩,⟨(R u92 Z998 92),Z2485,(R Z4095 u56 56),(R u92 Z998 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u92 Z1443 92) u124 124),Z3613,(R u65 Z70 65)⟩,⟨Z481,Z1753,Z3950,Z481⟩,⟨Z770,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4027,Z770⟩,⟨Z1124,Z2795,(R Z4123 u51 51),Z1124⟩⟩,⟨⟨Z261,Z1517,Z3866,Z261⟩,⟨Z519,(R u37 Z1906 37),Z3970,Z519⟩,⟨Z800,Z2267,(R Z4050 u93 93),Z800⟩,⟨(R (R Z1205 u20 20) u56 56),(R u126 (R u125 Z3193 125) 126),(R (R Z4161 u51 51) u127 127),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z1559,Z3909,(R u7 Z339 7)⟩,⟨(R Z625 u5 5),(R u37 (R u7 Z1974 7) 37),(R Z3989 u20 20),(R Z625 u5 5)⟩,⟨(R u50 Z884 50),(R u126 Z2375 126),Z4070,(R u50 Z884 50)⟩,⟨(R u57 Z1248 57),Z3323,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z3472,(R u65 Z25 65)⟩,⟨Z456,(R u92 Z1644 92),(R Z3938 u127 127),Z456⟩,⟨(R u71 Z736 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4013 u56 56),(R u71 Z736 71)⟩,⟨Z1025,(R u52 (R u50 Z2557 50) 52),(R Z4103 u36 36),Z1025⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1470 u61 61) u157 157),Z3689,(R u7 (R u1 Z99 1) 7)⟩,⟨Z485,Z1813,(R Z3955 u51 51),Z485⟩,⟨Z774,(R (R Z2220 u105 105) u123 123),(R Z4034 u93 93),Z774⟩,⟨(R u7 Z1135 7),Z2821,Z4133,(R u7 Z1135 7)⟩⟩,⟨⟨Z290,(R u126 Z1541 126),Z3897,Z290⟩,⟨Z546,(R u101 Z1932 101),(R Z3975 u51 51),Z546⟩,⟨Z809,Z2329,(R Z4055 u93 93),Z809⟩,⟨Z1219,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1219,Z1219⟩⟩,⟨⟨(R u7 Z344 7),Z1565,Z3914,(R u7 Z344 7)⟩,⟨Z653,(R u101 (R u71 Z2000 71) 101),(R (R Z3994 u20 20) u51 51),Z653⟩,⟨Z895,Z2389,(R Z4075 u56 56),Z895⟩,⟨(R u57 Z1254 57),Z3351,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 Z1423 92),Z3524,(R u65 Z33 65)⟩,⟨Z460,(R u37 (R u1 Z1672 1) 37),Z3942,Z460⟩,⟨(R u71 Z748 71),(R (R Z2164 u105 105) u122 122),Z4019,(R u71 Z748 71)⟩,⟨Z1050,(R (R Z2643 u113 113) u116 116),(R (R Z4109 u36 36) u51 51),Z1050⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1502,Z3743,(R u71 (R u65 Z126 65) 71)⟩,⟨Z490,(R Z1869 u116 116),Z3961,Z490⟩,⟨Z778,Z2251,(R Z4038 u36 36),Z778⟩,⟨(R u7 Z1145 7),(R Z2908 u116 116),Z4140,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u126 Z1545 126),Z3901,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1937 101),(R Z3981 u20 20),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z821 1),Z2342,(R (R Z4060 u51 51) u93 93),(R u1 Z821 1)⟩,⟨Z1226,(R u126 Z3305 126),Z1226,Z1226⟩⟩,⟨⟨(R u1 Z389 1),Z1574,Z3920,(R u1 Z389 1)⟩,⟨Z689,Z2048,Z4000,Z689⟩,⟨Z907,(R (R Z2434 u109 109) u127 127),Z4085,Z907⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3382,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1431 92),Z3598,(R u1 Z43 1)⟩,⟨Z473,(R u101 (R u65 Z1698 65) 101),Z3946,Z473⟩,⟨Z758,(R Z2169 u122 122),Z4023,Z758⟩,⟨Z1087,(R u37 Z2712 37),Z4115,Z1087⟩⟩,⟨⟨Z182,Z1508,Z3820,Z182⟩,⟨Z503,(R u37 (R Z1888 u5 5) 37),Z3965,Z503⟩,⟨Z794,Z2258,Z4043,Z794⟩,⟨(R u71 Z1174 71),(R u57 Z2928 57),(R Z4148 u51 51),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1554,Z3905,(R u71 Z327 71)⟩,⟨Z602,(R u101 Z1941 101),(R Z3985 u20 20),Z602⟩,⟨Z869,(R u126 Z2371 126),Z4066,Z869⟩,⟨(R u57 Z1239 57),Z3317,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z440,(R (R Z1605 u93 93) u127 127),Z3924,Z440⟩,⟨Z703,Z2054,Z4004,Z703⟩,⟨Z950,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4089,Z950⟩,⟨(R u92 Z1326 92),Z3388,(R u92 Z1326 92),(R u92 Z1326 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z3427,(R u65 Z21 65)⟩,⟨Z453,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z3931 u56 56),Z453⟩,⟨(R u7 Z722 7),Z2117,Z4009,(R u7 Z722 7)⟩,⟨(R u92 Z1001 92),Z2486,(R Z4096 u56 56),(R u92 Z1001 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u92 Z1445 92) u124 124),Z3663,(R u65 Z71 65)⟩,⟨Z482,(R Z1761 u114 114),Z3951,Z482⟩,⟨Z771,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4029 u51 51),Z771⟩,⟨Z1126,(R u126 Z2799 126),(R Z4125 u56 56),Z1126⟩⟩,⟨⟨Z264,(R Z1524 u62 62),Z3868,Z264⟩,⟨Z523,(R u37 Z1907 37),Z3971,Z523⟩,⟨Z802,(R Z2272 u124 124),(R Z4051 u93 93),Z802⟩,⟨Z1209,(R u126 (R u125 Z3194 125) 126),(R (R Z4164 u56 56) u127 127),Z1209⟩⟩,⟨⟨(R u7 Z340 7),Z1560,Z3910,(R u7 Z340 7)⟩,⟨Z626,(R u101 (R u71 Z1988 71) 101),(R Z3990 u20 20),Z626⟩,⟨(R Z885 u20 20),Z2382,Z4071,(R Z885 u20 20)⟩,⟨(R u57 Z1250 57),Z3324,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u89 89) u123 123),Z3495,(R u65 Z26 65)⟩,⟨Z457,Z1656,Z3939,Z457⟩,⟨(R u71 Z740 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z4016 u127 127),(R u71 Z740 71)⟩,⟨Z1028,(R (R (R u50 Z2566 50) u58 58) u178 178),(R Z4105 u36 36),Z1028⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1473 u61 61) u157 157),Z3690,(R u7 (R u1 Z100 1) 7)⟩,⟨Z486,(R Z1865 u116 116),(R Z3956 u56 56),Z486⟩,⟨Z775,(R Z2221 u123 123),Z4035,Z775⟩,⟨(R u7 Z1137 7),(R (R Z2829 u51 51) u56 56),(R Z4135 u51 51),(R u7 Z1137 7)⟩⟩,⟨⟨Z293,(R u126 Z1542 126),Z3898,Z293⟩,⟨Z547,(R u101 Z1933 101),(R Z3976 u56 56),Z547⟩,⟨(R u1 Z814 1),Z2330,(R Z4056 u93 93),(R u1 Z814 1)⟩,⟨Z1221,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1221,Z1221⟩⟩,⟨⟨(R u71 Z362 71),Z1566,(R Z3915 u36 36),(R u71 Z362 71)⟩,⟨(R Z673 u142 142),Z2011,(R (R Z3995 u20 20) u56 56),(R Z673 u142 142)⟩,⟨Z901,Z2392,(R Z4078 u127 127),Z901⟩,⟨Z1288,Z3352,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1425 92),Z3547,(R (R u65 Z34 65) u69 69)⟩,⟨Z461,(R u37 (R u1 Z1677 1) 37),Z3943,Z461⟩,⟨(R u71 Z749 71),(R (R Z2166 u105 105) u122 122),Z4020,(R u71 Z749 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R Z4110 u36 36) u56 56),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1503,Z3746,(R u71 (R u65 Z127 65) 71)⟩,⟨Z493,(R u37 Z1874 37),Z3962,Z493⟩,⟨Z780,Z2253,Z4039,Z780⟩,⟨(R u7 Z1148 7),Z2909,(R Z4142 u51 51),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u126 Z1546 126),Z3902,(R u71 Z319 71)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1938 101),(R Z3982 u20 20),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z823 1),(R Z2353 u62 62),(R (R Z4061 u56 56) u93 93),(R u1 Z823 1)⟩,⟨Z1227,(R u126 Z3306 126),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1601 u93 93) u127 127),Z3921,(R u1 Z392 1)⟩,⟨Z695,Z2049,(R Z4001 u93 93),Z695⟩,⟨Z917,Z2435,Z4086,Z917⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3384,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1432 92),Z3599,(R u1 Z45 1)⟩,⟨Z476,(R u50 Z1732 50),Z3947,Z476⟩,⟨Z761,Z2170,Z4024,Z761⟩,⟨Z1091,(R u37 Z2716 37),Z4116,Z1091⟩⟩,⟨⟨Z186,Z1511,Z3823,Z186⟩,⟨Z509,(R u101 Z1890 101),Z3966,Z509⟩,⟨Z796,Z2260,(R Z4045 u51 51),Z796⟩,⟨Z1182,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z4149 u56 56),Z1182⟩⟩,⟨⟨(R u71 Z328 71),Z1555,Z3906,(R u71 Z328 71)⟩,⟨Z605,Z1957,(R Z3986 u20 20),Z605⟩,⟨(R u50 Z873 50),(R u126 Z2372 126),(R Z4067 u36 36),(R u50 Z873 50)⟩,⟨(R u57 Z1242 57),Z3319,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z443,Z1606,Z3925,Z443⟩,⟨Z704,Z2056,(R Z4005 u36 36),Z704⟩,⟨Z952,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4090,Z952⟩,⟨(R u92 Z1328 92),Z3390,(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z3445,(R u65 Z22 65)⟩,⟨Z454,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z3932 u56 56),Z454⟩,⟨(R u7 Z723 7),Z2124,Z4010,(R u7 Z723 7)⟩,⟨(R Z1019 u116 116),Z2487,(R Z4101 u127 127),(R Z1019 u116 116)⟩⟩,⟨⟨Z88,(R (R u92 Z1446 92) u124 124),Z3665,Z88⟩,⟨Z483,Z1765,Z3952,Z483⟩,⟨Z772,(R (R Z2217 u105 105) u123 123),(R Z4030 u56 56),Z772⟩,⟨Z1128,(R (R Z2802 u114 114) u117 117),(R Z4130 u127 127),Z1128⟩⟩,⟨⟨(R Z269 u5 5),(R Z1525 u62 62),Z3895,(R Z269 u5 5)⟩,⟨Z531,(R u37 Z1910 37),Z3972,Z531⟩,⟨Z803,(R Z2275 u124 124),(R Z4052 u93 93),Z803⟩,⟨Z1212,(R u126 (R Z3210 u122 122) 126),Z1212,Z1212⟩⟩,⟨⟨(R u7 Z341 7),Z1562,Z3912,(R u7 Z341 7)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u101 (R u71 Z1997 71) 101),(R Z3991 u20 20),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z891,Z2385,Z4072,Z891⟩,⟨(R u57 Z1251 57),Z3325,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1421 92),Z3500,(R u65 Z31 65)⟩,⟨Z458,Z1659,(R Z3940 u20 20),Z458⟩,⟨(R u71 Z742 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z4017,(R u71 Z742 71)⟩,⟨Z1032,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z4106 u36 36),Z1032⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1500,Z3696,(R u71 (R u65 Z115 65) 71)⟩,⟨Z487,(R Z1867 u116 116),(R Z3959 u127 127),Z487⟩,⟨Z776,(R (R Z2222 u105 105) u123 123),Z4036,Z776⟩,⟨(R u7 Z1139 7),Z2839,(R Z4136 u56 56),(R u7 Z1139 7)⟩⟩,⟨⟨(R Z294 u69 69),Z1543,(R Z3899 u20 20),(R Z294 u69 69)⟩,⟨(R (R Z567 u28 28) u140 140),(R u101 Z1934 101),(R Z3979 u127 127),(R (R Z567 u28 28) u140 140)⟩,⟨(R u1 Z817 1),Z2336,(R Z4057 u93 93),(R u1 Z817 1)⟩,⟨Z1223,(R (R (R Z3235 u61 61) u64 64) u191 191),Z1223,Z1223⟩⟩,⟨⟨(R u71 Z368 71),Z1568,(R Z3916 u36 36),(R u71 Z368 71)⟩,⟨(R Z678 u142 142),Z2026,(R (R Z3998 u20 20) u127 127),(R Z678 u142 142)⟩,⟨Z902,Z2404,(R Z4079 u36 36),Z902⟩,⟨Z1293,Z3359,Z1293,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1426 92),Z3548,(R u1 Z38 1)⟩,⟨Z470,(R u37 (R u1 Z1678 1) 37),(R Z3944 u93 93),Z470⟩,⟨(R u71 Z751 71),(R (R Z2167 u105 105) u122 122),Z4021,(R u71 Z751 71)⟩,⟨Z1076,(R (R Z2645 u116 116) u123 123),(R (R Z4113 u36 36) u127 127),Z1076⟩⟩,⟨⟨Z141,Z1505,Z3754,Z141⟩,⟨Z496,(R u37 Z1876 37),Z3963,Z496⟩,⟨Z787,Z2254,Z4040,Z787⟩,⟨(R u7 Z1149 7),(R Z2910 u116 116),(R Z4143 u56 56),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1547 u93 93),Z3903,(R u71 Z320 71)⟩,⟨(R u92 Z592 92),(R u101 Z1939 101),(R (R Z3983 u20 20) u93 93),(R u92 Z592 92)⟩,⟨(R u65 Z843 65),(R u126 Z2367 126),(R (R Z4064 u93 93) u127 127),(R u65 Z843 65)⟩,⟨Z1228,Z3310,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1602 u93 93) u127 127),Z3922,(R u65 Z424 65)⟩,⟨Z699,Z2051,Z4002,Z699⟩,⟨(R (R Z940 u20 20) u51 51),Z2439,Z4087,(R (R Z940 u20 20) u51 51)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3385,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u92 Z1434 92),Z3602,(R u65 Z66 65)⟩,⟨Z478,Z1749,(R Z3948 u36 36),Z478⟩,⟨Z764,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4025,Z764⟩,⟨(R Z1097 u150 150),(R u126 Z2793 126),Z4118,(R Z1097 u150 150)⟩⟩,⟨⟨Z187,Z1512,Z3825,Z187⟩,⟨Z512,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3967,Z512⟩,⟨Z797,Z2262,(R Z4046 u56 56),Z797⟩,⟨Z1184,(R u126 (R u125 Z3186 125) 126),(R Z4152 u127 127),Z1184⟩⟩,⟨⟨(R u71 Z330 71),Z1556,(R Z3907 u93 93),(R u71 Z330 71)⟩,⟨Z609,(R u37 (R u7 Z1962 7) 37),(R (R Z3987 u20 20) u36 36),Z609⟩,⟨Z881,Z2373,Z4068,Z881⟩,⟨(R u57 Z1244 57),Z3321,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z444,Z1614,Z3926,Z444⟩,⟨(R u7 Z710 7),(R u57 Z2067 57),Z4006,(R u7 Z710 7)⟩,⟨Z958,Z2480,(R Z4093 u51 51),Z958⟩,⟨(R (R Z1339 u89 89) u122 122),Z3417,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292739 ok2292739)
