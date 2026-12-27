import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2375787 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 1925325) (lf 62129454243913)) (node (node (lf 112711552868493) (lf 10201071640) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 51132995624981) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 13422362688) (lf 117108257235091) (lf 117108257235091)) (lf 34088551759894) (lf 53332555816989) (lf 2072825)) (node (node (lf 14698143899) (lf 126458065109076) (lf 14698143899) (lf 14698143899)) (lf 55531042054213) (lf 53332622934048) (lf 3227907))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (lf 6778363941) (lf 15906513101) (lf 132506789388489)) (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 51682885648454) (lf 69826438291503)) (node (node (lf 47832447000599) (lf 1695939) (lf 47832447000599) (lf 47832447000599)) (lf 1556650) (lf 123709890977949) (lf 8389615707)) (node (node (lf 121506840682637) (lf 138553498501216) (lf 121506840682637) (lf 121506840682637)) (lf 8412670172896167502018) (lf 9445746397716005191840) (lf 3326223))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 10846928735012479320070) (lf 1958095) (lf 16040960235)) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 123709622509769) (lf 1974385)) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (lf 35738356211759) (lf 9298167940976811344028) (lf 69827243532351)) (node (node (lf 3468267126628559306774) (lf 139654889193596) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 57729259987013) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 9740205138888510980100) (lf 14362001415) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15637881009) (lf 132506252353737) (lf 68726792429645)) (node (node (lf 10403111059) (lf 12214337590) (lf 10403111059) (lf 10403111059)) (lf 450611) (lf 9150593986187843240088) (lf 132507057660081)) (node (node (lf 119309428007061) (lf 15033172047) (lf 119309428007061) (lf 119309428007061)) (lf 140200551833759) (lf 140202833862871) (lf 141304359002337)) (node (lf 53330676293663) (lf 128107668971721) (lf 495453140528414758) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3342675) (lf 548899) (lf 548899)) (lf 1008894837821505680) (lf 1925315) (lf 66527500738633)) (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 50583239802900) (lf 9298240007368016167116)) (node (node (lf 117108257235077) (lf 14362001472) (lf 117108257235077) (lf 117108257235077)) (lf 104465954168998) (lf 68725987057749) (lf 2072789)) (node (node (lf 18143888236565) (lf 139652204838996) (lf 18143888236565) (lf 18143888236565)) (lf 55531042021381) (lf 123710025212113) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 15906611405) (lf 136905372803273)) (node (node (lf 1433759) (lf 109961632350236) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 122610110881991) (lf 132507192090855)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 532525) (lf 123709890928845) (lf 2072701)) (node (node (lf 990879889489084556) (lf 136354743648356) (lf 990879889489084556) (lf 990879889489084556)) (lf 8412670172895966150788) (lf 6913040483) (lf 3326231))) (node (node (node (lf 188423) (lf 524295) (lf 188423) (lf 188423)) (lf 12282355879) (lf 53331750395921) (lf 1941613)) (node (node (lf 14026940553) (lf 109962706092076) (lf 14026940553) (lf 14026940553)) (lf 62126769446957) (lf 119311441666201) (lf 62129722499121)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 69823350956063) (lf 53332690034775) (lf 69827176415294)) (node (lf 14966595743) (lf 468418346611163204) (lf 486444291670442020) (lf 3309867))) (node (node (node (lf 10268778629) (lf 15301927012) (lf 10268778629) (lf 10268778629)) (lf 1044936279761125512) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 1677893651) (lf 12214460470) (lf 1677893651) (lf 1677893651)) (lf 3691405331) (lf 1794139) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 15436734566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362477601) (lf 122610245099679) (lf 141304224751857)) (node (lf 53328528777233) (lf 8560262138234951729288) (lf 131407143297191) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (lf 6644080675) (lf 5436448837) (lf 15638257893)) (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (lf 130303739125901) (lf 14832836821) (lf 62129856929895)) (node (node (lf 954848892909928580) (lf 16107044928) (lf 954848892909928580) (lf 954848892909928580)) (lf 104465886920854) (lf 68725987057693) (lf 17249018089)) (node (node (lf 6241361941) (lf 131955757547606) (lf 6241361941) (lf 6241361941)) (lf 117111747322053) (lf 141302345490593) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 15369347237) (lf 1695823) (lf 9150666052579048063176)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 999917878962077846) (lf 140203907735727)) (node (node (lf 100615582834835) (lf 15302418532) (lf 100615582834835) (lf 100615582834835)) (lf 8389140525) (lf 123709890863261) (lf 68727664902236)) (node (node (lf 2214846487) (lf 136354877866086) (lf 2214846487) (lf 2214846487)) (lf 98531217785703672605851654) (lf 6913024035) (lf 3244321))) (node (node (node (lf 1237127) (lf 1597575) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 62128917192721) (lf 68726792478821)) (node (node (lf 7674638256168252833928) (lf 117659287601196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 136903762026697) (lf 508967238012370992)) (node (node (lf 17593863946248) (lf 131954818023496) (lf 17593863946248) (lf 17593863946248)) (lf 11732696719620923834398) (lf 69825498701855) (lf 141304358756543)) (node (lf 12819095703) (lf 468418346611163144) (lf 1892455) (lf 3309873))) (node (node (node (lf 110511187435657) (lf 16644104312) (lf 110511187435657) (lf 110511187435657)) (lf 1342097980676988962) (lf 6107603027) (lf 130307900350637)) (node (node (lf 1946361877) (lf 123157516910646) (lf 1946361877) (lf 1946361877)) (lf 3355738132) (lf 4501428942933745877018) (lf 9445818463007429755056)) (node (node (lf 7969822190145161560200) (lf 16644694136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 581699) (lf 9371954918371161129118) (lf 1157564759124410592)) (node (lf 53330676293657) (lf 876621) (lf 127558852591782) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 7315497029) (lf 136904835915977)) (node (node (lf 647215) (lf 136349643374616) (lf 647215) (lf 647215)) (lf 1062946280693907596) (lf 52232641470535) (lf 62129856897071)) (node (node (lf 30238247673875) (lf 13422362691) (lf 30238247673875) (lf 30238247673875)) (lf 16711622809) (lf 105181121531399715726917660) (lf 16711884985)) (node (node (lf 86322065875085) (lf 125359358771296) (lf 86322065875085) (lf 86322065875085)) (lf 125907571875973) (lf 141302345441441) (lf 3211535))) (node (node (node (lf 11074117765) (lf 10200743943) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 909391) (lf 7449960547)) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 122060220711062) (lf 8855513644349823500462)) (node (node (lf 118209782161559) (lf 16644595832) (lf 118209782161559) (lf 118209782161559)) (lf 1024029) (lf 139103053717661) (lf 140754468831452)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 8486430125394151096454) (lf 55531981545509) (lf 3227941))) (node (node (node (lf 13745036271621) (lf 1105999) (lf 13745036271621) (lf 13745036271621)) (lf 15637880999) (lf 114912724066449) (lf 62129722662957)) (node (node (lf 5570224147) (lf 131952938975276) (lf 5570224147) (lf 5570224147)) (lf 16174686381) (lf 123709622395033) (lf 132507192107185)) (node (node (lf 119307817394327) (lf 14227767375) (lf 119307817394327) (lf 119307817394327)) (lf 17114325175) (lf 105785658223678075989245982) (lf 140754602934462)) (node (lf 18144022470681) (lf 114912455614601) (lf 61029808365607) (lf 3309885))) (node (node (node (lf 86321394720901) (lf 17046757502) (lf 86321394720901) (lf 86321394720901)) (lf 11611234467) (lf 6107586579) (lf 132507057823917)) (node (node (lf 5704458261) (lf 138550679928886) (lf 5704458261) (lf 5704458261)) (lf 34638307581975) (lf 122060556427418) (lf 811091)) (node (node (lf 10671595675) (lf 17047347326) (lf 10671595675) (lf 10671595675)) (lf 1630403) (lf 53332690051105) (lf 3162371)) (node (lf 87046201075363972919820304) (lf 12175328519692063703106) (lf 62129454243941) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 1794255) (lf 66527500755017)) (node (node (lf 95118293049477) (lf 10201096216) (lf 95118293049477) (lf 95118293049477)) (lf 7315234859) (lf 46734814781461) (lf 139104127590573)) (node (node (lf 117108525670547) (lf 647232) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091735) (lf 68725718605909) (lf 2040037)) (node (node (lf 14698111123) (lf 131955623329876) (lf 14698111123) (lf 14698111123)) (lf 46734143692805) (lf 53332622835744) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 14832738501) (lf 16175145189)) (node (node (lf 1695889) (lf 10469507100) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 51682885648406) (lf 110620845065368920025317422)) (node (node (lf 30238650327059) (lf 14227767363) (lf 30238650327059) (lf 30238650327059)) (lf 1556634) (lf 139103053766869) (lf 8523833451)) (node (node (lf 121506572181645) (lf 139653010145376) (lf 121506572181645) (lf 121506572181645)) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794593103878) (lf 1712209) (lf 15906726059)) (node (node (lf 10805715085) (lf 11543248940) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 136904298930391) (lf 62129856946257)) (node (node (lf 6715326495144419672198) (lf 13422420040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356211743) (lf 9298154428528259072156) (lf 69826438225983)) (node (lf 10805829787) (lf 40136939708425) (lf 486445941139456068) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 14362402902) (lf 84122371432581) (lf 84122371432581)) (lf 828759099600830600) (lf 123709085524113) (lf 59930162339885)) (node (node (lf 84672462880915) (lf 12214362166) (lf 84672462880915) (lf 84672462880915)) (lf 417827) (lf 9150562459341049888920) (lf 141303419314353)) (node (node (lf 119309428072601) (lf 15034081376) (lf 119309428072601) (lf 119309428072601)) (lf 1144019320927797406) (lf 123710025162911) (lf 141304358969585)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 468430992672604198) (lf 3178821)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1008894837821472912) (lf 1925339) (lf 66528037642313)) (node (node (lf 918828891648401540) (lf 13892780056) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577771) (lf 46734747664404) (lf 8855504637150434525356)) (node (node (lf 117108525670533) (lf 15033172032) (lf 117108525670533) (lf 117108525670533)) (lf 104465954168982) (lf 53332555767837) (lf 1876181)) (node (node (lf 6241361947) (lf 123159664394326) (lf 6241361947) (lf 6241361947)) (lf 97926090784102505085681668) (lf 123710025179297) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 15369281699) (lf 14832738445) (lf 16712081641)) (node (node (lf 1695903) (lf 10469629980) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 119311441649815) (lf 140203907735787)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 532509) (lf 139103322218709) (lf 8389615725)) (node (node (lf 990878240020267148) (lf 138553766936676) (lf 990878240020267148) (lf 990878240020267148)) (lf 1630279) (lf 7181475939) (lf 3195163))) (node (node (node (lf 319495) (lf 1105984) (lf 319495) (lf 319495)) (lf 15503581351) (lf 62128917192777) (lf 62129722712165)) (node (node (lf 11879587985) (lf 11543371820) (lf 11879587985) (lf 11879587985)) (lf 62126769446929) (lf 136903762043033) (lf 508967238281003088)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 69823216672815) (lf 69825498701915) (lf 69826371108926)) (node (lf 10671579287) (lf 360328107062231048) (lf 486445941139210276) (lf 3178801))) (node (node (node (lf 110511187370117) (lf 15436144742) (lf 110511187370117) (lf 110511187370117)) (lf 1044936280432230536) (lf 8855378520966094717072) (lf 139104396091627)) (node (node (lf 46730922074131) (lf 13893025846) (lf 46730922074131) (lf 46730922074131)) (lf 417829) (lf 6376104027) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 16107044943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738289045536) (lf 140202699612319) (lf 141304224686305)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 130857454854342) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 6241787981) (lf 136905372803303)) (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 130304007577741) (lf 14564368581) (lf 69826572574827)) (node (node (lf 954848893111279748) (lf 16643981376) (lf 954848893111279748) (lf 954848893111279748)) (lf 12416639129) (lf 68725718556749) (lf 17249018073)) (node (node (lf 88521223397525) (lf 136353804124246) (lf 88521223397525) (lf 88521223397525)) (lf 125907840344261) (lf 123709890961617) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (lf 15369281669) (lf 663631) (lf 1925227)) (node (node (lf 2214731789) (lf 123155772080156) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 122060287959190) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 8389140509) (lf 139103322218653) (lf 17249050861)) (node (node (lf 4228128799) (lf 138553901154406) (lf 4228128799) (lf 4228128799)) (lf 98531217821735768159698950) (lf 1876069) (lf 3277089))) (node (node (node (lf 1368199) (lf 13422362631) (lf 1368199) (lf 1368199)) (lf 12416508069) (lf 101553310987325458780586000) (lf 59930565189677)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 119311307448473) (lf 508966138500743216)) (node (node (lf 17593863929864) (lf 136352864600136) (lf 17593863929864) (lf 17593863929864)) (lf 11732696719070564040734) (lf 69825364451415) (lf 140203773386943)) (node (lf 14966579351) (lf 468418346611146760) (lf 61029942616135) (lf 3326257))) (node (node (node (lf 13490069641) (lf 16912449543) (lf 13490069641) (lf 13490069641)) (lf 1342130966160048171) (lf 5704933395) (lf 139104127639725)) (node (node (lf 46731190542357) (lf 125356540198966) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 14967087323) (lf 1007715)) (node (node (lf 1270031589472165906) (lf 16912449615) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 680003) (lf 9371950412022486253726) (lf 1157564759124345056)) (node (lf 53330676293649) (lf 745551) (lf 1071984270166769830) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (lf 93469629776035) (lf 7315628109) (lf 16712016103)) (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 52232641470487) (lf 69826572574767)) (node (node (lf 47830433718291) (lf 13423370312) (lf 47830433718291) (lf 47830433718291)) (lf 136351858475160) (lf 105181121517887267174711324) (lf 1153058409375531192)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 117111747289221) (lf 141302345375905) (lf 3244303))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 1712335) (lf 8255299691)) (node (node (lf 5435957257) (lf 136349911810076) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 123709622509781) (lf 9372026984762365821102)) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (lf 8388976669) (lf 139103053652125) (lf 2089087)) (node (node (lf 4228112407) (lf 139654083887216) (lf 4228112407) (lf 4228112407)) (lf 8486466157489704943750) (lf 59930430971973) (lf 3309861))) (node (node (node (lf 40133852209157) (lf 1695879) (lf 40133852209157) (lf 40133852209157)) (lf 12416589989) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 3025491222364862709779) (lf 136350985551916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833297) (lf 136904298930329) (lf 132507192074417)) (node (node (lf 119307280507017) (lf 14228774996) (lf 119307280507017) (lf 119307280507017)) (lf 17114325167) (lf 123710025195735) (lf 1153061708313116862)) (node (lf 53328528793629) (lf 128107668906183) (lf 56631493189671) (lf 3326269))) (node (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (lf 15772000427) (lf 102157552558725185994768402) (lf 139104396091597)) (node (node (lf 5704491029) (lf 139650191573046) (lf 5704491029) (lf 5704491029)) (lf 34088551858214) (lf 1810525) (lf 811059)) (node (node (lf 10537361555) (lf 117661971955796) (lf 10537361555) (lf 10537361555)) (lf 1613893) (lf 53332689952801) (lf 3187075)) (node (lf 88521357631641) (lf 1695949) (lf 66527500755045) (lf 3293515))))) (node (node (node (node (node (lf 286727) (lf 3227987) (lf 286727) (lf 286727)) (lf 123705863938193) (lf 1925327) (lf 66528037642341)) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 3984712917445207425036) (lf 51132995510293) (lf 130307497500845)) (node (node (lf 86321931657349) (lf 1695808) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 51133398294557) (lf 2040021)) (node (node (lf 981871590655615122) (lf 136353669906516) (lf 981871590655615122) (lf 981871590655615122)) (lf 55530236715013) (lf 53332488618016) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 6778298373) (lf 15906480325) (lf 16712016101)) (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 47834259308566) (lf 110621361578709332567638062)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 12752076954) (lf 121510733455517) (lf 8523833435)) (node (node (lf 720662262378037388) (lf 126459138850916) (lf 720662262378037388) (lf 720662262378037388)) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 3227927))) (node (node (node (lf 1105927) (lf 12214255623) (lf 1105927) (lf 1105927)) (lf 12282290339) (lf 53331750395977) (lf 16040943787)) (node (node (lf 10805715081) (lf 11543273516) (lf 10805715081) (lf 10805715081)) (lf 62126769446959) (lf 123709622509721) (lf 62129856946225)) (node (node (lf 7895918115861830975622) (lf 13893173320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823350956087) (lf 9298167940976408625308) (lf 69827176546398)) (node (lf 10805829783) (lf 57729796874311) (lf 486445941139456036) (lf 3195179))) (node (node (node (lf 9731907717) (lf 15033171975) (lf 9731907717) (lf 9731907717)) (lf 1044936280432230564) (lf 132505178546321) (lf 110016382146554406048989228)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 417811) (lf 9150593986187843141784) (lf 141303419117745)) (node (node (lf 119309428007049) (lf 15301640271) (lf 119309428007049) (lf 119309428007049)) (lf 4362592305) (lf 140202833862815) (lf 141304358969569)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 495453140528185382) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 1053962173398220994) (lf 13282160193960349040712)) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 95119232770189) (lf 414377900465750036) (lf 9298226494919463764140)) (node (node (lf 954848893111279762) (lf 15301640256) (lf 954848893111279762) (lf 954848893111279762)) (lf 101167352037526) (lf 68725987057741) (lf 138555109966036)) (node (node (lf 2214830101) (lf 125358687682646) (lf 2214830101) (lf 2214830101)) (lf 97926681079912863791333380) (lf 141302345490641) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 15906480269) (lf 16175145161)) (node (node (lf 1695919) (lf 13892812828) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 122609976533143) (lf 140203907735783)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1024065) (lf 123709890928797) (lf 8389615709)) (node (node (lf 990879889489035404) (lf 139653278580836) (lf 990879889489035404) (lf 990879889489035404)) (lf 56630687899719) (lf 6778806307) (lf 3178785))) (node (node (node (lf 581639) (lf 1597447) (lf 581639) (lf 581639)) (lf 15503646887) (lf 53331750363153) (lf 68727060930667)) (node (node (lf 14027071633) (lf 13892943916) (lf 14027071633) (lf 14027071633)) (lf 11215908654132681342992) (lf 123709622493385) (lf 508967238281003056)) (node (node (lf 17593863946260) (lf 125357748158536) (lf 17593863946260) (lf 17593863946260)) (lf 69823216672799) (lf 69825498701911) (lf 141304358887647)) (node (lf 12819095707) (lf 3837283095438648967176) (lf 15638241445) (lf 3211569))) (node (node (node (lf 13490004101) (lf 16107233392) (lf 13490004101) (lf 13490004101)) (lf 1044936280432214152) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 46731190509587) (lf 116560447045686) (lf 46731190509587) (lf 46731190509587)) (lf 417813) (lf 8255152219) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 16107823216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1597507) (lf 140202699579551) (lf 141303956250849)) (node (lf 35736342700049) (lf 8560262142083443753096) (lf 130857454854310) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (lf 3615787041520735256611) (lf 7315529805) (lf 132506789404873)) (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (lf 792728653582860428) (lf 990910679573102740) (lf 62129856929839)) (node (node (lf 1237015) (lf 16912449600) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 51132995575837) (lf 17249018041)) (node (node (lf 88521223397517) (lf 138552827412566) (lf 88521223397517) (lf 88521223397517)) (lf 112713432342661) (lf 141302345474265) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 647239) (lf 7449976939)) (node (node (lf 5435957261) (lf 125354795368476) (lf 5435957261) (lf 5435957261)) (lf 11745452199) (lf 118761685827734) (lf 131407411994799)) (node (node (lf 100615985504407) (lf 16107724912) (lf 100615985504407) (lf 100615985504407)) (lf 368669) (lf 139103053717709) (lf 17249050845)) (node (node (lf 6375612447) (lf 139653412798566) (lf 6375612447) (lf 6375612447)) (lf 127008023060679) (lf 57731139264549) (lf 3326241))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (lf 12416589991) (lf 101553901283135817486237712) (lf 68727060930661)) (node (node (lf 1543675923) (lf 125355869110316) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 136903762026649) (lf 132507192107241)) (node (node (lf 101715094462613) (lf 138551887888456) (lf 101715094462613) (lf 101715094462613)) (lf 12819292335) (lf 69825364418591) (lf 140754603065566)) (node (lf 14966841503) (lf 119310502125765) (lf 57731273252903) (lf 3244349))) (node (node (node (lf 13490135177) (lf 16912539772) (lf 13490135177) (lf 13490135177)) (lf 11745468587) (lf 6107619411) (lf 139104396091621)) (node (node (lf 1677893637) (lf 131953610063926) (lf 1677893637) (lf 1677893637)) (lf 34638307680279) (lf 14832853147) (lf 1007699)) (node (node (lf 1270064574955225115) (lf 16913129596) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 811075) (lf 1843297) (lf 1157564758855909600)) (node (lf 87045020344130017658339344) (lf 876623) (lf 130857387475110) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 14027432133) (lf 15638257865)) (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 47834326425623) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 1695811) (lf 30238650343447) (lf 30238650343447)) (lf 12819194011) (lf 123709890978005) (lf 8523849851)) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (lf 125907840311429) (lf 9445746397716005191888) (lf 3260687))) (node (node (node (lf 11074183301) (lf 10469212167) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 1695943) (lf 7449960491)) (node (node (lf 3288604689) (lf 138548935098396) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 119311441764553) (lf 9372026984762097385646)) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (lf 1423205656265326620) (lf 9298167940976811344076) (lf 69827243663455)) (node (node (lf 6375596055) (lf 138555109113976) (lf 6375596055) (lf 6375596055)) (lf 1646665) (lf 59930430971941) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 14227767303) (lf 40133852274697) (lf 40133852274697)) (lf 15637880997) (lf 123709085556881) (lf 68727060930605)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 16174686353) (lf 136903761928345) (lf 141303419363537)) (node (node (lf 101715631349909) (lf 14362001487) (lf 101715631349909) (lf 101715631349909)) (lf 17114325151) (lf 140202833862875) (lf 140203706269886)) (node (lf 35736342749209) (lf 119310502125705) (lf 61029808136231) (lf 3277119))) (node (node (node (lf 95118293082253) (lf 94568200896536) (lf 95118293082253) (lf 95118293082253)) (lf 15771984035) (lf 1744981) (lf 139104396091565)) (node (node (lf 5704425477) (lf 548928) (lf 5704425477) (lf 5704425477)) (lf 34088551858198) (lf 53332555817045) (lf 679987)) (node (node (lf 14698127515) (lf 123159530176596) (lf 14698127515) (lf 14698127515)) (lf 46734412161093) (lf 53332555735073) (lf 3195139)) (node (lf 123705863954589) (lf 1679555) (lf 57731273498697) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 1794243) (lf 62129454227529)) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (lf 97318390292645) (lf 50583239802948) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 14227767360) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552431766) (lf 53332555767885) (lf 2072805)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 123710025212121) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 10773348923200854310916) (lf 13758931085) (lf 15638241481)) (node (node (lf 1433735) (lf 13087506460) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 51682885550102) (lf 110621361574202983892762670)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 1392794) (lf 139103053766813) (lf 13946306041455445885018)) (node (node (lf 990879889489084564) (lf 131956697071716) (lf 990879889489084564) (lf 990879889489084564)) (lf 8412670170696942895236) (lf 9445746396616225063072) (lf 3277079))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 15503515811) (lf 62128917192781) (lf 130857723322538)) (node (node (lf 11879456905) (lf 13087637548) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 136903762043081) (lf 62129856716849)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 69823350956079) (lf 1826911) (lf 69827176546366)) (node (lf 12819112095) (lf 44535120437257) (lf 468429893160960036) (lf 3244331))) (node (node (node (lf 110510650499205) (lf 15033491552) (lf 110510650499205) (lf 110510650499205)) (lf 1044931881714614408) (lf 132506252353681) (lf 110016824881924623630434348)) (node (node (lf 15944596496403) (lf 109963377180726) (lf 15944596496403) (lf 15944596496403)) (lf 3691405347) (lf 9150593986187708924056) (lf 9445818464107210014928)) (node (node (lf 6789122479188201341064) (lf 15302516836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362592289) (lf 140202699612375) (lf 141304358904033)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 131407277777095) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 1679437) (lf 128108608659657)) (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 130303739125925) (lf 50583239688212) (lf 1957999)) (node (node (lf 954846693886673028) (lf 15435874368) (lf 954846693886673028) (lf 954846693886673028)) (lf 855785096552431766) (lf 53332555702301) (lf 2039929)) (node (node (lf 6241394717) (lf 126458199326806) (lf 6241394717) (lf 6241394717)) (lf 97926681115943859833552900) (lf 123710025113761) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 11611185285) (lf 8707854109071898083468) (lf 16712016073)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 122060287959238) (lf 132507192058031)) (node (node (lf 87421443301523) (lf 15301640259) (lf 87421443301523) (lf 87421443301523)) (lf 4362444829) (lf 139103322218701) (lf 8389501021)) (node (node (lf 1302559) (lf 131956831289446) (lf 1302559) (lf 1302559)) (lf 98530627489893313900199942) (lf 7181492323) (lf 3211553))) (node (node (node (lf 1122439) (lf 1105987) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 62127843385361) (lf 62129722712109)) (node (node (lf 14027202705) (lf 116559775957036) (lf 14027202705) (lf 14027202705)) (lf 11216124826914795126800) (lf 123709622493337) (lf 508967238280806448)) (node (node (lf 13745371906056) (lf 126457259802696) (lf 13745371906056) (lf 13745371906056)) (lf 11732417495893667069982) (lf 53332690001951) (lf 141304358887615)) (node (lf 14966579355) (lf 468414498119122952) (lf 1062977070777794724) (lf 3260721))) (node (node (node (lf 10268844169) (lf 16643981319) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 5839167571) (lf 139104127639781)) (node (node (lf 5704425491) (lf 117659958689846) (lf 5704425491) (lf 5704425491)) (lf 303125) (lf 8255168603) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 16643981391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 565315) (lf 8265145767599913156766) (lf 1157564759124410608)) (node (lf 53328528744465) (lf 647245) (lf 1071984270166769830) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 6241755205) (lf 16175145191)) (node (node (lf 647199) (lf 131951596797976) (lf 647199) (lf 647199)) (lf 1062946280693907620) (lf 1761367) (lf 69826572574823)) (node (node (lf 17044108140563) (lf 17046683712) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 16712016089)) (node (node (lf 121506840682651) (lf 139652339056726) (lf 121506840682651) (lf 121506840682651)) (lf 117111478853765) (lf 123709622460577) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3277179) (lf 10000375941) (lf 10000375941)) (lf 1026915284114751620) (lf 778319) (lf 8255283307)) (node (node (lf 2214731785) (lf 126454307012636) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 999917878962077846) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 16643981379) (lf 118208171548823) (lf 118208171548823)) (lf 1024045) (lf 121510330736797) (lf 16980484317)) (node (node (lf 2080595991) (lf 136355548954736) (lf 2080595991) (lf 2080595991)) (lf 7896134315035445444742) (lf 59930162520133) (lf 3178789))) (node (node (node (lf 1122313) (lf 1695751) (lf 1122313) (lf 1122313)) (lf 12416508041) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 1812111379) (lf 126455380754476) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 136904298930377) (lf 132507192107217)) (node (node (lf 119307280507029) (lf 139651399532616) (lf 119307280507029) (lf 119307280507029)) (lf 12819292319) (lf 105784551419033653416149022) (lf 140754603065534)) (node (lf 1318945) (lf 119311039013063) (lf 61029808365639) (lf 3277117))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 5839151123) (lf 132507057823949)) (node (node (lf 46730922074117) (lf 136351656640566) (lf 46730922074117) (lf 46730922074117)) (lf 30239992635415) (lf 14967070875) (lf 1007667)) (node (node (lf 87421711769747) (lf 17046683727) (lf 87421711769747) (lf 87421711769747)) (lf 1614019) (lf 53332690051153) (lf 1157563659344281824)) (node (lf 87046200935750735069642768) (lf 876635) (lf 1908841) (lf 3244363)))) (node (node (node (node (lf 873787397950718084) (lf 3342687) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778298403) (lf 14832771277) (lf 136905372803301)) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 52232641372183) (lf 69826438324271)) (node (node (lf 47830836387863) (lf 1597519) (lf 47830836387863) (lf 47830836387863)) (lf 12752076954) (lf 139103322218715) (lf 8389615723)) (node (node (lf 121506840682645) (lf 136354475212896) (lf 121506840682645) (lf 121506840682645)) (lf 125908377182341) (lf 8302034753247350751392) (lf 3293455))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1827023) (lf 4501501009324950700074)) (node (node (lf 5436088337) (lf 139648446742556) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 119311441764505) (lf 9372022478413690945710)) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 8265136760400524181660) (lf 69827243663423)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (lf 44535120453701) (lf 57731139018789) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 14228185172) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12416589961) (lf 132505178579089) (lf 62129722466349)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 9150593986187843240136) (lf 141303419347153)) (node (node (lf 101715094446217) (lf 14362992726) (lf 101715094446217) (lf 101715094446217)) (lf 140200551833775) (lf 123710025195679) (lf 141304359002353)) (node (lf 53328528793625) (lf 128107668906181) (lf 495453140528414790) (lf 3326271))) (node (node (node (lf 112710479126669) (lf 100065759117336) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 51132995625029) (lf 132507057627309)) (node (node (lf 86321931657363) (lf 1597504) (lf 86321931657363) (lf 86321931657363)) (lf 30239925518358) (lf 68725987057755) (lf 67076786634802)) (node (node (lf 10671579283) (lf 125358553464916) (lf 10671579283) (lf 10671579283)) (lf 55530505183301) (lf 53332622934096) (lf 3219847)) (node (lf 123705863954585) (lf 1794253) (lf 66528037642343) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2375787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x934470812116692ae634786051096241455386970442245c46187550eae0b4416b8ab8969701d426983e5153e0fb2555cb3f06f616cc394884b120a11f41c0846f0e1a24045a385f70bf2243c5a4888109ba2d0c18c8075019e2c8407280fb02e2228c0fd80af15560abc2f64b4981f22c825a3c65516812d165a188808f2720c43c94b4389ba18bc03a83ec96831424590873105de2b4a59fc65505862cfc48387051226181436986cd0b86112c34786f30df216a44808731121e15dc30e85eb0756128259fc46f0a12121a59ec6ad0bd52cee26184b296731c6c38087728ed318ac3b4871a940f281c04d4b37865a245a3fec7fd07f12cd617082fe96671c244c44b31889a0f42597ca57015e071c1854b2d81f2054a595c15305e2015c10e82629653041407f801e964f0e042454b2589ba18bc591c07507d12c862848488963f18a426b871a963b0ed42f54b1b8dea122258cc11d02322792579c38115e52c5e22583d2962b0bc437e84889627151c25c4b1182420bf2587c3ad0bc52c3624f83d093b70b344ed809a9617079c2c247998f32026a584c3ad160f16a42ef4b05844228ba3ffc09b0ffe20cc3cb4b038d0e2b52580c24d06112bfe237848895fb0cfc1854afb8896161257cc13f06192bde3fb83f895eb11bc2434af38b52170a578c13909692bbe2bc814c95db0e0430385ca95d707c40a64ae581f62b92574c62f12ad287650e85c695cf0e045104ae58a162b8e1c0848e95c30cfc1844adf811206b256ec0f909152b6e09c8ad986260c2a56bc24506111fe6408878787f21e1c3fc4ad581120a72569c6f30b892b4636883c90d1e0eac2fa4acf84f60a6a4f9c1ff13e52b3609c830c8c1f0ed430785f0959718441324ac98092012c17f4ac78852190c2064ac589ea0612561c09b06a61f763ce882b0fb92b06312823304d12afe0e48abd819602ba116c235045a007a55dc13709652ae60ea80ae956f1aac33586e6956b156c25742d585aa02ba035c06b072e0fa2559c24d0bd92ac631686f0955f00dc01d8169095a0f92556c465015d2aae06582b3015d1fce39886f50e421c7c244848707f203f41c687f310661f8a3bdc77b0fe60fe2554c6970a9a1d2a553c5a90b892a9617e82fb024a08fc11e89e4954720d43be4aa1859611443694a9f877618741db4a9d864613dc3ae4a9b8c821aec15f82b906412a6605c80b706d52a5e31a86390b852a560e784f70ae12a4e23784a295230f3c05d83c8951f16a42f04a8d8dee1d22545c07d15052a2635882d50ddd296652c88c2950f080c4854209838a0822542c2d104c529ae26c8a6a950729d40578a8182f20d5c1914a7584ea29d2537c27514dd29fe34b86ca94fb0ed425c4a7b84ea02ba53cc17b01c529de3fa83f894eb0d541904a738c3a243a52cc1fb148a02bc168827514b1279e1ad89e694e31d84532c5610eb129660bd819514b106660bc819914ca02ba537c179015d29b613c832694b3296400f4a6b840605a2534c3630645299e1ab830a94cb0b4414a478d8f1a1ff2531c54d0e9129860e18a4586460c9c0e38a4494bf070c52ec2d1015d296e1ac830a94b308a414a4a5784920d541834a55863218bc5234a538a66080c23084d90b4d085e135821704d929462848584949f13ec2c24a4d865a226a525c329065a2372524c33f0645291e26e871a948b0adc0574a43845609a2520c2d90cfa1bc251fc2d904d928f61268268947713e42064a398d5a1d5a3f7c82b0fdd166e1da84b48413166c1044a37945e243251ac245061928ce380891494630b841784a2f8b5217ec2e34a2d803e28ae1bb837907d128a61228306944f0ac40e380ae944b09b41358217046d288e1f583e9083a0ea2510c46f0915287e1da85f08f5720d43d54a1d8df2122a50dc8c305b2244250cc2310c4e099a50bc4d3020205b250ac50b091d1f1641a87c4924b249400f4a1388c20faa508c3191225283e42f895b015d283626e84c91325282e0e781848d331a643488a0981360fe4503c799106a1fd2502c309061a07440a24a038c2217b2500c1cb01c2050a4ffc54d0b0127f618c888693f709342f849f9839a13e24fbc17b064d27d62988521081927ce10380ae93e3026c030879710661e3a4f7c179064527b603e829c8f43026c3c687a093d70d7403e80ae93d301f406849cb825e038a3bfc77f12aa0cb4480491984320942429c37b0915208e16e806f04d51dfe3ac877f06b2239a3bfc7590e02254c383894d0eaa1ab44a7833f0e12251c42a894512360ee435586b10d820b843bf894913c612e23bfc2e10bf616a419f8729128a246c48c885308de0bf417d86ff024a049c11f823d0efe192431b882305e203ec39c89cb1151208e11082250b82002c243877908361dec41186668eff21544a289431232214c2e2822500161df43bf8799013602c44f3c35d015d2796005809b0efa20d43cc478380161e0c3c049e3822a0bf24f0c00b07f21e0441887f68f17002c3c6878a93bf0b6437449dd81360b3c4edc79710661f2a4ecc31d0531275e10281fd015d2756358875693a7185c126826a93a30e0424344098812007a4e7c6fb05f5273609084a49397149c29d840c939308fc34c85e0938f049c2a78343138b128c37e82fc935f26bc4d285ff134d26be30285fb135d270e479860511e9) (ReplayFast.packedGroup 6 0x15044258b8509f61cc43248b890343068410081fb14f60a625c4c54110962e145d28b89170e01bc29e841f0a852e96425833f174a0d741ad80af00fa2e9e4ec81a4974b245c3b887470d1e1ba25d1c5f70c4616dc4864ba18c4e173a5cfc27b064112de1da84b6973b1dec3f14b9b93de02ba5ccc179064a09e41448b2903490d461a887dd8fba026a3cec82b0f392e5e20f846c972b0874324829c972713ec07281a3162a122410e86f517230a745c7c6490e612e3610e8a30971715343d84b89970e2e24214853c97132e142a08b870a7a10ac0d28a6f05312e1e27a8322970b0fec201853c93d311944f44b8385c20bea5c0c07d03492dfe33f86ec96e32dc45bd454381a210ac03e854287530ddc1d44b6b80a2013c41f8a6b10752d0630a86ad0ddd286603980d093c7015c1f5472b876a12ba36fc2e11462039419180e3067e278a2ddc8e1066e230c27d85bb0dbe1cac316861d0c4e2444487890d0b6e19544858aa705de2d02395c8e10b761b7c19b88c30e562d0407d80f911462204298807514312da6041822f05352d0648288ff14620ce410e88a30a621484206827b05362ae60ce832694330b8448288ff01ca03ec451852114d6103408a827b05fa0cfc190472b89f61b7c19b88c30e52242c2db890d0462173c395837b110203e424745b785c216dc518848f091217043f9c6f50e611cae23e84fb0462173c211853d09ea13cc3f945b785de120c5a084870e5616dc37f44838df2120c2e347f3909623fc11885cf06f60e64243846f064e242413c84c9003e04cc25946df85c20cdc4618905120623f447f83bd09f61c3c394864908521b7c4868627046219e43388911081a13cc39883390dea1c7445189170a42242c3bb84890fe6121c07c84111572220436582c300ea1a3c133875b04722aaa36fc64909f61cc437986f50b8a0bbc24445bb91c217dc27d85bb110203e45188489091e08742df86f506f6243439886490b9d16ee19b88c300ea16ec48b86df121e17fc2fd8911121a19e450c46df80ea17dc19b88c31096241447f84fb08fa1ca45b5890908de122424380fb06f6228c5bf84290dbe1b04302890d0ce21034290865c8dbf10a4461884b120a23fc4888a1b0d5a19b420684f30eba1d541ad835d0dbe02bc100807d16d12dfe2fb88c3109624145ba890d0c0a244450d86ad0dd6118420f84650a7a13cc4f3875c8b7701d42fb88c31096241447f84fb08fa1ca438e87310c9228645b5890908de121c1bd85bb121a2dd611885ce96d72dac5ba4a199186212c48785ff0bf6286c486823114320a5c13a891896fb110421e85f296f71bbc37884290c8210325bcc5ff0c16253a5bac4c9076a2dd429e84f3095d2dde08a84a296d713641da8ab516ea0fac58e840d0b12118c35a8b6b096d2dd6211841f07c50c3e08a830e96e715842574b7186ee0de41f14b6f86be0d840574b6d827205ba5b5c137015d2da603780d096cf03ec57f4b65888210ec3774b638dea121a5b0c46f09492d7e1fe84070a792d7601a82628a8b112c36945418a8a0ffc2a04b5b86120924057813506152d66126830e96af09341864b55822a151c2594b5380fa2d4400f8065045e034414a845d04f610325a8c229169f09e414a4b4d8452091c5a5c27904352d2610e8229045e28c400f80e502f6069a5a2c24b0d5e17b252cc2dd00e609aa3fbc6ad0c2a17b23f3c4750a9212823d8c71d0e911c4603e87108f032a0c5458711840206b232ec90b120623f442489110f621954388844b088e296448986050cba2d1439884ff0aee1e0441887f707f216ac2e285c3043e0894175838b0dfe1f8c23b877990661de400547818fda1e043f38b49043e0894005838b08ee170c25085a907612d2655385c507621be42504b458de61c8438f85c50b860fe411287f707162cfe41887e695570cfc17d4a59889624042218705120e11bc2848b21090e03e41bd8b448e2b0a8c366471394aa2202388c9110f6219544858729092e1c4448987770c0a1b2c369868f054e2cfc2bf858309f6144428684ff017a228c39681d70d1e212c482890311fa212419b88c30e26245c349874907f206cc50347138eaa1d5c0ea835b015e15bc03e84f703511c4638289070cbb242c23789110f62195432e8b410e5216cc23e870d15561c4c38887150c0e2404425890511fe2d1c440807504da085c19c83371146230c117801f01fe05c41008a58968f11bc5a44aab8e5216cc23e870d08de2aac303890114aa2d244404aab88de2d1a3d8c90b12221ca448687030e161ddc4838b4b0a1211bc4258905120623f4424857f0b0a2c842a3854d0a9e03e407780fd01f6245c3ac833f06b60d741ac80af11c202c417082fb03ea1ec43d9883110561e043ce800b0476026a32ec90b12221ca4555890d0e061c2c3bb89070a12197459f857f1697112c5a5465d921a1c0c48982c30d1e197430586cf88961b4232ec68f0586243438589070a1211bc4808627169619743674b4b921a2404313870b120e1424237890311fa111c3f9870b120e1976324865d118608c42e7837b090d2cfe2a3854d0eaa245a55cc5090da6112c20887f295570b0c48589110e52195459f837b1556241c38289130eee181436986cd0886112c480868f0e0a244c24b884b120a23fc5a588811572243c30e85ed0472)) (q (ReplayFast.packedGroup 6 0x7d64258905027a1ecc15881f48f670cfc44087b303ae03e417082fb04722caa3d9c881067e03e4170884b120a240c47e88ff109204f458882fb05fa28c408e821d0b6e022403e89e7122e1c743a387b10a8e1fd428487b28feb1cc43248297063a09ec51d47b38556083c28185130aae206440b8831106a1efc3fa83f90d3a090a0afc8e102be241442587b3051229bc06581fb14b90a26144832094df212c47f813d14de06b2586c2db05a602ba3d9c84b120a1ecc10081fb015e2a1e13a832094df03fc082801f0f9f09e419047b39096241447f813d0f9e2d243d989cb13d30a4419049cb835229bc14a47cf80fa1c4407280ff020a28c400f821d169d1ece14e807d053a0a5c041827504f202bc00f817901fe272a307c07113d1057e0af813d0562212c48281f583ea150616b80ae83eb071c0e681a905120c9a0afc8e102be212c482870f0e5207d4101820113ce1dc20fac8e102be212c482813d0c1e07d419f88e10e521c3c3b789170e3a0b8409e82fb05fa1ec43a381150a81183e4258905027a1c3c394877103eb07d44f345d988c6167a2a0c5470bb215022edc3f90d461fd441a88268bb31364230859e8a832e1434782391096241447f8909076e11bc37f85d9121e185c2f741f580fa1c442db80e51719057e09e81f502be15d4543415f96a60cfc42589051216057c0eb8201038e16144f380af0886245c15f871d0e8e1cc432486c30dda24420afc33f05c2242c17d823916a607d4425890511fe04f423e8b490b6e022403e808302be24444f389170e3a1ec43a3854d0e621a5c48486490caa243c48686110c1e15020afc33f05c2242c17d82391096241409e8ba304ce057c03a81a708d205e437782bf015d16de0d4831d052907d65a9833f161a061c170884b11fe0a0417d82fd022a07d410e8229045e28c400f80e514f107d611c814704c6099402b80750bee2e8c48085b7122224342258afb159615fc1e881b5121e176c4e485dd0da202f416681f50f9e20ac3d94b53827a14245868a87950e242c19f884b120a23fc5a48b9b0a8e07543d8891706b615740578b5301fe1c425cdc5a10b4613640b08711034e06b40be831d01120a5c206866d08d52c3609e8a8712160cfc170884b120a23fc17d82fd169208e4131826500ae01bc03a85f712022c343d889e7122d2c362a385a10b4613142218b0d12112e4e034816e827b0cdc09e88c2971f01440298310970b13142594b7b802a0144006804f0222059a5adc31316b504f609e89f58672228a338c0af034301440298306827b068448288ff13ea2e7c33882b105ae212c482813d06ae02ba338c1a1120a23fc4fa8671173d2d7e35587568ce3068409e84fb0ce219245638359122d2b1e38e87308ce3241447f86708a871954398422d81f22c520d0c72908fa04f44258543122e1c74116890b120623f44248b8509f61cc432d864d03422b1c42582d105ae2e6a563c71d067e0d541ab87b10e8e02bc2a8854b0d3602c450441a1845a242c27d872908fa04f44258543122e1c743988655121a19245c28b5f17262b1c5c3853d08562b545d2821d03412b1e324871d067e0d541ab8747015e1b0c03e8a5103ae2e922a1cb8516be0d64190832315062e1c13c8ac7032e066c0ce817b0a7a007c211841f0a860a1c06380428a87150c14e422d827a2e3c48b871d0e521c3c3b8891110960cdc27d87310c9208b44808a1b0e3a1ca423e8b8516be2e4c5d38b870a7a100420f842b16f61bb414c861505721afa116c337143613ec5c789170e3a1cc4324813d0e521c3c3b88911109611f45c28b93174e2e1c29e842b15aa087411681a1962a068407c8880974f0cfc1aa83570e8e02bc347807d0dda03345d34b8f9222212c394847d171e04f25d4c6790b9d2e3e5c28b5f06b22a0c1908323170e0b6c03e8279158e065c0bd853d053a007c20f85438066150a09ec337027a230a55cc6410ead16ee08a84b8827b16ec09e84fb11fe241444080f90672228c4fa8b1504f6122410e8ab90dea2e3c14d4a7b8aaa154c504467193ea09ec55c82988b7704f42dd84fb11fe24144808339114627d4101827b157208b414d86490cda19c43988911121a1bcc30583810b8508b642588ff043a2c5407281a502f608b448686090702281e2418486827b04f44f5c33711851e361fc878d0f691eb63d6809a8dbf15fc1df84a08a832b541d185ce827b16ec19b84fb10962384480890b0dbe220407c8ae314622c84247890d043a1bd437c846f08e20dec1be8731121219242e7813d0bee240c47e88491436184457d864d121e077c0f783f91392281a09ec72908fa15045c28b5f17260a7414b807d033a020c13a8279003e02bc09e80e28dbf242c27d82e10e5211f42a08b8516be29ec488860b08962bec2db81d7121a1b7c16189eb0da12e6604d81f50f5b1e5c41987ac93d71a3c42582d105ae02bc5cc835d067e245c17d86970472280c48746df8e5211f42a0884b16be2e4c4f58ba9043a08b40bd86de93d71ca42a0884b170a13ec32484290e6214f438e84f5170e245c0d2835b13d52ea62a08b8516be0a7414b807d033a020c13a8279003e272c0574a7b866e1b0450d8a7a974b069414e817b045929ee485872908fa150427d8b930e1e2e8c53d86f5090e0dec1c0890d171319e45ba4a7b8e52) (ReplayFast.packedGroup 6 0xeac34785ea979315440964bc7868e0d243c44bc5822a053a5e1c6410d712f06184830d03a203740a24bbf83e207944594bbd91d60074009801b10bd2eee079850b09112ee62f585f1057a1aea5dbc3810b8d2ed63c58bb389fa141c3fe4445889a11145d14bb18d26201a5d7c789175b1fb41d84bab8e0e26a25d3c67d0e712d460098b50974b192439c4ba38a9615445044ba1919a236433d8b6580262d925cdc01b10612e5e23984889723007400d801310992e1632c8aec852701f404484690dde0a4c3734b75813620b43514b71888e28225b2c01b003a20825a9c01d003620ca490c01d12412d4600e801b114d2d3e03e82949693266410f892b12c221944f24b4584720bfc08a816904ae05aa594c7a1103d2c663598646953f0db440689e48ce30b5c168867094ef09e4114824504350e7e1cf80410d120a72515cb9f0035060e0c1855b09f12506038846501a124f617182e50f0524e61ac8320926b019406849338a9615343fe87870f361e2c498c5ad0dfd24b617082fc9253060c203492592b609e413d80131243006c41f491f84ea09e440a80ae92371de43c187b715ee198411348ff920a09ec009890504f209ec00d884c805f132401748e5814a28aa00fc86d003d231e43388fe910b21d4472483b90762212453c871118d217e42388a6909b212c426483f90be249241bc863106d20d64358834906720fc419483190d220c2415c879105520864218820903b215440e4919887a2a7a206c85b0819203642c880c8fc301143f0437980aa0de21b6c84f06d921460298918877710f41dd43b7887a0eda1dcc43d0771205642d8814876710d41d943b1886a0ec21d7c435075d0ece1b883b287630dc41d843af86e20eba206c8510819007600e840c8027004c206401b8036103200fc935003d23fe496801e91cb24f400f4885910a007a463c939003d229e472801e909b23fc00f48379252007a41ac933003d20ce453801e906324c400f482b9282007a410c8c7003d207648d801e902b248400f480d923e007a3f0c84d003d101e203801e86f30de400f436d86da007a1fec3fd003d0dde1bb801e8fbf1f843ef47db8fc21f6a3e9c7e10fa51f0e3f087c28f6b1f843da47a98fc21ea23cac7e10f290fe640e83f88137207404d400b903a002a3c2c82b0f091fa641587e888f720c423d4809906220823dfc8310f7d1ee641887b88f4b20c43d247ed90621fb2403c83514ed16de41a85b6900b20d440647e5906a1f923cbc8330f2d1fee41988148e4f20dc393447b900a11ea3cfc80908f51e6e403847a87f31fec1fc409b8f3e026a3cbc79701351e263cd809a80171e2400547858f0a002a557cb6516e12a6e0248b18805f00bc55745db8872176a530c441153528ae0558a60944728ac51149f1808e27c252cc62d14b12c8e3088b7480d7134c0354acf8ce62b3a55bc75f156d2a9e2fd8aa6953f0de454f4209819a0822120c04b048104a602481288487012c121447b86e611ea352c4390d4911562198454871b0dbc1c646a388721a8a353c4390d4d156621b85588aaf10dc2ab438f86de0e3a1c5c36f07150186023806080bf011c02f43b3809a0eca1d8c04d07610ebe02683ae88a710cc229412d809204b2095c04902552c7e30b8b44957f10ec5cb4aa386b21d7254ac76d163d29be21f8abe87470ddc1d14077809e01da235c43b08d511a621d846888db10ec236414580a205120a1c0510285246615a89188d73110435c425180a609422b8c43f0ae10e861bb83a0874b0ddc1d243a786ee0e9a35dc4410d751af622086bc8ae710fc2b9456f887e15ba1ddc37907750ede1bc83b68d7f110435f43b986f20ee252fc43f152928060288a0094bb1a5c5474a3b88de04842514a27876a2c8a4fac7a70f3b1e7404d49e980162a8c3d149cb8d1e1d723eec7dd069d1fd630885ea8efb092c16045b78efa002a2a1c06504c50c7e1c083ce85171a5c3a341f58a8e1d720ccc5090e61057e4fa81f50332057c425890501962a0a144c0cb144d07d64fa81f5120a04f44258199051206a40bc82d714b907d60cc82b102be212c48283570a81066619c88a303ea057c4258905033214244858205150506660af819911020ce4451828b173e07d4425890511fe08b410e87f513d20a5413c832302fa05ec0c9840d003e109402180c515050a2e0fa81c70332220419c88a302be212c482835906aa245c05789d70e3a030c4858509045a08745c841f58332212c48288ff027a11f419c88a305162e7c2a181f501120a34206817d063d150e3fa89e913950a2e0cc815f1096241409e847d06aa0d5c057807d0b6e07d60d681a9007a05ec087419993ea057c425890511fe04f4541807d0e222d44594415f93ea2384387815f0636220409e847d03ea28ec144819903ae2414425828901f228c410e82d912220a2c14d827513ae242c2848b210b0a123c37a844b06f6150c4808ba112190a2e065884b120a0a2c52f83248333212c48288ff035a06a40bc817d02f6043c01e803f03320a6c13a827b015e1034067842e8333212c482828b05ae066251dc88101f2212c48288ff027a11f4518821d0fea19244f48295139609d44eb890b0a121fcc59049cb939606b40d4829502fa05ec321810f081a00c421080d08feb0a5c14e82790106007c3d9c17b0645))) (q (q (ReplayFast.packedGroup 6 0x1a3c2f74d6392120b244684d618a9a297434b82391965357e48682c911a93576381890c9ab7245c3b189109ab31db44884d57983a1e646aac5510e91354e2d485f90b89354632a8ac69a9f1c144464d4d888210fc3aa4d4b8b5217e42f04d498c5e351e03a826c9a8b0dcc1b7848c9a8701cc1364d4196e21b1c31f4d3f8396051269ec5ed07b617d25dcc10709a612525bec55d0eb1019e1da859b163a12bc2f88bb900a2110415e85630b1a100405783eb07c6019c1d4465d9212197448a40c784ca031c13444ab8c3609344fd83090bda0afc5be8055061a0744057870109560b5c5a6826504d600cc0398379027e0eda255cc8511460ca444f43dd80aa0c3425583dd140a09a4135800f00320b5c11b4c858672321269dc23304560de42f84d39935a255c572898887bb0f741db4b53915a2d4a69bc3ad0a9a177c3798744957b070c55e4d3592e219ec3358b508be718741da85f29a671bd461384f884370adc15d821a9a6310f421f84b89a5f037c27c4d2d96361cc2695c48b1a531be42e14d278b8230ac238848a9a4b1bec2e2479b95ee1e6c691c7230dfd3486225857e989716ac6254d1f827212fc25a4d1d8c92346e27d87388a0314042a5857e9a331de43f1838a947b0c4c51e4d17862604d40b74d158626274a689c6ad0bd934460b881c502d9343e189824d04d605c40b681c505a9343615382a30bc1342e12683131599342630b8b3c94731d7c51c4d078ed62902682c21f0f05340e3548b1c9a031aa42f64ab38bee2aca67fc2d915a933f625e84ae8857069c0d2842b011533ee05c80bb0da533e6013838e99ef15843b3875499eb1ab43aa81d50ead33ce05d80b70b0533c631686ee99df01cc1f34ced875a129a675c1d10eb133a6284858099cf1bf42524ce5875a2d82671c5f119c308e45c14cdf8caa066266ec54f0a922822635c54718d5336e30d89fa99b332fc2e14cd7927a1bfa66ac62b0e35334e138863e99a3154c5ee4ccf868e0d245044ccd8d361a4c5044ccb806200f41344cc98caa2bca663c0d50251331630083ad07a1330e2fc8697160d29762fc8a5c96131a5c5844cc187621f9a65fc6f30e6132f61bd85c299771ab42fa4cb98af61b4265bc28b0de6177a65ac6c716e21c8c3a34bb186d61d2c53181e103e61a6c349872514122ec45b8841b0afd32ce184833f0e9532c61dd84c7077132be225858299471c8c6514cad88de1282655ca8d05f532a61a38ca7858a0daa5efc64b17bd329634b828b0e961c8c5d14ca38e4a2822650c1150961327e02b8c9d8586098a64dc6f90bbd3266392874496e311445b84c9782422c4437e84a285671bc437382b30d7d32561d584a6992715342bf41138dea31a2086c10d001e044a3ecc7d9067932464e48a9a991f079c0a64c6b98d61d52646cbe515920bfc17d878503761e9c0954c8b82de05b4100811099130aec15e8756856b115c2174219856a0862643c22505e109fe3d987cf1109086610c827e85ab0b7416a4c8586562452641c2e1068a0bf2640c4c316e531fe090814c98fb0ebc63dc7ed15ed31e632b864b13c131de0a68b550b0131d623083ec98e71bdc3a3427d84fa086a638c11f02362792637c2e705d216da5bfc2db08be2dfa636c3450e9131ae34785de98d315343a24bcb89422f2c3a24c67891e2f5c1be8a0898cb170c37c848698c703e42444c6188a207bc5284c5f8c721bfa34cc6d30d9a1144223869898bb03945104c5b88e6122a62cc1b1037a160262bc4730dfd31562d585c298a71a742ef4c518df2178a627c6ab0ea9313611c830898972bdc2d68782989320f44528a08904b2bdc3f68a090aaa0eba332c66507f30fe44124c4788e2121a622c69f0e8d310e16186cc8ff31a4c3a345178ff2145a620c65b0e6130fe21984370afd30f61b9836f090d30ee5648844987310cc21c86ca90a703944294c378d22177a61ac083008530ce044842e9863020c4424be397b22f8c617c657100d30b60758117029930ae32b864b0b821ff43c5847301d6122a3ffc6cd0da60aac3ff8452985325d400e801300362212613c5470e9124864ad892097371a045cd4c25972219ec4884c238cfa1a1c61046818cea1a04610c96d003a004c00d801e9737269c4b3867b003a004c5cd4c0b8cfa302a60fc8d90cea235260ec34d06961e6260dc1bb029930660f4858497631b4c5d884510f31305e5f784891803300c6004c1589fa1602609c049008e0542608c7610ebe2672607c43308721b42606c4130822123a605c683134d30262e086cc8fb3002c3ec4c07886610dc2c14c05888e141c2bf4c038912105c2454c018f0e204428c4bff97de1e5c3ce880b1036155c2378a210912105c28c4bfd831e12225fdc37306de122a5fcc9170ebe24425fbc70713592fd62db8bf3902e155a5f8c1dd037a05325f7c47109d612225f6c54d025913c623884fd0a9613c25f5c46f08e627a64f4812c97d306cc0da874883f31eb40fc4be7887210dc3a24be586e60dd437f4bb18da61b342238bb097c72f642e58387100d2f861bd804297bf195c57b4bd197a211525eec6970e892f6e2c186c70e952f6632585ab0b892f5e23884fd09112f56368857b0e952f4e349864b0d992f463d48802979f015c0a94921802624825c8c90517212d4e0098b52979b0124023814e9797) (ReplayFast.packedGroup 6 0x100c20283fb10b6247e1958b5290b7385c14b8279053a1534041881502f61ecc19f8a630e961bd439187250946045442d888b01fe038a42dc91d10ae10c40f8811f06d616042c182a70826030450440a39c2e216c21e84030156028c202843f07f6366c1958b531c520a5c48f829c9c530b644b6491f8106247a713c77b0f960b3a712c2d90dd9388e0f987a09ba708bc6e94e21845e00dc14e4e1f87022b8c1778a2e9c3b12742f14e1b897e12ba70cc3810b952aae55583209c2f25b470984030d0238141574e1581aa0bfa709c9051c230ca44664e0f8e0225d2706c2e1068a0bea6a6c75f1a99382e39d83629c1310fc220875c9c0f0ba408c82fe9c0b0cb44824e038e0e259a35ec2bf0d7938067008d5311a538066a988d11a6e232216fc703135508ae115862505bd37fe6c78da1015d10ae10d8017002202bc0bc842a8c33186458e4dfd961a19fc14c4dfb827a241a6fccb550e9137de61e80ef0b6d37d63bc878e97ab2f541b54cdd865a2382536ccdd1a31086e10d87ce8a830a6414a8649043a171210dc01704360ac453681cd0a8137c66f8836a9be70b845884df183e2293210dc279002e08a45a78327043607340574def9216244448089171a6e243a6f6c6870ce600726f5c4cb09ba0eda6f4c9170eca242a045c1a70356030c0454de7801a005c40e4de59a4a0bc2693c0f9190e349c17840eb81d62e5a6f1c6c30d3616142bf81ef17453786392854b0e8a1b0c2bf4ddf9b26177a6eec33f0f61376e3048dd9870234aa6ebc17d0351375633587389ba7020c14e4dd18e920ab43a24dcf813620b26e4c21d09f608b26e2c275052936ee0be83229697190c1904aad95aa117c14346778cee19a461447ad8f2a1fc22b4c7ad03ed0a4e3a38693182d0a461148b4a851f18ac38d8315155a1c6c149891510ea25d418c8a01190a0ca445e88dd06460c9c16c81d1056e1bc43778569028602bc14782910d5a03740d28851018a099a556caad1b8a2372556c2d90e360a4c43a89751b7612bc5568569039607441914aad8eb21d540e886ad0d622ab41dc4dbb852636ec2b38dc9055e117c37486ab185136ee0e9871b0ad30c6418a8a01064636ec1934293852618a438d84b3062a15a423084651b8a237416c8dc91b9b297c1918dcb864e07546dd4dc990ea25d42b68567015e0abc35886e89b8b0ca448a4569852618a42cd8915096615a419488dc8ad30b6437886ef0cda0abc27b85670d7e0afc1914293896a0ee425982930ac6156c309887512ea2c7c16a8915015e0ca423388dd0de20abe33f866d18510a4e309871b0e0a261c64288bd10ea25d46e280e501f2226c18b891506522374534856905260abc33f8c2909e6371e0be81aa8ad31ab43578a5f0ad20c8c0ea8570855f184c2f686e905260abc5378b0d039e06926e2cc85117a0c5458f891511f20ca417088dd05e2087467f8569185229a613d866d0d52191a2b4c17d0ace15a45344dc389b60c646d84da982fa13e2499cbe5126532d62198cb48fff012c3ff4c1797f6305a412c37110490e7e1cd839e9b270dc46d44beb86e62faa6a2c05300aa17ba499c43712652ec62a68bb080cf13040334d4188663502633cd4518cd1ffe60787fe97ff10dc5ff4699981e1a6260bc437182d209621b8824999318046644d0f8c2e343a1cfc03b073d33761b78d92888b10dc2224ccd887233325b8c43316e131c621b8cdc953f01246384a7b886e29ea3f0c7e1153d2e8e21b8ba29ae708cc6b94da9886e36a268cc36f1a3133463928cd097d701245f54c4991563122597cd83165d34ee3088d3a961317e45844cff8cfe33fa2a1c2d70a852bce2fe8af29aeb189c6ba44ab862a12aa6a4c3191a91340e3098b3c89e31c942784ba18d022e82472c09f11c9308e30a8d028d0319cc611466f8cde1a0260fcc0b183d2d964668b6496a325c45a84cb180aa32c248cc05512310eee02a83ba877301541dc4dc1835a069c041817b105536be4bc80131b5d36fe1968bf7138136f626c8c74986f11c4239878b0fe21ff41d78c369b770adc1b1457389e615ca6dcc32911bd36de13d8326841301d40b883eb041205b26dac44b0c020f226d9c44b079136c6315876d0e350e161c282250b8d36be4bc801d003620aa6a0c6c91a8135e63398738850f01ec007804100660a1c147832301a210bc0cb81849937326c2524d738c4e0e646bc8d730b9d36b607c8b269b571c244de4543845e150a65ec64919790f6e25c83db0965287e126861d143d36a62a6854b18f9369e30e85ec9b4b18442f84da389f62b8a693c21f1a4d28166c18a04876f01541db4da184920d541844d9f8a761ce26a9c2210cb2354a69bc6010d2e34da613cc270971367638e87469b3704fc25c4bb78bfa16a45db4d99889a07cc2c24d97889a160a6cac17b03552c3e2fe85a9161d364e1bf838513c136462a68a630dea12826c7c30d03a20c226c6c1d50971362e44d832d1101362638e87449b0f04545b044a9967a1ab41db84a90ea936163a984b89b070144029830c85bf099406382de9b030b5c0328d7f845e09b26bec46507cd35ee38088f89af301b41cc83e69a7f038469f4d77868e1a843a34d7580da08cc1364d73884211b26b8c3a9084a1bc26b7c1eb1adb142c2c04d6b8e3a0a2a6b4c0bb13e1359e21283a89acb)) (q (ReplayFast.packedGroup 6 0x2d4271cc709122938be1268e1092a338bc4d3860912a138de30e85f09c6b1c244d04e33882e0f22718c359062138be3058605129910c623e8431087538b638489b29c5709240574e118c2e344a707c1a703560714061820a96e70ed45b94e098026006c00e88369c0b006c009801d118d380e22a857e9bff006c00e83769bfb006c00e80131069257e29b895e99ef1ab467b4ded8d5a18543734db1803a2072612c9110cd630926d5c7630e35343e18a8db08c33014402a84b480cf0ed430c84af0e9a019c3b94cdd876a166c2f884af03a6050c12b800f144532464be8533115d32364d18533117d31f60dd815098f309fc6c08978983f08e419f830697df1c1c4c34b6f8ade1d62051c0a31bfd10ae051842a96b7028c6fe4b2f814637b210dc0a304352af60518abc961b028c68742d581460b52009c0a30025006e051801a9457028c5154671814619c200ec0a300390a2605182889597028c5b749e78146279a545c0a316b52a0e0518b0c948b028c597478181461e024f9c0a3151527ae05189f293af028c522497981462a0a057c0a3015d25d605189d692e326cc4b4c32d121d259e66e88f892c709d41b14685949627ac48a439d8d0a0e724afc10b073612521cec235073a173a4adcc85117a251619688a2923b2cdc4e049059a762b2a01ac22f04ce00d4018849491d70324067826a915b0ce419b88a31186149429b8a691721222e2908da890af0eac1e7476d937a26842618994851f1db41474815851e26e2291c40b0a4610ea2ddcc1f11ba19e44dc45358e721c043ba44419366237453489b8887f1c1c4bf443d8b02104c2c1443b930e22f429b8525185110c629c85230a6a2d4a149c32d1b55028e05189711c0a383a051ce0512ea1c244ad8905087a10fc149895f01460cfc7048979068a23ac56d888b01f20d9c2dd814c814738144ba8e030526256c051891d10ae10c4302843b0882122c37e86f908e211cc1788c870b86087c63c444192b60a4c21d80a30c0a257c482891d086210fc2208381070e0e244a2881505d616e410f85c1115a1bfc4b3896912c623ac55189790e461c9463e8cc292c7028c48e843d086210fc17e811509621324260888b12c62a846484967888217cc11c824d170623aa456c94512be028c48e8857086210fc2208c3712d217cc53e8239049a045418088ea902b256c1c483870146181448e8857086210fc2208a3105e22f6447586f7127a2a8c57b897917de1d2221dc95f087a10ec07c80fd01de0bbc176888b102a0dec1c08945099201d41f248158146181421e8441145e171c4b486f30b5a17d411c824d191a23aa149ce0512b6028c4ba891d10ae10c42378815052603f407788ad090e13ec38389670c0a0bbc5ec85c70b961bcc2d6864908361e2c3c1873915ee2ecc27589630e921d844bc48ad85260dec07d88ad01f2222c07e80e5014610f421d843f08820bb470888eb154625e471589670702251403a83e707ca187426c89691552258a715ce050e0e25d2708c9051c0a25d470182fd024e04541bd80a3123a215c21e843108760e044a2807507ce29ac30e896312d22a940f988cd85960daa149c46f1c0a24144ba80a3123a215c21e8431087610fc22084891806122c1bd832b0e0e259c3028381071225141498979154623ac1708a3105fa2c442dc821f0b82049c092888b0dfe1e1403a84ed10220f9c28c861d15422a944b4429388de300c24480a31c0a23343a48a630525233670280a3123a10c43918725100e1e1c3f588110a322aa41d88d90902b256c23784971c0a24144ba833f1c56122c7088329119a1f3c38389671c5a20543d9832b115938b6237848b07022514051860512c60dec21e8431087610fc220802100da0f9c1f2861d09b225a4445836706ca2cb40a681bb024223ac5518979068e1a5c4f880bb0da1384619f870f0aea0cac4568e111c0a1ecc1bd895b12ea10f421d87cf0e0e20544b38083045e0e044a2806d07ca010c08284e09c570cfc2378e05120a25d4051891d10ae10c407280f901f603f4077888b115a1ecc19482ef119a1f3c40a8069010608bc021837b090e13ec0d687070406259c4b1860517b2171c5d985ad0f1530662288c189c4b03ec244430f84720c3a70bca010645384e01289f09a9b1e2c3f84d318a122b1a03bc07704c52ff605b83d292db0eb4250491f810606aa0c6c191031a160242dc54d15251b8e0c68bfc880b020c08281ac88071bd45ee43fb8b5a0852056c115094d028e0518e1712da10ec22086eb05b2384a051c9051c0a25d40518e1712da1dac201840507f6247c055c5330e71028e709896d1c2e10ec2208e2507f6100c202890512da38144ba832b16a6384c0518e17015a02ac371875f06c61ecc3e78dd31029028e4ba80a312c634c438481150272256c44585cd81f22baa051c0a312da258c6a6897905e6257c2a685cd0b0207c442d45cd92da35344bc854d043a17dc2e6870912ce256c549811517a20cfc714c31104b20c2a5e8c54d14c62a3437982f1090a171a42dc96312be15342c081f303c2216c37a83670e91216e2bf84a3043a1734384896712b62c545e88af4814725b44b18d4d12f20bcc70b80a312be153442d86e30e721c1c38484fb12ce256c2c0857f15ea2bfc2378a9318c607cc0f08bd187020e1c5e88cc690b7) (q (ReplayFast.packedGroup 6 0x28325cac1051b19283623e84df057604e456d8a0d067e075c74f87b11dda1602506c1390626295c56d830d06ae360c057833f048a01bc3d881671d56256a15dcb9505760454667885b1419333e5ca82bb00a204c409a8129099204545ea81590bc92f5642d898e8bcb3af4667854d086e01d41de83131b4202bc0588d7d13221a5c2ff8bd5067e2f1c18487ed04720ebc2f24bd58d2e1534189828b17aa366c1618d630472098c53b822f106d333e1898ccf1c5736840574ccf81623b7475e8a9312ba35f44c8869717ba30143a587230e4a333a6bec0750c5a0b544a0821704da00e441b42bb972a01d423e82bb141a153475288bb06260c3475682451ce10aee09482ba97a306847158306857713241dd80750626360c185830d067e091415d8bd11da23bcc2a68e6502ce03946b78357015e2aa451088b906f618b46be4e6586160cfc2a681d7148a1604058850b1c4f153445288ab15521d243a5836b087a0ca439187250d42389a5e8c30b061a0aec19f8d8309923ab40b380e501fe041441b883508de0d5c057870710622aa424485fb17a2088400f8e6510412e5623e81291de20c4c5ca80e509be04e4185833f07723bd461384890916142c1c08ef98e0e22d2613c6f5184d2e560948ef108fa137c09c83b9172a22ec5898d6e9def1d1c6bb869d1745366e379873d0bc12e56189847d09be04e4185830d048a04a41dc8d9b1b063bc4766806902ce075c522828901863bcc5ca8ef5865622a2779c32b116d2e56779850b0e0e22d41948381145e2bcc5ca889e9de72c4c2c04ef188fa137c09c83b906263bc4203c0ff020a360c185830d048a101c25c83570ae13bc623e84df0772363609c83131b060c2c1868ead0576059c0378d8d015d3bbe2c086e31dc93bb628588bc9dd719e4541829c9dd30cac38088ba9dcf1c2426f4ee59ba216042bf8be91dc702fc5cc4ee194be069a76fc3670b013b761b88373124e15342504edb83f6069276cc0b70ad13b5e29d8dae9dab22dc1d688a89da7012402684a69da30cac4584e5f809e397a5c0c01502f62e040574ecf90423adc5b24ecd865620ca765c32b113d3b2629381a69d8f0afc48c4d0b932a216c4c34cb38a162d9a5bbc9090a9a0a461268b76825304a448589171966342c484854d062609341868309022a0cfc14884d31526241a148c90912161c3c26f870917162452094ce9b196604a43878867062609341948e351a16234c26f830d052225e430e81311b02231a094c1291d370c4c126832b0652227c18682911b06028c098854310652dde57086f516ee0c32570c24d15c2298a094c313049a0ca4094887911be0c3414889790262150c41541299a1632cc38781290652342c76384d30e123a6a763c313049a137c4678291061a01d430e8131147a08bc41f41298626093438785d105e6051c23e84df077a01d430e812904d60b4416b85f100aa363c0574d9783d2365a409c813105e146c1fb86a29c6b0cb471a4ec58b0210f427e88069d8715346564baf886a2eba760c6870a693afe1b88d91124d3af6024804d16c2218275dc54d14c6364457a857f0e461c941d8841118f504a619488d1118a232c2a6846f152612841d887eb0fe21fb43d48ebb0b0210f427e88070e4631a4531863906921bfc17281289d7711bc0f08367198e298c5eb8c030e462bda751c083107d3a6e0c385d11c8e292c1968329097e041c751821b12aa2654442854d01063aec38881ad02b23a6a75dc4fb087634842204eb9820e3a9a75bc53b010a06b2503c381140e2b8a740c1e10b01399e12686170be132ce189824d159a3a044cf8e81132626fc2a68313049a399c6594eb592923ac44544eb3931a22d4758c54d1add3abe6c189789d5b056474e4eab81fe04144424ea981fe041441b4ea781fe041441f4ea59ade2612751c13114f13a860d680430a760e82127c24f06aa0c4274fc1631d3b08045224e9b82c629126cdc13f01c6297c6cd4033806601041f34e99826629e274bc3cf1522017a74ac70711e51eb61e483d307661eb402f4e4b973e1ecc5c783231c9620ea749c68705393a4629d807f035939e6009801d1cf13a3e3438e089d1b0414031820102d12d661898b589d1711945a04e898e122612743c06902e13a162b3875c9d07108c29e4e819bd6336a09bc137015d277e30b89de9cff236c33f866d16a139f6099816c9cf701a40828c349cf3006c41d4e7799ba1c6a73ac201015d39ce009801b003a20c258cc27b163139c60b38e6f820a03fc4534e6d97c61e624e9c2d513a539ae189830c9cc30c4c7304e698d6e2462733c68f1231399616d860f8402183a731c6e7019f033c374478d8f1a07da730cd8315962a2a521c245148508ce1198079008539760388e5c9cbf01c40574e5d840205c25abc31316ad2e4e0348b9302da0a2401e82629cb7186c31783b89cb3093430d831519b62ce458f8055076e363c52c80ae9acb08e41d58d649caf03fc4264b7389822dca48cc5f5123217b272aca89015d394e35985f49ca31a1c6d48b509c9f11746144e4d8f662e3c19188351c9725e40be822f05ae2c0c0094e49802a003400b8875065a2132723c9071c8b0cb44c34e438a4e14ec5de4e418e0e243271fcb9f043625e43d9832305ae229c0be822f16a21a1c4f64e3d8a4e14ec5a84e3b8d0e) (ReplayFast.packedGroup 6 0xf861f08a43809e05b24d2c9a50c4e0fa4521839910693ace3018eb29d5b2a4c7564cc58c5a331276dc2171459389e768854d1de60cac4578a93022a05bc522830b03ae02c419f8e269d9b151c6b74eb59de616a42fd85e28bcb0c4c03a8d75131e25ec6d08a81015e08042f2816e960b263c58288d09d670eb42a680ac9bdf08741108a8105aa236c057867d13d92bf6768832b15f9179608a85e49b6b0c4c09c82bb15e228d408283789aeb04c407f816c982b305446b4afd915e3b5476140ad815a2bf267cc3b91bde2bc44844cc588ca0faa60ac8d1119234dc46c4b9d8376128a56cc0b112f129660bc8eda87c305b40b58a57018a02ba15dc13902da05ac0628a44846703042c1415b8fe20eba0abc54b182904a609482bb122e26d41f0899702b60c4c48b832b117e055c26e8957075a13544c48d8704651896312862b135a26ec1c08db484670c4c51a88791de22b640348d751055056e15d8917134604a41f08997046629644df89b51312134c4ab83ad0fce180c43c8313022a04c409a815b094e129464d854f0df2178c11c8b9d1d6620ac1948b9511bd2e764da8957075a26fc301887912ee24fc43b826304d20b0c16a89bb0c62112c34c8db50d2216cc6628419173a33e2759c22f1b71296652c8c35865622fa52cc98910f22962119c2bb122e04a41f083bb136a0c4c23e832b09be22fc119815782ae041407f8a3510552e5611482630e2f0b44203c2d7015d08ce48b8075080e04c41198305905629dc6dc4233826a01d443c8313046626b438b80331376354c46f8d81045e02bc1248268806704d403a831305aa09ac13683050066119454547178c5a0f7c4dd8d5311be08bc61a440790f20c4c0b38a571b190f8626483b902720c4c19588bf080e04e41f042bb86260aec38b81291336242c7598a351dce0aec38b81291336242c7598b95060d3ace265898b09ba252c1d684d51b0e25f2758c6250c562664584899c972b1c5c43383131de22e546bac30d049235d25cac313146a1c5c463806915b11c5e15d84d509960c4c38b8157146a2e5448489071ce232cc4514e35820a03fc41a4b9589aa1c3c5ca8e351ce303947538aff0e0214247554b9589961c3c7548e348e2f0aec26a84cb172a045438b890910b6241a732c62b1cca153475a8d6f1a6e22e238bc2bb02521c5c38089708e2f2e5408a82bb09aa137438b854d1ce23ab667689469ce315347564e01871a121a560c32911b11c5e0ad81350262014426e84cb06261c5c1158ad7106e0c4c5458d8111a20cc4380899484570144182826b05620b5405782d7132208ac5608836972b0aec26a84dd099604a45ca890f1212240448383ad1d852e5615d8b951c021c3c71a4e65928e34dc4c14e359dd2256a700c313061a092400a8ef11aeb02bc0bbc17701c52e5618982bb146a135426583e11aea01a45ca4d75906e20fc7588832972b0c4c0b383e1057628d46c1830b148a0a240618b949ae73acc4bf4b959d9a135426e8b95008609b4312862b0742108c212829d0a6a292a5cac22f0e02292a56cc3131ce126464c68e0113212896124826287c30c4c7788a5715b20d5c6c180ae85770aec4858129144a04e4098815902b62e5418383e1121508ce1cc82331ae60b546ba43e190ce0c4c19488d314ee25e403e82d7118e03441f08d80972b242c71a84de944b28945ca8e651dcf0c1c554c1051551399653b8e258652234a5cac86706262e5403a816714ae0c1c6c6cef11dcd2e5626f8b95060d307e2db87bd04812e564338a58944b0c4c2648a35077228941838b95155303fc4634a259b1a0c1e19588b2857704a415d83070a8e1534484813909920ee425c4307857604a44878307022a04e44848a25120e134c6768900944b2a4c48443078576244c094890f06260c1c4518a2512122aa448384d31202180c1d68afd89421bd437c8749183e178a554ccb31211289625f8afd120d0c1e15d884b060e29644834307857604a4487831308fa2bf448484df00ea183c19f8a29060e09244258eed109a03fc732460f80ea212c189874b15521ec43478911122a295c3168eed14ce0b54057860f144a119433a86ea95fb0c4c57e8e249ddb01a40828e649dcf07ec0574e25825213241dc8c271dce228c2858e249dcf0c4c6c18a5715b60d5c0578a351de22e5472b4a598626041c7788a5715b225061ab80ae85770aec09489411dce296408a81391dda25c475284a7075a3bd619689549dcf134c7234a5992820aec09483b914b2137c7738eed8a9a3a92773c95b0626041c7788a5715b20cfc1ab80af0f6221d252cceed1df9250615d83130252296408a8051027204c409a815902b63b9c269897b1302153425186f50e922f7419f89830c5a0b541368217107e2a2c01c894094b30aec0948ef50992134c4bd89811df60c4c52b8a67141e3bc475382451452296419f8aa913053bfe38489809deb0aec77a8efd1dcd389e1958e2711613bf625f8efb865622ba77ac12907720aec7768ee69de301bc10081669ddb0c4c25f8a351d4e3632667c32d1379283619689b285770aec50684c91d3e3a942a68ccf1d5b04545494ea5865a265274fc32b1ceb0cb445e4e719d3e059a667c075199d39960b38d7d83f639d2667c313146a3ab40b38b13865a3aaa506c47d02520ee426f81391626))))) (q (q (q (ReplayFast.packedGroup 6 0x3a82182cc6d151a1d2c3918c3b08722dd215dc083035a069402184f51d050a4661e85b718de11cc17e80d5091108ae46a83811191082637f873f0bc1066e2ee874a82530e0451740ad862604e468f82bb146a0f82019c033015a0406384891c815b00cc094898902020a444da8703135a02b402b807512ae0ee418f8af1132d02b609480331312040414883170e0621e411583bb0336255c5748b251672288c05680411a91066e019898902520404148822b132e268c4da83170e0626b41d68bb7043a088446f83cf0c4a2ce2080c0331346245c43c8129065622fc104824d129e265c080807512ae0edc6d289ad07022bd4284819b13810406019812910f208244a78997122e268c19588bf0626040428489c10252066a104c033122e268c4df832b117e0c4c43c897710ee04a41798147136a36d44cb846f0412015c03a89570c060eb42508b6107a2153c08a8577089a12240728cc702d61e9c6c6829f0f3908260198129122e0cac45f83131aea0824082830484130c4c0b882011b7221e44bc410188de2bd424480e506f605b40b8811503ae12942c283ab077e110c1f28956815b0c4c16a82dd026a291468b4033825202b438182910066243c4868705120e040402b807507722404578831f1211040614883130e0608ac1dd82090522241c1898703121a243c67c8901176e087411083cf118500ce09480ad05221c0c0198999133604044c5860f00ae01d44a5831f0e0a25f218fc3ad0bfa0c7a307c129015a0a440198705052204041dd83130e0625f430782091295183e148810113160c4c381899913362edc10e822111a60f3c7588b38879f18ac51f410195e20404115807507710a461898d83129e3962104ca550c5e2c9459c8a2307d601043728d48806700cc03783131b060a440378313061a0c2c1248940806702b43828033062602b4094870304560eec1e78a550c5e2c94104803f14450f3e18980ad02521c0c019822b1ae6183c59c83cf116225ec57289488c1f1da44ad43cf8a9a39944c08d6f116d08ae189870302722bc40b78e5b07722914259809f019603342b8826d16860ffc02083a8806702b4019806f0e0a04a46da8313015a360c1158291826a38aa115c313146a0a44522816a806702b438281291b6a0eec18980ad1b061c0c1e7822b0c5e00cc59c422b825202b41898d831b6a0f3c09a8d750e063684057820102e208ac1898e71048a2e5430783291829183e3158ee6845704d4189898f1d52091456b8b95045618ac4c843cf862605b451a82919ce23aa2056c129015a0f3c433894f142e242c74d824d10ce0c4c148860f026a2aa45ca8e24942f0934433831300d201bc1868131026a231c0578ec715ad183e43383131a222f421e7c0ad079e042630789a082030c4c09c82bb146a040408488c68c1f0cb448543cf815a0f3c459832b1215100e20184a2879f1c240948db5015a262c4cd890b06260f3c433832911a6086c4bc8aa91cb90f3e09480ad133e25f4237894b0c060eb425281150522015c1e783810e0e2662148c867062605b40b78aa9040207ec5148355015d02b618981290522285c489884b160a24544ad890f0e3a212c4248903062604a40a38db5077624242a6860f015a04c409a890115c2241c76d8bd495c3153438e846f0a123bba50bc291199e0a441898129142e360c4a783131d4a2d5c08a8ae0942f0a4474f8291142e0c4c0948d8316262ddc09a8c5d00de38aa62ecb77026a041c1898bd182e208047154b77820e0c4c0b58ef114892c4e752854d062625c40568ef500ea2c4c08a832d1a152c4e1898a35162605b250bc1291b6a256a1f0ca1702120de2148c31302520a44489884b07c22c164a78b7687c304a448783e10776242458288a3062615340568901109632cc4838bd1022a04c409a84a31db61bd45eacbdd12212f4603a8313146a05b450b810910992c16189854d015a2c14480460f86261534056890100ea05bc10081fb17a20cfc3074b0580ea2c1408a8a9317271c2448340ad8c060eb40564b05862635d451a816d15fb041442643e1862604a409c8af11b6a0ee4451807502de075c38484b3120e151c6b6429187c22bf41484ae18a9a128c37a8ae0947b09343088d3b14790a4609483131b06253c768854d06260a4257ec12907c2066e1898d83129e093448c8d8f06120afc057806f0402274c0b88a610d7614d4322819b064d253e126831302722bc457c8b59146a2e4c1bc43e1862604a438483e1129e22ec57e898502723b34259494f8e121c1c4d489b10626360c6da83bb132635844db8b0500ea18b44a780338066288a582c313130a35844db8d8312a62edc6d08dee87c31c1c384831302520f842f28b0515fb2bf403a8e26960b04e4578830d075608e475a45e5865622d21f0c7070e1204a46da85e50a9a0eec384831307c201d44a78115026a2a4c25186f51b42283c4c08bdd198a260a4a7ce9d02dd0f86582854d0e120c4c6458981129e2f541c08115150231741f04c8b8626360c3848ead022a0c2c1ab8355015e3bb41f0806f01fe322a582c54d0626360c383870912fe2a4c6d08115150228d477683e101fe20c22f2c98d12f60c4c6c185e51b4225245408381015e2c14037820104363aa40b84db586260aec07f8db49db701d431682d500d63b6a773c2d504d5) (ReplayFast.packedGroup 6 0x45451f8ebf06522f444688ed104362c4c38387ef1d5220dc62d8069045e020c27d8169159e06ac0eb817d06d6004c1618b0297a30d145928a290a9a2f6c3dd89c71d861d2c0f983ad05562f441824a3f998e320c08a80010066373425945db8e962c945d985db0fa628fc34b836b04660b3a2edc5070e962c945d985db147e2e5a62dc345164a38346418a29187a2dd462c812b15a21e9c11d879d150b07cc1b580c10b091fbe07e87ef1461215e07e8c868f770d142a6831f1d861d2c54685dd05f50006663803300021eec483885d124625646418e0d0656045411c88af04362c4c753883f00d208bc041870700862b3c42b84c9150a0e545ed892103ae189242bc22f00d2020c021800d10ae0c5a3ddc001198e00cc0a387bb1206212462d84df121201d42a68cb31d862a4c451898f024e0d2c4a584fb04362c4c426822f020a020c48f8043159e05f41ca8b9098b7244c42488fd12060a041708033028e125c264890113220874383890d0c120e04572821f044a228c5da800b0b6e2b443e0892d05fe0d2c60e8243089a2a4410d8b1315e60f4c2ee884d0c9202e404186d114360a725dac0ef18b52b463c587850b6e1e9c0958095011e31646ab872317652646489884911fa240c17880fd01de1c1c48686090702281c4c885c68f771eec26f83bd198e0d141708ac9000200cc75f8e0d164a08e43838bb514621fbc5688a859da22a1410d8ea8976b383411c8345164a3afc1de82e11592039407e8a8515a32f6c18f89c703e62a92542c0751da2086c5898837045e020c0218acf07be0e541348e0902c618923ddc4c90f76331c00080330e0e320c7068115047221c419588bb04362c4c4538069045e0414542485782c636341d082d116051eee2648497198e0004019832b1906383408a82390e0e215c3f787bb11522b4410d8b13020a20723ddc21d1c1a320c140814716621eec06980ef08e6122c1bd83810bca086c73d883096630bbc5fd47ef804208942f2821b162620c23ddc20f068a2c9451487ef001618243dd822690af0d145928e0d0472320c08a832b0992125c17082f101ca03f4077885715a12c9621c84370e952b46454821b1626379c40e8069045e2a1618b8163150a363242bc2390502051c42b85f70c1225442f282d904362c4c4188a7380d224be117826690af1fbc1b783750b8e24ba3f7c34514521fbc04a808f0aa2078462c8c6d195e0dac39182cf0fa62eca3f7c12b0f461e9c3d285b70fde08ec11e83b30f122a6459840018002241c215c329119d000666382e1028e0004194890311fa2124489842b09be24241de854d19663b0c5498127024a215c486822105e203f44c7834b1296141c27e8485189628bc2e483b10ca631ea4c7c54d17061d2c3d685dd14e5215e2a68a93024e32cc76188491206189c3d6834b0e7a252a3d6c54d17061d2c59285dd121d10ae489884911fa240c26489010e0e24341108609070228c470c85c7140e03f4077866309fa312a0cdc91311fa240c383890d044205961c0898e8003331c0a388c311b6231442088cb068a383411c819b092e13240b288c90e0e23541158609131e087410f82250002235c215861711b2112c56882cb0f5910ae13485f100ae215a000c49719060454706834505c217442d4823f07720004613848b0dfe03bc3918bb48337137c46883bd0a9a3b0c0cd831e82cb230c46d832b113e331c4658841118a05840b181651c1a08e46418345028e125c2648ae111921c1c46a822b0c12263c10e821f044a342c46b842b11b2112c3d68a9907a510ae3128b1f0c2e099c68082dd08563b3a685c497022a174411f83b9000212e427d8ee0931f18244c74cf9845e08a442f4cc780662384423832b19422284460821b1626217c117810501062b3c72181ad0e2207ec65a80ae82b305640b18d8d196b0b446e24ca186522382645c10712b531762a68d20982b37e44964be592761c745f24b5786422d5c1934c058e0e23525edc54d068a31b437b86f50e461c9417d89c709421d2c2c182ab0bba11265b886a30bb620bc22487a096ab0bf45aa87b087f310541fc4bd58732173a5e8c74b0e921a6c6028ca2972f2f6c1b54b9599461bfa5bbc46f08e604aa5bac0ef172d2d5e0e6818496871a1c2174b2597063b0c6b2874a962703fc0bd87b3064e09ec13a8291034a069c044852700352c160bd8db700352bf613a80ae8fa30eac650473d8a12253a14dc9150e3a0664324813d0d0a0a6c10d8afc8ccf030404d8cb50fa20b3a163c5a90bf6152c5178381070e1cf43a3828b1dee1a7433381f3058e0daa39ec7230e7a377a578ca2300820fa2574c2ab05f5247e082891e8ccf2a9c517838707f30fe43334ae181fe3a6256bc8a1117a22c41a28b8a947f07847114a298092012c1804a1782f2069a1d2c03b074926462d685ab1769263e51783e0929f1c1c48a494b8b023b8c2bf4949820a395a14dc21b10963a64426823501060a6c14e81ad035609d455e49419a9a0ec2148c1c706c500066cc8c590f321e2414887a5000204aa3b4c38715ea1b9620d85ca8c4b05f4764460f817e15a227ac6730036004c40e4233817a08ca1f0c3810b96281c2e3841b09fa1bcc2d585ad139e2bdc3a382ab0f7e090a18fc4971d7e3b0c531843507621c8c3928ebb0fd6141c40343178106)) (q (ReplayFast.packedGroup 6 0xf8407280fd110e1e7c0eb820b0b0202c42a682c7111e2f1c3a18a1f0fda1e0c44a83af0b5a17ec2ef479f970206b4041883a858f1534163888f143e22523b9c21b0a76149c5828e7910761b96339827b16d1197643e88d503e22cb42e6822d18c600942b8c21f17d5148e392854b0e910e561b9836f12462b7444143058e461d2215dc4170dc90426024885d0b9a20e2019c7250a963b7c3a44001800224743808001122e00cc1958109117d056603a83950085042648b832911be086c589882b045e020c56781371b5e14ec67f86870eea1ce2000c00102b2042214dc32d13410566384815885271a5c65b41598002056448583070002242c0198e2500ea2c4c10d8aa9118e08bc0418acf00860e54702817d0a4e06aa0acc0330002242c19583291166234c589821b1552231c034822f0e0e020c02183a1084a14ec67f8534800300cc0ac88e100020a6c149870512250a4e48a871d10962124481814719160c14291854d0672228c5c58ee5067e13ec28684ff092a0a4c1cb868504361ecc1bb4293922a2e2c1a6871d0a9a3744634849712020edc14982ba8a470c144848523067e245419c88a3066e230c4fb895f06460c840be88fe8a47242448a82e116a90c1648a84bf09a6242448083b70a9a2e2c6c482930d1e243c32e86170bd50aee487868f109223f4481837b0fea243430482bb089228245fe85828577182454b42938c060eb425384a105f231420cdc78b0f3d05660008705053600040198159000200cc14d829312ce11f4196832b12b61a14083821b1d3222140348083190604540b484b314be066c29181aa852712fc0acc967065a0a4c0ac899485371c24000419b839215c20acc54d068a0b845648ebf1c1a2c945ed89c71b221d2c0f983690bba0aac1828baf0c162ec2000c0011c8e00040cd89150a121c740a38159190a24242a6884912063b920acc001190a066c00081590066238415d83191146247c4808a5500ea18bc3b9868505b20f3c10b822f0536213248fc19b114600040ac803311c20aec381890d0d0a247c4fbcae11297086c426491f922a0c64034822f079e244425b8cc9121d0aee48a85090e3a21244818147099624242a68b8b1ba232141a6894a83370cac196800102b200cc0cd82bb068a0c6445e892d022a292c43a821b1d5605b40b580691b1a22143ddc27513ed0aee0198966853703fc73e419b8656132c56b87ef065a0d1426e84cb063221d44ca8955125a1a1408a821b1d560a6c0cd8167079e36344dc82d11a6e09b430d897083373aac034819a8537086c117819b94f222120acc00100660564489891506720a6a0acc15912ce066c1a28ebf17a23a920cdc96714960d144ad832d190621d457e811500d20414041822f1d1a066c15d4159990a0564489829b922a142438e88a31092240c0a381990d0a0cdc324821b1dca15344848ae1109a0a6c041822f121a0a7432a8a1a82b3259c73a8a4b0f762bf40068069020a020c1178159123d1eee26f83bd0f763a9248fce751496247c57ecae1043626461968884923f08bc15d47ef865a23e2000c701000112de30d8b38826f05f4293891e8003331c0008137120e1fbc1a2895912462174019892d17b604540f588af0652233c58984b68fdf25ec1a28c83065604544578ae1085612de10d883f1d4e0034034822f01063a340b4819b83ae07ec1b580af0586371209bc7ef1226331c170884911fa240c000814703360cfc1a6834b026e15342378cb315263b0c092894b096e141c27e873d1186243442b8221189628c437f84850e4628bc2e38af70c122eb209bc7ef198e00040cd834b069a0cfc170884911fa240c0a38137118612dc28580fb16ea28c450a8bd7091200b437a86f90e0e243410f83870b822b443c587830b6e0bfc3fe87c70f7a09c4121898f8d3a18fa25bc7cf1096228c3d98707109a041425b84fb123e1c440bc8afd064112de1178069114604140418043159e212448181471296151c25b839517221cae0be852709f112de1178069020a020c02189011a160e840eb8cff15f6244209bc3351212066c1a5834d12260b84425884911fa240c0a38707121a215c1108a31096e03bc242850709fa12045178c4b121e1bfc2e38ca30c12181405889011222166c58f8136896f0884484834b069a0b8442489031296151c3a1872b07c20bfc4808115096d1cae5ba890905c2212447e885704420f84480872b0f1616dc3f887bd075e1eb4121472b847a1cac48744b7896212dc1d5890f0f5b17ec58343e18c12281a0cdc84911fa240c0a38b83125a066c2a68cb31d86298c093874b131e1eb42ee8723055624042fb890f129618445d9890d0f860f841078242833724b408a8b83109223f448181471212066c4c88d4d0a1603ec5ba8a31142a00b45684d4d85c2212447e89030e521c1c486885715a203bc2398b75176a28c42dc86ff0e460cf43ed8bb293230b84107823d13223526487859b1201066e484892d022a2e0c170884911fa240c0a3819b0e0e2404486822110ae28c40778ad1047a166c48745db89fa1d2c15585da812b13f404a85510bb532ae1b58c5b0b092f461a2854d17a232aa69dccff1d8134462a88e809a1701a4117831698f70dac2c282a70ccd316e1518666947f2b44095823b13e91fbe6638345000200cc0a38c831c1a) (ReplayFast.packedGroup 6 0x54c4b9887312760ca46f88a990586042428383f9135621d44b9887312762a044bc807d13da3bac2dd8a61195232944d9824d1405042607c8bd703e2318c68886f50211025607c81f102a62bac518822d05e2141c04a40338066000444c8985133e0aec38389a901f221bc49b896f063e0d14170892d023228c442b821f0f16002c5d987c107ae1c8c17d87470d3a090a1ebc723068a311218fc033000222644c2899f057613ec28588bb0652236c43888f712f20f6c19f83d7043a0b5c18f89ed0a8e19f44db81f1172d176e03081171be90f6e43889791502086c3d98b9f06460c84453817d00261a1c29a8a8315590f5e019899f130a0aec28588bb10e20ca446d8001113207c447b897901621c1c4d480f910de24dc0a982f10dfa0f0c1c48adc87871bf417182e51b5a0b1e2db879100c10aee019898506560ca445d88db0e0e26a416382ba863f01f416b8acf13da38f472842c7844a087c0008899133e07c407c886f126e25bc5eb80eb18c62bfc2478ae30f0616dc37a899306f60e1c4a9879115ee18cc71e82c711ee0d144968749022a151c6d484b909662d441eb808916850b1e4388979016201840a942bb8066000444c822d1309042663d8746806700cc4be8001112203e449589610e520cac19488b311a604243838999057608741758225043e0b1c18d88f1068a38346418239060a07b454d82ab0e8e1d2c37a8723182d0c160a98c9f06d50b1e112821d09f603e4433892b12c225e44f980b105ae2b3c4f686490d0e19f4702899d09d205f430281a91a56075c23f8417063e054a15dc8b301f2219c432892b12c228c417888f10dee1bf44bc8c0315ba02c41c4893d101e2f1c28c84eb0e910426000889101f2219449580eb045a318c57f848f0dea11c4016810911e23834641811d18da083c5fa41098652234c19588b310ce21944958961000222444bc80b10e0e266410f878310322f1c3a48bf10aad025616383c2806700041ca8109065600cc43d88af115607c459685cd01f2055c04a85070e0e17941fc834505c23834518836b1532215c0b2c20f05462a6a04ac8af0b9a045407c81f1165a22ac688822d18c616142c08aff091e009437a80bb078e151c76888a913e229f46bb8ef280670ca41958001072a042401984fb012a223446781f1043610fc0b2831b11da0d141708e0d19060dac11c811505860aec0728b2a857729e441f80830a8606b4472820a82cb256427d872914ea2a0450780b105ae01f4182833f02ca103c21e82bb0a8e08746d48acf12410c1610d83230f660c840be883f124a08bc58141658a46059215dc417087a0aec517854d0c1226044bd8a1f128d059628d88110f0e1c8c3a487470aa21a7c3ce4095865202541a28e0d19062c940b281f1165a03e41b58a9914620a8c01282a1841e2a6a0b2cc83022a383411c8345164a0004179831b17a20b84383887d1126223c10d885702ca087410f8ad101a611cc5da883b0b720e0437f88870e4601b42ed82690a8e0f6a0b2c2e110ae2c9427e85071462059407280ef090a221c53c8c4b0b8e20ec2fb822f00da09a204ac70709fa141c19482a103e22cb42e680f9022a0fe446a821b07860bc410e8095067e23cc5cf832306160c440be8255160639ca04ac025180e2a6432e8551060a025232ec36b0586087446a865d01a6001c418822701061edc14e87971952302a32ec65d14c61d1c09682a713e91976283872319462ecc15387a917da1d2a1e1c6fd05c60b9456e80270b6e1de43d187e3071a0f1c1e185831d862f221fcc1f1180e03e42e68b2d058e215c178821f07f20d245f58add063e16e467987410dfd0fe607c82f1043e215c0f88c070b9a2cb454c831f0dea35545f5431f9b5a2b7403085b90f221bfc3918806858f1bf417182e51b5a2b741c485b70f221e8c030808f17da33ca150c4fb0e0e13f428383290e520004444887f10fa224c10d82c7067e0a8410e82eb05de089410f831f01a611cc5da883b0b7216fc2e0800d0dfe25e439180b105ae27b4403867d112e02543cc82c5199a1b3218fc88918961e0c57b87230e8e1bfc347869d0c6a11fc44a8ab31a550b1e10d8b9f06461ecc0be883b1cf208bc69d42a1911213f428382c705421bec42b8bb518950b1e444848507020bc444382c715190a862e38a2f0c120c7c44a8887143e223a019c32900020e540848d1100660a8417983451c1a320c542865d03e222345ba8bd10e0e0fe232ecd11187e32aa1fcc2e1187e224c42b8a3e8543000468882a110fe23b40f88b2d0b9a08b46318707004a2fac10f88f2854300040198d11187e0ca41ca81090e522a0432e888d119e07c453a85850b02283c221854705ae01f4383897f0ee636a41fc833f06d60a84333821d058a1a044f643f9950229d4507821b173e1ecc1908921107e1a1c14389ec854307c42c28d11187e31ec1b5874718b6199c37b86f30e460b1415082f107f2085407a80e90b92104453647738a76149c49089250ce60a6232ecd11065200045ba87070cba1dcc0f88b2d0b9a03e41168c630b0a009457f848f17d6303409683c7043e1e8c3f2838c8ee729d4000870716ea2a040198c3f0e52224c3b987f505de089410f8ae30912123c3c58783110e1be423785bf070e1fc44478af7075e287c62988948feb086c5ba8c3f162a))) (q (q (ReplayFast.packedGroup 6 0xf74595832d10ea226c4d984db0632292c4ad8b4d04063aac0b88069110a1eec0b54b2b87ba0cb444d84db0632354c46e8ad712b52bf630d8afd12aa0b843a3868f163a2c1e588899495fb0b8407c8973127621cc1c0860715d7349c69547d185c217e41ee85750a8e37cc3b6899505261f4417e464d83ba193256bc21b1d56080c0b8806915a3257c4424ab38036004c6d844f591922cbc27a4aad8a5e1a1c39c4a7d8d0e2ef2536c51f16a50a3e38785750eda0a3c4ca406380c6034251fc20513ad284e18e81a4891b16e424649f7834e06b40bd8083003d27d61b783750b85267e4ba81a892bf05ec40181a6923f36ec614481980fa275a401c5210a622c123fac115027233944ca41778a6206b209dc13b02ed1f9631682d51a8602ba3ecc4c5076e399a3b9c4d900ea1dcc0b68139077505ae4f5817102d601bc09780ae8faf34a424647d587761dca3e5cb59051205ba3dcc7111d5d1ede26c89eb02d605c409a8e5e8f53192455347738c5a284a1b8c37106ea177a39ec46f12d918061d686970c02334436886cd0bbe105422785af14111b3e38088988d3f01d43168dbc8cb71094021464d83da1e622e7c17b1c1e038a1eec73b08fa00ca1d1c02d091d0c7e01d83a2846b08d477542cf98022c6a0ccca1502a6009c22a4033800200cc440890b120e0b3c48a895b0d0a0cdc34f821d063e0cfc0cc8911143633fc6988649052e36ec47f419980660004440890b120e0b3c34f831f122a03e410e85090e3a212447e890303321924326865b0caa378c4868de1091e31841ee8af706f600b45048b3f0b9e0a941c685f70d9d0c7e48a833701f20c7c284871d11fa240c0cc874717ae123c31a85c10832199218fc509063d1a7e000890b11022454284822c8b771e845d188031c050f762a881b319d10b3e019890b120e00042dd891107ba0874167833f11021dcc28588a30f661cf448682211186286c33e87cf0d3e0a72344c2a90bc116ee01983dd059e241c360833f121616ec27d850b11461cf429a890d04420c8c5a588c302fa18fe3438b908b770004440890b01f2240c24780eb15fe00b448486891146079c0a681530b0a2bec2c081150376114448085470e861c1c53e89f1121a243c1548d4a87bb0b3c19f8033120e16ec48880011216220407c884b109223f4481822d0a16141c27e88a305e228c437b86fb0dfa238456e83dd0e7a0c841918a81121a09bc0be82d507120e04612893d12022bdc31686330ca62e4431f84570d1e1baa2ddc033120e16ec380890b09f61b04000888101f2244c3ba87390c921cf448686051bc916ee0198001120e08b444042cf8066241c16785bb0f522444485850b11460874394884b109223f400088810e7a243410f82250442230c19e867d012a1f544708783023224b23d4c00111021dce48580f9091e03ac016845503ce1dcc4514455891e16140a980bb181a0f1c22a80610f2a200a3b9c02d0d131ca442488fd030e1c1c34445bb8e0216ea34fc08310991a26486821f04421f62333c7d50679179629d8527172116ee019890b120e000444082cf063e13ec36087750e521ce432482eb1216142c2838001110203e44898bd711fa240c39e890d0442181419e8d2b0fae16e423f8d230f0d0c7e07c8bd7109223f4481848915fe1bd448487490e8e0a2c2a385510d361a4c48784490b0a07bc633831f1202053c08a8a7c859f00cc000888112160b3c48343dd8e52212447e833d0e0e1f54486838912790b3e07c884911fa08b41788a310dee1bf417182e5151a298c56e85510af22cb40a6802713d100ce2dd80331c8d0a6e6dd8920844f33cc0a8412d927a11ec37f40338b7600cc14d409592f20b6c4f64033806616ec04a832d137239244ad8685025a0cfc1a288f90c560c5463c412d8b76256c0198095025a07c43428329065a26e44b988731c920004167821d0bca259c1ee8df1044e19764ee82a31705089e07c82268bcb1a1407c8315179e0f3a167c32d096e23e44bc80b1059e03e46f882a718e60bc2167c0f9059e154454682f0896f03e451842cf865a25cc43987970f960b3c6f843dd823a24b2096c0011b1502562dd829b006616ec04a833f068a04b419688f9062a0c2c08a85cc825b000452640958b760a6c4ad8001006616ec6c5809512ce0cb417080f9125a047408c897310e624ec51887031356321c10f85b703e232a41138798812b00043608d8b0d0a3924381812d012a25c2096c3150e06093430d8cdb096e0f740514095865a25cc439893b03e203e4360812d12f20b5c2f2821d169e27b413d8689081e02522f2c28b0dee0bc22ddc70100650fe610d88671c0a2c141ed822f08110f6e10d88671c0a2c14567808308110f5e339827b052d0c7e01280f90912123c37a84710e8e1a6c666837d13e10aee2938dd6844f07c454c815284230a8c4ee4165870e123a096c0b112f20c546c141098a0e111c2c24095994e3292019c0331c8e00cc0008d8b065a256c34280f9134224ec439897303e22bac0a9809505d60094084834505f637c454c8164821307c407c8153065a24ec4398973012a00941758bd715d621d419488f902120d241a382bb0a0e0fe456c834706922f1c65187a50f72089c0038211025a11bc37f42bb804a03e42478585078e35a2084c32d11f2087407c8bd703e2) (ReplayFast.packedGroup 6 0x22242ba836b17a606c43c68895093e15a6048869b03ee1d1c36687af0e4a30ba24fc8891072183c50286d10d1e17b42fa861d07560f4444344058e760f74360874102d60cac450887f040614cc19488c11626086c2ec42cf913222ec1018533059e0c3a1b8cb1304361c1c2028830836306c45f486f705f90b3e589821b037339bc3e841b7837206dc54682fc85270e1c32b87d6830b1a5c24f828a82d70f7403386c10e820684167832b0ad20c4c39d83290f3e2c940c282cb058a05ac1498a7714ea0dc42998a810f710dc674d88b685270b0c18988d710822314126830d01460454098813900de24146b1826311aa2a4c2aa821d0aa639b20b5cb250e5215d434b8371052605ac602418587ba1b043a082cf0656019c0d0856906521e7c0c2836a8f3f0c4c2ff86050c1605ac46a88c9113e235c26c80751aea28f20c2c1d706261ca42ba86c10e7611f4592878d030a14cc540879f043629d43dcc825049a1ee46c1830d0146150c07f813908121aec48c482590d602bc71a87108f3f0c4c46b88c5049a0c340518115026204e4058806f147a234446a846f152615545e98553182e07dc1778be30f5d1e36592869705161b4436683710e961c8c3928415017e06d43c641858626227c0c28b7b116e2d3453a8357015e09342a1830d026220ca2b4c8bb0a662694187c32911b50b3e03388990d821d0418786c10e820cac43d83dd0a66019c44c888311121ca42ba81a10ad20b2c16282c910fa29d438388930526225412688250de61c8c39282cf01ca0bbc3cf85c712ea0e045b58854859f220c4448729059d209643d85750e8e1d2434786c5104a0394177879f15da25d45b58886904b20e46ec88870be6223c2aa8bfe85271a5c2d4828b05261d2c3918725059e0bbc2e281290cae20925b4c46f186d2d6630e8cdc850f0ffc143479f84361e7a5aac0fd1bed2ce63048e18944f187451345bb883e108439c43c3987e16ea023c04707850a1e04f8286954b28a45524b2f8e3a2ce2224c43908912c266038ec48f970c4c3e548ad865a22b2412c04d1049183e219860e8fb313643ec437586ea312a051cd8301452bf610d8dc0846b003411a4a278992289a56cc04d175d27ae0398cc4855f19f415746778cea19da1d2c427074915a643d8729065221f410d8b0906aa0f742998889110620e42ba836b03ae1e7c07289eb112a093459c874717d21a3c34d85f50ad2015456c49eb8aea2ce4145416b9df214cc10d870713d625e438880ff02d527ae00a89ea934b21c410d89791cde1c42187c605061d06863a083dd067e0d1419581a110fe22842998203134a285e19488c093871c1c4e149a58f661f3c2ecc40510bd068619585d9067e1d041ee81a10bfe1814187831315b62c041dd8b79116e136403a87b313490c3e383889283430cfc1ee857506ca0ca44d88b0906262b6c0d08b01030a1ecc540830f0ce22bf2187c33f16120c4c5808729180a285c46b8bd308de16a41878bdd0dfe0bb460b418586262c040d08adb113e22dc4588ef919863b5426c8184961321ec43e87b31b761f3c5cf883b1cf200341178687158a25e257ec20314ee1c1c4bc806f0e2201f406881051d52118c41a883116122072562c2d715a927ae0068830936314cc297851f113e2e7c5a947b780a2050405745d9868a0cfc3a0806707ba226447b8313160226c419588bb0bb2236c6a98baa8bb305dc53b8e6e830b01d41898a75064627ac3db8d1701be06140578ac509ee17623a0c3dd0aea0cb4439893b12e626e420180f90e8223341958ad796721d245f88b2e8e83019c4de833f068a23e419588bd0c0204545258365173e247c1858311049a095412989b315aa1a5c2ff86490d99180607c83670299155e63782fc8807019c19689bd13720f7444d84031496256c101821b1d56155c47c8601132a257c4428069045e020c02181ad06f62bf2300ceab04061314570888500d2320c08a81688aaf086c75588750626155c4d9824d0f72028c40185431109155e2ff8ad7098a13644ca8955075a0a4a24fc74b05261bdc39282fd093e155a201c89b12e624ec43983dd067e0d141a3834911f22b6c1898995160226cc525895b06ca2b5c30084d912a90c3e34b833f0de61d042f0830f08052d0e16880ae942f21f456d88d0919b07b44664177843621c46dd83210f6609d413d88a712ea2d4404181768f3f285c3cf4a8b862606845454b398e461c941674b2f8e8e1d2434d8bfe859f1bd41674b2b820a03fc00f4afd89f62bd24fbc21b13ed28160238ed88fa306b404188a6851f144c330873080cf1c0c38084ab00ce0cb41ee828f1b86226c50287d111f128166e1889b01f20a3c18a8a9515ce255212fc25f00da35c2033c0670edb0cb44dc406780ce12ae19689aa82d70414418406787ba1cec23e816b028e1db419689b30c3612ac47c834515fa1bd46d6895509ae1f444ca80671ced1f461708345162112ae30d8875062a12ac12683091b1e17b415f80af0d7619043228a4b13e60b5c14c476d82d61c3c34b832d0eda23e41a287d10e951db61ee816b0eda354c46e88750d2e051c18a895b14ea2a044ba8b2b067e1d2c2a385f9052629741d58239095e2f045c08a04965721d43ddc97905ae29d44ba89f304fe2e7c6dd8e4f12691db6387857509ae1db4584895482d7)) (q (ReplayFast.packedGroup 6 0x3ae40d6895f1d450b3e4d7816b059e269c19588b5065a26ac3b589f6859f0b3c0b589af0e76183c1b6832b0652100c3b5849f0a66375439c8ba102fa36a46e58dba893f26bc1b6832b0e7605ac167860f0652100c3b5889f0cfa0b645568a0514a608bc24f83a90d3d100e19488b911b2080c2998b13043626921b6c7ef06da183c03389af08060cac19688bd04060ca446e82d914d6255453689b30c2e383410d82391d56257c539888494d7237445e8075125a086c08a8eab14d529b61018af30252192410e829d0106086c7558ad08fdf0b3c307816b135e23d419588a10fde280c52988e68ee7140c623460f82d626bc44b877314990b3e0b589af059e183c4d3876b065622d44fbc533174e1fd619488d48c1f1fd416789af13ee0cac5298329093e1184501860f113d294e3b580670c120e0451e86490e7213ec247848705de120a51ec3810c122ce4509c2ef1a55281655683d70e7202ac536449f8ed622a424f88c893ef26bc0b582cf0fea0cac45c82030a660ca446c89f714ee2caa3fac2cf02d626bc44b87738ed60cac43d8533174e0ca443e42cf8656293420189af065a21d445e82030626292c10d8eab12be0b3c3b988851366255403487f502cd12ae00a800d10750db64d78575067e0d141b684ab111a23b41958c91115e10ac5408a750f9e283c75c8710936336ec5de44ab86da26c42554a038ed6294a4d8c16b067e26bc19583291362280c3b585ce940722e446c82030f661f3c4d2c9f7020a007a2e7cdd50e7219f45d08dbb113d12ae0b5836d067e26bc44b84ab065621ea255c76b015636ec33d8e790a6637521b6ce47135e26941a2836d11f20d1419f833311420cc4290853111822e7c5de436d8956100c1b689af067e173c1b689af134a13ec19f832d12aa0e0457a8adb13290db64d789a5067e226c199887b066214c41b6887c935f1cec00083dd111926965258d8b065a256c101821b1d5606b44af8c30920b0bec17e823f047a2a6a41cc76b0cfa2e7c5568739170e2d42412c54d192d1f6646b821b160a20d22b4ca810289019e03385690e761f5e38480328ad31f5c0338e890fae019c0b58569136d1f5e38080668fab12e450084f880cf019c66747d18112267a3dcc07d14262d3a2d7c5af0bbd1e7e090879e8f6b042c0d647af8cfe1bc2033c70500cd1e7e6738b108f1b13ac23a84a080cf019c72346c588b619fc619460f8c5a341a2e7c4d9062601d456d8b010fa915a63b583290656236c45d849f8cfa02aa202c05f043e37d21e6c7011c8d0db65cf8dbb1cf10d262e7830f8a6e149458242cf8fb20934586806f0145068630185fb129905de026804b0bc505ae0b5832b02ee03e4167417782ee05ac1ee832b0342051c23e833f068a0d241a380f9072a2f34194836506ce05345968115061e230445087b30f9e217c0418cf9159e14cc4238321064636ec13a8179177a25d40578687035a0b5c710430f8aea1ca4360831706da1f3c3838b9f135e303c597830f1c9a22da1b6c8cb11ae2cbc2ff830e862f0934188430f8d2e2f7436880bb17fd05de19581a102d6051c39d847d07ba019c45d830f0a6621c410d817706da229c041831705ae0b44057897506e305e40d4436d90e205ec3d98327056e09ec4ba83630352257c0ea80891a5e2d4218bc871045e020c1eb8295053a09d4343897505762d420bbc53310e225e40bb820500fa0b5c0d481ad02f60c74087803d169d05de6dd87b310e225e410d8177173e0b5c4538e3b1c410b3e0b58bcd17f605ac4668b2507ba15d40d0872915ad07de26083b883431b043a041859cbe0f920b5c49f0e760f7403386c10e8205ac19582cf0ad2080c29981850c0a0ca41b88c04830b1b043a0856907ba127c202873b034205ac2ba847d14522c9419481f705960b14170892d1c1a045411c83cd1626086c383831706da20c40c281bd024e1d243a588370de61a3c34b86c50b8620d41c085f310390f3611c892d079a06f409387490e962344379868f0d2e1b1446b85f3140608ac2e18d5e879b231449682e1164a28a40c28c0483ef1b043a081a107ba15d419584050ad20ca4592872906d606c41e680910d3607dc3a386cd0da21ebc3da87230e4a105440287fd0a3230f21e6c6c103420f742ba832b0e761d040b5878d080a06c45928a29093e11f43078a050da21a3c383892d1c1a045411c83cd1626086c18b83790bea20d218bc20300d204141178a6b062d0f3646b89190bea17cc1d588c904560f322b4c73b07ba019c360874102d60cac16785690bb3181477c4569880a0f74360874103420cac706892d05c215d42b482cb058a3be411c88a5107a22ac0c281bd024e1d243a588b10de61a3c34b86c5116e170c2f98381115115a620283dd0d821d040d0832b1c1a08e445288ab0aea0dac0d88707116a2f4c2b485750f1a22dc38388b5036220f4455860f140a1b4434785f512320eac1da88a907020f3224fc32b080a1cec1ee80670d821d040d0816b059e15d438388930c0a0b844968e0d0472127c16582c50bb206f409387490e96223c379868f0d2e1b1444a85c30be60e0444345d98c0a220c4448839030b026c3d0879d0f82207c3d3818516ee090c003820f042604ac3b48b94893f101439d83dd00ce1b043a081a102d60cac16787071126383411c86051106) (q (ReplayFast.packedGroup 6 0x270443c833f06560ca445f88df173e36ec3d987cf1b5e20ac55686870a76165429a42598d0e36ba02cc0590e02096202cc36700b102462ff85e080b303e402c8259067e0cac1948569165a053457f8a2100ae045409084fb06f6024424b847d028e0c5c7188e29077608e41a98839117222dc77c8ae71a9622a434783e707d21d743ab858d09c10d4e360875f0b9d024607c8a21004e2bfc27d814708fa0e54194832b06ca11bc56b8aed063e096419f88e91142230438388f30bb223d44e188a70ec223c41a98091055a011c69386cc914f1ce46bc8687136117663af8ba68ad3125c0a388bb0f66229c2b485d8914f03e463f88f68c0310d421b8cac8bb338c412483170646176441c88bb114e2e7c35c875d0eae2a740e78600914f0cbc46d4839927238c41248a811b761ccc32dc9af0eba1d5c300c7610add176619189390ebe1d643ab84f7039e26bc41c856e80b30d9c12c80f9067e01641948ed111a2086c3d98837029a04542ec88ef173e196c6dd8e8e8bb30cfc3d9821b106e1c1c4c68021001a249c4ae886680b30c7c12c80f908fa051c300836506560ca460985d9165a0e545eb833f1352053408a8ad1114e016445088b9113e0c5c52d8e31171e2e7c53a86b9116e094c12a875d1d0a17fc34c856d16a6192405780810539016619f89a90f5e0cfc0a681150e1a1ecc190832302f2016414f82ad0552281413d8a650e670c8413d832302f20c5c52d8e31171e1ae41298255015e1d5c39989ec94cb2ef44238687015e33e45624a0591820c5c46b8d4b1809016619f8323180e2b44561805914091c3646c86810e1a0c8a4d4c6c10ebe1d643ab85470ace1aac2c08ba11a35229e19f887111ee22ec71f88da8cb70c2c71882551ba517663008c1306520cac1b2833f063e096453880f906820d0c52988a714622cb45eb8025135217641a18341067e281452445d99172196c4f884510bb207d2502c3211b7605e4502865b13e202c42288cf303ea151c302875d05721c1c43480ae940b2364340870c93531b043af84550eb21d5c27d85670d562e8439c48a7829a0ca446d832b11760cfc3d9821b114e1c1c4d48021126e21c4433491f845e2b3a433c2e106820cfc524832102f209d405780b11536087c17847c98ebe1d5c5d386ab1c79180619f831f04b229c407c886512c2219c30082f306560ca445988d3150225e45cf80b11b762b440a687071c0a2b0c08a899915aa0ab41548317133a352c4cd4601867e096453880f911e20d041a1860102320cac19488b311a628c44338321064609ec13a827902fa05e40bd8e05015e0ff438380b100422d2232dccaf00ba2ca2210c4210326196a2cac32302f20c8413a80af1b760abc541845f16250e7653285610eba12e425984c10b2a16641dc81ad0bce17a4665425992b60cb450280f9063e0bcc4b9887510e60cfc1b3868504fe2e7c4bc891f01622b440a68ac3022a0ab4154830b062e38c44d9822f04b233fc1ce87c9137128164ad832d11f218040908343068225cc43a887301f20cfc18f8a05134207c43428321064609fc13d8275146205e4010891f015e087405887a119fe207c5bc89b8940b0cb443a833f028e1a1419083230f661f3c13f827b04ea05e45008a050106247c057845d05ae24d25bdc4510b0907d636885830d1e07d21a9c36715860d4c2288aa10fbe16143258bb296f3054c5eb89f10ab232ba594cb290ab12dae32282b90d712d6e2388488965722f429889a08f93352c4d54765932a26843b289bc8f5f159c395479381361f243ce881b0f121e4c0a98bd70f5e15641388caf000601823d7c79d10362f5c0a98bfb0ab2160c65789f1004e122c37a86f91a81108604083150ce2374c210893485b7117c16d87ae95ab01fc22f886704360b6c5ad867f0f662b5414388c68cb701f403283150ce208bc32d8ad496270a1c4f64b0d886e29b2576c4971d792b5e0df8b9c95a306cc60d4a739b76004a430c95d10c129b621a8a6b995a257250cc2d51431294e4b08a4d83e2301a505c4f7141528164ba800d00aa20dc2b08a650b3212c24fbcaa3153a282a430c92710c228224d7c64504311d963b28a64934b09cc1fd4819917e22cc45c88b719ee22c2407cbe70e3a25ca3f7c3750b8d0e4e29983928c9b0aac326471782fa146234fc72f091d14660d58819034d0e666ca808916090c7e195831e87271dac5d3431f863e0f742ba816b08fa051c1c9872901f20ca41ca8bcd0d3e269c4b588b911b22cbc29983990a321a021ccc8b9043614cc2ba814708fa0e5407c896b165e1ca43868323064e09d438b801f002a25d40d4833f01120e645824717801a020c4cf470d843605e40bd801f001a1c5c6e9469f828e11f41ca80f90e5215d43b5862111aa227c465853301562cbc6ea8519174118863b5867d05b21ce46e48a0487270c7c23e83928a3305f41cc833f1b750e66274814708fa0e5407c87491a662b746318c03182e0e2428c85ab19ae203a1c9c0670e1e1c3218fc3dd08fa1c1c3a08a4b063e08c407c832d12b6086c3108ba906f60e641c98a21091e2214582899509f6060a18fca4b0c4619e411882d9053a2ea4213831e8c1f086c460449f843620d2201c2cf0e0e29321b6c707059f26bc167888d065622bc10184030a660ca41b688ce88070b3c722436d8436) (ReplayFast.packedGroup 6 0x386380891c8157087c2ed409584fe02ac1ac832301c202545df81e5022d025607081f101560d645c7827f028e36ec04a86c1028a29c419488d3173e3814343840681c309fc055835906462e3c02c8149022e29d45cf80e103ca0cac459836b0b9a0b0c08a8a5b1c620c5c12986b9154627dc0e780af153a28ac0408e9283cb1d845568b7d0eb228ac50540e194ea0d64191875f0eb213dc0e78a0b015e28ac0708e2905b50526055835904fe0254360814914ea1ccc08a80f90299052602c80ab012a051c18f827f0d82051424b832906b229c417988d31082232c07c836b119a173416281150f2638c40de82390b061b1c502414586b20c8c69f8838812b02ac1ac8dbb04fe2e3c1948421028a2e7c04a85d90e19025627d853b184208b410e8094828b36ec0c38ac10ebe173c3ab853b0d562d92055c31f04fe051402c80ab029207940ee81ed03e20da4452883d1156228438388b503ee03e46f98b8305c208fc07b8818829302ac0a48211065601641b582c5119a19744504211829202ac08b827f04221d7c33e87070e7213ec19588a111661d9445a4211865622e20a4c0ab04fe0164383814906d62334162832b03ef229445588a1116a24b417080f9170628c442b82a0829302ac02c832b114222e40fb892c822f0ca476540ab84fe051402c811703ba07b40f88369015623c4495896110ca03e41948df305c228c4469898b043a1ebc1ed870719fe26644ce80f79a4e0e4a055c117028a016413f81dd03da07c41b487610a6602ac38386490ea2084407b8aad1af21eec07c8e7314522fec1c940f786d207c40f681dd00b2285c51487f50c0a303c4fa86cd073a03dc0a483010aae1932108c68104210e4e302839c84232b043378e24822f05143878147063609fc3948059063e0dac60982110d82233416482c507261ee447188e9138603e4596814d0ad21eec47887c9022e06f465785830d9234ac6f280271003087c16347c997ae304c3cb87990f261e3c5f18ae7004a01823ddc7610a661d445568d7917791ee610d8059028a09fc32e87610a6602ac3838aad1af219243a8801b1ce6004c40680f9125a2cb45188a3d023a384a32ecc1300b211f40a38a5301f224b45968b8314620e5408e8119041e00944f2439380b2285c07c83048423304c02c836b0cba0a041c988f512d608421c9c27f0cba1c1c10d805906d61d7c1c9867d174e13ec29d8527160a03e4596848f0f72009c22a88f08f730b0c6e988c710621d9607c82e110ae1152108c92d165a2e0c08e8a990421197613f8ac10cde285c52980f9182601641b5814d02a6047454c83290cb919be3af80ab0ea20ca4210427f84fe256a0fbc115024222c467b81f688a7141c27e84850fdd0e763698ddb1a563034229427f865a21d434281450e1e01640a3839d134207c46f885cd05860454337835914ea2e7c18b8dbb04fe004c6e9859517861ddc3ab466f81f201640a3896706360c165c18a3104720874182439d865a21d4342839d06b21eea1cec32d0d0a03e40a2870f00b211f40a3896706360e7443a89e706ba0d6c0a38df3170628c44ca8239043a158444585430cde1f44087439d828a1c3c0a3831b12ce1a14196805904fe020c4968df3022a0e744ca47518aba222a25cc0550972218a0fbc56103ed19be057897505ae1ee2229c7ff0712114c17d8c6f100112a60d580c3034d10863408ba10cd623620a2c4210e02108439481470cde0cac19488bb11b612a44c9814500b237ca254c21b10e21ebc254853b0d0e022439c840713ce1d4416b84591ba6276421786e507fa037428c46e589660f5425c440784361ecc190832307fa09d40bc84071ba519be210872912a603e416f86e515ce264a0a2c66f06b22a043d987c9028a20e2372c4210e520b7c19588bb0652236c10d8953126e25bc438886f0f5e12a429d86870bb226dc372866f06b225e43d982d71ba60ff2372c60707020b8445344a9843621c45a88b050dca1022210c32d065622f44de8a4b00b2108433782e1160e0cb452589bd065622f4210866f0e0603e443a847d028e12a431784c70eca279c5c688f68ecb21d413f8321064608bc13a817911ee02ba254c497065a292c4de832b117a108433782e110e60b7c43a893b12e601644aa83810eca279c25489b90c0e229e07c8aea8953086c43a86c10c561d8c16d88150e3212a44968d810772045445388848ecb0cb452589bd065622f4210866f10e60b7c43a893b12e601640a3827f06421d946dd8323045e09d413d8c2902f233fc05789b9016223cc6f848f780e60b5c5a7826704da2d64428442190ea0d644bc8a811b762e7c13f8323084230a2479c0f900b224b408c811d05c20b143c48a3110ae3412453c4b90ace2c123e8c17b10061ecc582835b0fa1219e2b384b28fab0194117804285bf0b7c3808baa85bf0b7c4de466f9af623da2c6c0af13ce27522b4ce9511f114d62598cb1097111762328ab083ef07dc25c43538c5a2ada0fbc1f70965059628381648617159c3ea42558cde2e6c33589a680ff0d641844059863e0cb402c89c1127e21e44bb833f06a61c0438389ad01f20c8c190836706560ca4596814d117e237c02b81151b761ecc0bc87cf04f609d46d783fd015e01fc010859510ce1dd447d897508ba0c2c188825501a10d4e02c831f065a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec01947b582922f623cac57d0da11e4e0a48af68ecb333418f86cc8e67235c194890e8e3313245b647138e1a225224fc0ff020a127a386c047121d1b1e36388d70e120cdc4d946c78d8e22dc19c8e2c8d8f042c081849e8d8b1d8c52a46bf91ae21ac041807d01121f644f38dba8d071e5441743c78e4213fc39841b5823a053456881b51389076608e81d902990e3628580f302a6053450a8bd71636160434183c7017604740138411071a1f8c3fd87970ef615641a58c448d07142c585466f86f6172a32ec3bb07ce137a31fc17d0fb1189e04187b48c0f195430385c283bb1a1416c81dc89a31a1410d894909a1187e65f85c48a6b03e4116872f1bc9134610d81ad034e020c0bd884c898f01d430e8268884f182430384078022244a056c075097e02b21ecc4af156a159c000415582c2055425a43cf8c4e2f5201dc03b084e0ea2169c13309690af617f82fb037604aa12bc397072237fa0e9c1d3118500f638289be8023197401e89110e1e28443158719002107b62a38cec830701740f78150821b060c488403d922218ac38d81ed021a1c1426584c312021c0c3808907110200f448541ed921207b412b888083db07b448089110c561c6c26a84db120e242c380846f0e062454486825f8a12274212bc90903da240438289070e06037c48641ed922218ac38d8a95148e1344337888083a719cc31f41c5843a088450d826c821b244431484c70cba1c6c18c80108063279c2c68759039e0c8a008c881002200c448589010e0a1c043818907007b245448680f90c3d00c600889010062244442587050e021c0c483890d021a0ee458f895b007a25d410d82d914d2257c4268dd3010619fc0d68521172104361e78881007a037c4848c81096a12bc50081d30646258c19340df81f22b9a008c7050cba1c6c18a8911021a197438d88e1120e220407c846110961c0c0f6890916b2037c12f801105aa158c59d81c50b49004637786f11ace00440208267057a094206fc91101f21c04169805700da037a0f6c461024228841bd83e307562d82086c7050219060e4618a1b03b9043632e871b062a220448589070d92060c32e89110e06043442582570d561ac41ec82d5015e11944f5845d07da0eec6b38425001e07b400943d98cba24441ec8b9108ae0fac1dd856d19d612ca1ecc65d0ad60d743ac42578cba244442587570eaa075416a86ef08ca16320c1c701122a244468183b5168e2422086c65d0e36244408687050d92095c689410d80e6197448580571102244442587050e02241c364891501f22d1c4848bc50a6a12d42b683d91ca9037e018814f12b600f408a8a79129500c632e818312021c4c34189110306240431480310cba212c0a386c50e0a043c08680dd01be166c29a803d080e1ecc19381d504ea2a0c05784650dde1d4c35f46c58d8a0e9c0a3868303062404018865d1222212c2308705021e043406f803d100628fc2d346c59212051c36280310e0a043c086875110961f4401e46c58e0a19ba341c1831202134426e84d7098e2204484866f920e242c5a38a32830735740c1890b01ca1c144838701122a187e2848ae2874f1c1436441839222370c1de80310e061c141d38907121a0394488810f021a00f440186c5160a060c2e6cae7121100f6380868480632444018890b0e0200dc01e884b0d0a256c3378cff196a19b4009817d0b990b4e26b82d2879f343c48842d38c5231d2018ca330d0200c4394868480631ca401f8031007a0394488861f0d061b1c315857508fa1b244888881121a0a0428480110cba286c1e78267168e2b8c4848901098e2d641288c8905a6099a364c033122d1b1e082895a8d07244401e80310d05187e30f8ba88d070c541e741dd84360c142e781dd10991a0638289068cdf0a0450d8dd28cbb24446ad87631ab21c14019464d8e3e1944398462188ca1bba2edc54d094d100e20187091b1516be34885ae8b9f086c182810b10991736290899e8ad3019c4c480471139155e384803d0aae2134081895a8aaf08a4342440781be36da1cfc3ff08161a2a1cec3ff08161a321cdc46f0726154c57b89e10fda04941d884a4872711bc54984a1024a25021a4c4a30942049c56c431f8e8a1d2c1528ca2860b040c1a443018702182450e80ef01fa114c50342db80a2290a150c24b1cd109fe41a85fb106109660de892c84a7081c0004211836631f20fbc4170b85031e21c8dcf0d49016602c8701018d07b60a1886683cb08bc0418cb5001a0e6c29b87d5035a239405741dd845e020c6e98cff028a19b400941458a4a371a07bc08300860e7c13d8294818f016438280471c89016602c8cce8157031c5a18264812b093465d40599d12011e18f80950652237c19588bf123a21e407b897903ba07c418f8095123a0cac19488df117e21e407b897903ba05144df85cd05ae02c407c893f12ee21dc02c836b165a011c4f686490d0619f44d689bb0c0a34ac6ed82c51bca1f241c480aa808f03e449f821d04620bc44d686fd008e009c56e41dd85ae22fc03e821b1346323410281a9057605ec415822f1ba62b3c12c40f7812a0c7c0a289bf0652237c48e832b01f224fc4bb887700b223ec17081e503ba07b40f88369134618846df80f7137507960a2814706360c7c04a88fb01f201641824149844a34120a2c095063e) (ReplayFast.packedGroup 6 0x7cc1708733107e2f5c0538053109e216405d886d0e0e21a442b819310aa13242638863154a127a022c053009e32741b5403b802a005c006884d00461c3446380e506522084518821d0e6620fc5eb80a702c200040528053109e011419f834306ce0d9401d886d0e0e21a4302819310aa13242638863093e28842e08698804b005c0068015109a20cc16d80a7004600940b181d70e1a005c0068015118e2134399883f00a6013c42c8045050201544968b8306d60a8c161826304d6087411885f7146221a407e80ef08a601445428c5913b9015601180a7004a058c0eb870d002e003400a88c7109a0004399883f014a014c027833f068200ec436870706460c846dd8869032e065413d8605081a1a1c028821d05de2c0c1348bd70586064c0fa885508860f7c21740518c0a1c341708017002a0034399883f118e215c0848023014e213c42c804514622f6418080ef08a621542c2858109921144638886280770a042ec875f1352149c5b74025802e003400a884d05b6008c027805102ce00940008733014e1c3c04e805500a602ec0888707035a00ec044846d0c4a10343398e5307ae09ec130865d0c8e361419041118a4e14ec2068acf033a36da05dc5d919fe0b6429383d708190096011804f00a2059c3868017001a0054463884d00021ccc41f8859008a087412d825d146203f407783290c4a208411888690602215401285d90cfa1d7c37886e9083e1c4a012c023014e13244318017001a00544638733107e027402a804f10b20114436860508a62bd41bd83e708da2afc56f40238046005c25580a7001a0054463870f01761ccc41f84e7077a1c3459680f9146200940a68119109e0114088854719d233cc43a8707100221a2088c051097102ee00b84ab001a005446381f11095008e00b800d002a1c3446384ab0e1e029c24b84e502d213840908023094602ec0a881ef0a9e1c3409081b504fe044417f427f85c21c320dacdf30e1902ee00b870d095637cc38780a7092e139405d886b00aa014c71b40bb802e003400a88c70e1a12ac090870f014e125c27284e10046128c2a78547139a05a441581b509622cd419f83bd10b20aa42ee89f1017202ec368886d0c5a124c02a804f07ce1d6436e875c836b1c342ea8b3480471c3400b800d002a231c0b4882b077a048437e8b1105fe0cfc16385470a9e126401181ef02a202e405d81b5093e0e44385827e8723272c64d41b5814e015402981b51b4a1a3c356886910da018630286d080470aa442c80450f2e1e3c088814d02a2008c030411190b20aa40228110858f1c3437e8b1102420bfc154847508ee1be400b800d002a231c0b4882b077a129c1c8823d044e0b1c3f084b101ea053a258c70d0046009451842c7909e0114568821100460b1a113c1ef044d0ea6553802d0b850e4615483bd014e0154029884f10b221ac1d887f10fda1f0c0da86ad10da090c6d2820f10d218145ef85c4836b014c69e41698e1a04842a685db09461bf437a82ff18d21774347886b0c3a3512088c1f106a1029e053861910c5029e05380a5013a04443998a0e82bb03d46434111802e0444255815d01f22bfa0aec017022212ac0068015118e1864431870d02ba039409084fb014e029404e884f10b2011400b800d002a03e450787090e16125443a886906f60b846f980f101ea03a428684ff066e0dd417f833f106620846dd832104f610341c888550c121fbc2e1820f0ca2246a0aec70d014e029404e8859008a04840da815d029e053450780b70af2128c4e286fd08ee0bfc15487890e1a213c022870b10d20524518415d947604845774155823a077c0a64111802e003400a88c7009e0144399883f02ba05a40b780e502222f5c0aa84fb0a1221d442683a9000105560068733002a013c028815d02d203940b78017107e015457f815510c5057600b8015001a1ccc41f88c700aa013c02881d702ba16042c28547088612c4431884d15ea0dec1f2885507022bec434886d0c462e2416dc329108505760ae82db002e00540068733107e231c27d850b0a0e142427e883310ea213400083a9090a1c1c00b8015001a20fc07e80ef00aa013c42c804510d20bbc3f783010bee288c42a43a98e1a005c00a800d0e6620fc04e8055009e28c4194821d10421c1c2ec886910da064c42a8a2304c22c0c1d4846d07c9064e4278859008a0e046ed8bb502922f7a0aec1d70e1a005c00a800d0e66014c02780e5022205745188193043a213413182c314920daa399c7091c911c4e355840c8e1b211c3868875013a029c0528017002a003442687130956011c3848a0e8e2701440298e6a8e1b1ca472446c7802e003400a836d907e011c1b6463f80ca24ba24fc90f093e2832280c4f70645127e1948ef311ae1b1c280899b040614cc24f81ad034e0224041863e8d8f25c43898efe8d3f03e41c0869f1bb51afe2dc847f0dfd14064b886c7112a14042ba890f00020ca419588d7116e149c29d86bf0fb2247c6fe46c792d226cc280890f008e0cac4c08539116d1406280898112d238b2280c47d0f721c344878895136a0ca439988b70d8e21ac46b86bf043606b46ca8d7d106a08bc65a431f8f121ed450441db8896140462e854d0a1e160c6cb81db199a0c7c36846c78d8e22dc399c32b121d1b1e36389810e66127c38947b98aea)) (q (ReplayFast.packedGroup 6 0x182426b896b0d96173e32a870912e50256105803b086e10d437e82e1094223a44ae8197012a2a8c2568e3089af082c0b48977074e25641de8903149a222426b8569876e0e421d3c49112de10d421983a712ca182435a43a78c320e9a26bc437086612fc38489730afe13ec2888495020e22aa24dc4d70571005600a8763093237ac38d44918922126a26ac80f12ed12461968902888b2c344ac420b841625bc2e78569087210cc222896b0caa17e43654445841625bc22283190ad2370c31580011b5610dc21984d509b6256424882b88c3310dc21984908b9f1c0c4b244459112082c4b78705088915a6105896f09371c044b944918a1215fa220c70b12c9082e10585a912ca240c19683a78e0e25ca105c3a712ca17ec10543a7874e25ac2ff820a874f082c301894308820e9c444870b088b2564023890288830ae4182cc3f0e0e25cc2848304874f240c196832b12e6280c4554347868a2c92182c70b12b1082e21a84390bbd00f6339861880030004019820b00ce00f42b4420b80660e9c489406595b21f9a019c0650066245438486c883bb2b446aa403383ba30d40ee803303cb1c244ad41dd8652019424d800103ba011c4c388dd04360c1435c80830216051410581e51851082e032849b03ba011c4c3800113821c2c4d588dd057207c4182821b0d72020c609827b04162e7c6db84fb09220cfc52f89ff0b0a16046f88995068e0b0c63b84af12aa0a6417787a904d10d1e319893b15f6111422083471aee180c6f886f31a19082e13d810b0106189c0d581790416032c41a449b83ba011c3eb8b3283bb0004201889c80cb0cb4032410d89361bfa032c0010c461ca448b86c9066e230c0ee821b021a0c142e7884d010608bc65a870b121a195456384fb0c4e06ac0bc87d10416019407b46658f261992311c72912b50c1e16b82d1015d0ae6183890a846308c433c8623052e0ae437444a989521c4c0d348518f722a1a427c3130262296a425c62d1a8d0c1e19683068d5b091c356484782f202ba421c5a9093120e601d8756906b08bc5a742d384d20b4a38bc03b0ea91c56162834106d51a6e0b4805287f312f4163430793421c2418343dd86961a6c38a8b8283c7054c0a781e3153502b605680171a3d0f6e3608c1110310c1e4d083dd07f20c1c4be890b008e224419583291166234c10d8aa90e2d0c1e485897d008e224419488d30e7213ec57f898b060e086c293853b15c2210c1ed43f992fa26841ee80fb116620d441c87390a4e14ec1fc4843845e231a41cce251215206601d8169103120d64be80fb116603944858e250e2f268433986871c0a1cdc38b48198eae398c3dc48039a362c521eec3dd121520061708239014e2aaa3fdc33f022a24b23fbc33f19c10f761ee897c8fe70c4c30e43dd93420f744d1804711221cd419588b306521fcc4694309832e0c4c186830902721fd63a785ee898f0c4c0cb84c68fe7086c55487110a321ee40bc832104ea02ba3f7cbb501fa0dd23f2c01904f2086c5ab403189f62b1a006c00d00611c5e006871684af003412b47e3801a35f22cac00d0b291636006858c815700340554519801a14623f0c00d143118c600686308fb300343f24781801a1e02309c00d0c251f460068abc85ab003416a47cb801a24a21bbc00d06ed1f260068a2c8813003420443fd801a0ff2144c00d05111eee0068aca8f7300344f3477d801a2a0a3a8c00d13e51cce0068a6e8e2700344eb470d801a25e2057c00d015d183e30788a08dbb01244f446c78aa22fa42c046bd81e2323a1b6c70906d91ae6023883f0e12264235bc62d08ca33ba12fc5090caa1fcc12f46b587020f222e8c5d116d5127e684849e85430a8424f46b39b4e127a263c4c7093d1abe717849e8d5b384424f46a99a26127a04ac095093d197668a849e8c631f2c24f4317862e127a312ce67093d093e127849e8c3b2c0424f461b96e6127a30ccb19093d185e745849e8c2b277c24f461393a6127a308cded093d17d6729849e8be733dc24f45f1944e127a2f7c919093d17b62e886bc8bd722b424f45e9943e127a2f3ca69093d176e5a6849e8bab17cc24f42b38ba20aca2cdcce3093d139e58e849e89cb308c24f44e19a02127a25cca39093d12c666d849e895733d424f44999a06127a249cbcb093d103658f849e87bf1df424f43bb9646127a1dccb41093d0ed64fd849e87232cf424f42db8fee127a163c59b093d092e125849e84ff17a424f4247848e127a134c3b5093d096e357849e84a31adc24f424d8d66127a0dac6a9093d067635a849e832f093424f41938bce127a0b4c617093d058e308849e82c3186c24f41118c3a127a05dc615093d029e2e88850814b174435c409d8ba2094202ac5f5093d014e2f7849e80a317b424f404f8be2127a022c5eb093d00ee356849e804b17441dd40238ba218c200bc5d107710056309849e801b003443887011c910036011884b004a00ec00b800d002a39241948821008a1d8455687510819011602288788077212c01d88791c92011638486c6807700944258023002e003400a8e49065214cc3b08d791041009600b800d002a20cc195884a8047005c00a800d00460cac42640239c92003400a80171066008c053802501ca058401d8017002a003442688c70e1a008c0008a31043a0ca4410804503c2) (ReplayFast.packedGroup 6 0x2cca445c20309b2163a444c917000221f45d38db890fb149c76b48798cd6102c200832911be0b6410d8b051ba620aa361c0010b3d0f2630281bd8caa34aa063c3ad0b520e0439e8b61161e177c5798a91079206f41558a970d86031a43ac62d08c20fb238cc7190272094c5224613832e363c30948718c120e042e18dd90b96315437c85ad005203b4243878b0a0a145426a413b82d2065c2704131826203fc778813b015d21be08280ff105510761f5841d07d121b62978305095d185e314861690d70b5437648698c060eb42ef48678a8e110c2c84865840a02ba255c717095615ba431c51f0a562482405c33f01621e6a252c12509491aa616c8ab088571df437641a382fa36ec215819f84361aa472388651b6e0c9c4318275033e202c04181a300fa022441f80af124a0754697419f81ca23b4446832704ea0b8419f892303ae1c4c0cf8291016210fc2ec892d13060dac51882c5190e087c1f7480b8576202c0d4486584363ae4431cdb70a32149c405c53b12411aa619f835706b20d546db80af00fa2624387832d1c8e1aa449086870a761ce40d480010b3e0812354c187124613a429382bb1b52075c10285470e921d2c2c0843d0c76146c354880a8dd318b4374486188ce1bb242cc67f0cda248236bc6d70ea921563168616906b14bc3ac480f80e6099a406c2d50ddd201e13a8925063a02bc06680c5050e010c212829c8ffb086c0d381ad02f63a8a3f7c8290d4512a60be84a88fc3147c295820a8ecf09a467e80bb0ecd1f761c587d7967e0fd23e8c52f09b6313a332c67314f907e605b81f8806700cc33241e38066078a3d4c0330fdd076e01981da860300cc180431f80660c7a1cdc03307351e860198bde88a700cc229479d806627823cdc03312091e660198b2e8f2f00cc4ee47938066328a1bac03306e91e2601987dc8f0f00cc5cc477b80662da23bbc0331a4d1dd601989da8ee300cc3cd476b80662eca3b2c03319490d4601983508d9300cc54f46b5806630aa0fcc03303f11abe0198c1c8d5b00cc50445178066145a354c0330ef5186601987868c0300cc40344d580661ff2248c0330f4110e6019879c886f00cc3cc409b8066026a219c0330f2d0fd60198af687e700cc3c443ef80662a6a1eac03315850eee0198aa4872300cc4f8434781f20bc2164c45b0b1d082e5c8801b003a004c1b6409989b2025e23183e4812b21f402388c281270ebc2d7403384161d941fa83f307de026404b8093012a2184134803309821ad44bb852f095d025604a860112b100ce0198973012a18644ac4095812a12444b740958e16259404a83bb12d502561a3820b0592250c05d839709aa00cc4b98437087210cc6c48c070afe25dc0eb851100760e4435486ad0d5e025445584e707aa08e440688e905fe25740818121168a22221a3c765068e22243648c3f09a90d1e1a384d48d931354019897309f614445dc88aa89ab135435a897709b61b221ddc03312e610e421983ba8d6b00cc40744d580660b2410586b5128625ac230876b077213523b5c03305b21a123b3c46103d6156c13484e504ae0f8a3b2c2c912851d8622d85290b211b264b586b5806625cc21c84330e161c144b2896f077719541dd462384d233f230dc593019a164230bc4610de1091e12383a68be70fac1f4841d0025173e29787548b4f096c377438d98721d92180c1e7071906ce1648300836306cc0d845a58096307a2d1c09f0fc10b4e26482d28b4312e464845758aea1dc226fc57509bd14fe2ba853e8a7b15d429e459f8aea1dd22cec5750eed11a62ba846888db15d4236456f8aea15ba15cc5a5057116662cf82b88b2f168c15c45938b420ae22c8c59d0571163e2d382b8840f081c15c41fd83fa0ae20ffc1ff0571156e2ad82b88a43148415c451f8a3e0ae228ec51d0571162e2c582b8897712ec15c45898b320ae2262c4c50571130626082b889b3136415c45878b260ae22b4c5970571119e23382b88acb163c15c446388c60ae2230c4610571158e2c482b88ac3158c15c455f8b220ae22aec565057114ce2af82b88a63157415c452f8ac20ae222dc45b057114a629482b88a5b14c415c452b8a5e0ae226dc7670571135e29682b88407080c15c4205840a0ae2267c533057113362c382b88987133c15c44b98a560ae2222c4db057111063b582b8886b1d8415c430589860ae20f5c4cd057100063af876b000100ce383830505720b244a1803303d622241a3ca4d120507ae26984c9088900ce1648943092225bc18282b9120629344448075041600cc4b2843908660d1c21a896b0c0a0ca436588cb0c92044421b8c0703d622ac3848dd312b2288c1348a6c886b12e43af86170f710d1e21c8433058601844b584b906ba0b52182c20b0592250c0888437086a0c14481834717ce23a437a819709420e9c4ae43bb8c0a1b2a1d3c269009d0c163848959086e10d453582c9128625dc105861a8593240c248896f060a182c1058c39181e192416488cb074e256438585cf12c90e9e21a843307920dec1c083bb12c90c1618282b9077a082c4b58169074e25dc2f98568874f12444b7880f086a10cc38389650c120f241c0870912b10c162ba83050e760002182c49112de0e9c304830512c90e9e1d3837b086a10cc1e443a7874e256422083a712b212444b784390866))) (q (q (ReplayFast.packedGroup 6 0x174e453861c877f08e45478196816b1c24467407f80fe025446780b50e12237205ac32d118501fe03f88d50e0e1a1203fc5b3026a125c18988c30d0a045c54080b512720d6403f83bf0cb502d64618685028e02d446f42478222091a0abc54b0e4a055c6e8818d0d8e1e1a258caf30961167e2848d508a7f14fc342449388de1534249453f8e02236a23dc0d9024211ea29cc4bb095d146e0208b5c807f00fc0b8450f85b2212a24ec5310a3e165a04bc0af1cbe081c04b816f0756361a186c11514b5094e10e866e848b1f0c26a41398d6e01043ec4135826a02b6122813906262b6c52d8da1061a0d5c19f8917032e02bc056806f04a6241c38c816702de005c48080e5098a309c5938b21129e2432122c32b065a0c4c09c830d032e02b456d83571b4202bc0378a5b04a6059c12288bd115e0ec445f4245862604e451a849d020a3aac1b6886e826b2424194850f0626242452d8135048a213c41b8e6106b223445cf867100f608bc768829d1d5236ec3c084291c1109162878313048a01fa21ec35906420c8c505843c8a1f143c4c684df92120cb426f450f8a1e22c44cb8909028e16cc167810706520cb446889950a721e02287c32b1211137e383899489430d5c057449d86262b34124813088930b44512443d8ba21d72219c0691afd106e3dd8758882f0c4c75943cb8de617821e2c68f0bdd0f0610381ff015d007e194801e877f0d646dd43b1808e058a1c1c4c5106a186c3dc433d8f721d6217ac207050b118c15c401f803e1c1c3b6401f8eda236419588b904361c244c18047112e0b3c4dd8233003e041409b8083123e004c75b820110a21f8a119c0ff0f661ee41ad835d04022e02118c22f020a020c09b81590025071e0e380ae8413165c2c9846109c507a60f584610b1d058e38380b58e120b3a047c3811672347457a4053811e0d141a6834b05c2014c5f282f31876058c0a381e90a9a0ce40ed850d09fe08cc0eb858304123624347833f0e761c3c2ba88a312221a143f182d9046209d448680b507bd08ce2a682e100a6058c0a381e90672023c1a2834d06960bcc61d81db09f61344451422788ee049425142098a9a1144219879318d107a6047834500a624520edc18d0f0e16020b1c08f068a22042a681db1b121a3c047812102c62cd425383ad04720eac02a41db80a6153444d8121166a128c25382390dea0eac634868f0bba01520b1c54d0242089c253854d05ea0d2c1a68ad90706174c2ee8208829732b457a83bf0afd02d62a6808f05ea0e0c2fd820905f2177425340b3995a063456c40538a9a023c19f8345016a014c059834b0e7624440b48ed30e1e1b0c720814b14621c2448380fd01de114c089414b922208741108a1b118619f41eb8a410e121ce42dd8b870bca14fa089c18d08de121c36f8348806f069c01b81a88167014c0a580b5011e0d2c1a683450a9a1cec38786c1022608cc0c6845109f61b4c324859f0e71014e047834500a6153424b8edd016a3b4c7208609044a087c1c98b9280a7052c05a808f06960d341a2854d092e3b7476982f500a631a437986f50e4a1c8c25080b3031a058c1d887eb0c02105c20d85c903b5058e0c683ab0bee1ca424b870f077a113430483c10b06075c0ed86191022058c23e8a2109be0394383804f168a224a0edc5070e0e1c244bf40b395b21e4c1e281e880a7153405a85f7011e1cfc1a6834b05ea1a3c02982ff0166076c30287070e12124c237897e83b7153476984971dba17dc39486a31052209c41787ed1012201424881db050a0cf424e8492867b06346798cad0fce0f2c20b8162850b063430683b1195a12843f381630df2106c20b85c883b720bc24888290fda11242268cc0831b22b42c040b3811e1534769814b06960d341a280b30b0215fc05f818d0f0d02ce0478345069a0d2c2a68ed30d261cfc17a86390dfe11bc31e80b50c6a0fc4059818d03b502ce394834b069a02cc2488813031b063451841db8e52204c3ed849104660a1419e405384720be464a80528227153476984971dba076c56c83490fce044c219c693199a2dc40f4c43d0afe143c3c341db8a9a3b4c24b8edd03b61e1c65741638afe160c0f4851a8297153409084a70756023c17a82ff047202d425186f518d21a3c02985f706960d347698227013620b43e08ad908ea1be424b8edd0486083c0b18caf1156052c51841638bee1a8c31a85c502c605a44d342f58dfa0bd4251420984120bfa1c1c54d0df20e0c25042099c3a082205ac0b508de023c1a2854d15263b0c17a82f9070608242fd8e4087071bcc2eb8c68816b023c1a28b92811f20942a6849714523b744e28a630e962a3409386f50e4a1c8c34782fb094208e415583ab0bba014c22485f70afe023c219809b06921e4c3c787c1082e0f4c02f80030485023e2a68a630e4a28a424b8edd0e961c8c4e28127151a0bec15586f509421774224857f0b0608e434783ab00a617dc0928b8b011e33cc0f483d3082e18641fa88110a3612141c18783041e28c2059c0b3016a160a456c0bf0afd023e047854d092e3b74531874b04661bd43928723094211241d8857f0fd61fb4300882908361b4c35148ab88963484666841707a508ce2a68232914f313452e41f9829a07e40a748899bd2111438d4879922e21e4444489588c2222a448c917008e) (ReplayFast.packedGroup 6 0x18ec62f4029816a14fc08480b30c92044c0b5804711aa1814550802f1672376c57985450702112c01482c518aa0f4c36586a70d06017a017c02f081e04240598649022614fc46a8605154201fc46080b5118a210408b83f70b56025436681950c761a542ee831e812b235405a853f022618140598649022e31541c48bd911920424550807f118202544628841058a0b8410f81c10b6e0d9417e812502461054248815b0b5d070608982c5022e2324059802f084a0424324853f11aa181455080b5012a01fc46088410fd610dc4e388d1075e16bc2f84117919202cc0178425081e042432481130a7e23543028aa1016a01fc4608095118a210408b82c505c2215c1b481c1086e271c1a1835311a20bec17e876b0be2048c11e878a83830b843008b0908e22f5c27e84ef01de2d5437f82130375045e017840f021202cc32481130a7e23543028aa1016a05ac03f88c1118a210436682e110ae06540db84370922045c3f8882f08421a9a0dbc34115d106560f0834306d5045e15582e10c022f5c27e835316aa12440e0402f8a7e044c46a86c101660e7c05a810900fe2304324816b11be23144208b650c661904017819511a2045c11c81b71192044427341b78c0a2a8459c8ddb0a8a00a417482c5037506563028aa1138e06542a28381058a2bd4248876a832b181403c8af50b8606dc695407988de18145508387071201e438a8341058a1b3436982ab0af60bec173839280f331c41a4402f8c6604240598649022614fc3028aa1016a01fc46088c510822bcc1f08aa70b5208741d485c306f60e1c01788d1138e31c41f98227029100be464807f1182044c1f081090166192455088c51082125c01785e3075e1fac3f88c6f09220d0c17d402f816a044c0b588df0166190432181090d82025411c827d00ea0cac44f8ae11042041402180790f7211b4192875d032a00ba08bc53f11aa18142fa83ab04d223241158db2821301fc46080b50166044c0b588df0d82231421a870711aa0e7c0848b650c822ae419f87b905c2215c5c1892d016208e43aa85470a5e2344656812707560eec02a4109816614fc05a811302d6237c21a870711aa192404a852b0b7610b4195889f0406222c0d688c901ca376a059c0b5022605ac46f80b3086a0cac39c84cf113d02ce03f88c105c2045c08980b5012a14fc46288410e0e235430288570166271c0f0834306a623440848b83125a13f4264811502460b1c25a823d075616bc3ce40b3822602d40b588df0a7e01fc460832b0e0e2354302827305c2215c08b83bd118a210405983e1086e12443d587f1084208f42db83a301de11cc27e876b02ea16bc06d8125075d10862d48b350bc6352c1d78691024a06ea059c113016a05ac46f853f00fe230438388d50c0a09cc1708857022e0254462884101662cd45c1834107e610543da81ba882b01fc4608bb5024a0dec2f888d08167044c05a816b11be14fc03f88c10e0e23543028273022e025411c80b301de2ed4518821d0b8201d4359811104ce0f3e3478c4284e702c416581f308a21ee40fa40b3816a02cc27e850700fe230429f870711aa044c3028117118a21041e7831f0d1e1c541628794816708e405a832b01661ce444f8117022605ac46f8095079e0934128874d0e9e04443f18da906460e9c5b2817911a202bc57f80e51d2102ce05a807f11820cac44f8117077a044c0b588df108213ec293853b04322d94139824d079e0b841a9804717060d0421c87a701650f3e11c86b281672dd41708b83057a0cfc05985470c7909ce03f88c10a7e0b8405a84fb06a60cac44f85270a762d94319811304322dd408b8047118a21042ff83e1086e10e43e287a704e6105419f87b307460834001823d0b62085441081bb043a0f3c46a43a396ea16dc5aa83a3146110565ba8b83125a08f40958b5515fd0f864e4823f0682273a1a9cc5905b70d0c17e41bb85c22cd45c181bb086e0fcc3e285b70292269210cc1f316f5045e464811718090706417823d0d4d045e29f80b50226182c0b588df10820e0408b8ddb0b861be424384fb0e7210d40dbc50709fa1ea208bc1130cae192c05a838100fe230429f816b11be231442082e110ae2ed408b8739086a06cc10f878b0f3a1dac623411787022ed427d848707c211c40a487a0822702d404a80470a7e11f403f88c1118a210446c870711aa0b3c46f875f05c2045c464822b0c120cac42b8bb5113e044c0d9821f0b6e1e4474b83ab036e192439c800d09f6149c29d80b1090e2d9402f84710c66105401941b795e6127a08bc8d9016a11f40238707059e237c3af8095036e044c08b41b791b202d423e80470e0e0b3c46f875f0656227c0db8739001a149c29d846506a62d920dbc07f11820b8405a870711aa215c195889f11b211f402382cf11be1d7c462866b08421ebc0be88d1001a271c524832701620eec10c82da823b04740db85510381196e1c5802b004e054a2bec047059d044e26782030e72108429886d7093903565bb857d0af6044c24480d5025518f6126875c8c731b2c15387748c6b1934398866109a906463df83f2831f06440c7814c8c3b14bc1db460d8e5a1bfa174c2e91c29175e36685d70d95179635f8d2a8bbb0ba462b44198b8228c204bc46f09b20284038809710a605c220ac419082a0f4a2ebc0c10ee9)) (q (ReplayFast.packedGroup 6 0x18a438286c100221d8c181866d0cf219fc3dc858d10721d642b5856d0c9e004c01284dd1ace0f8a181c7630d51003e3808705001e13743608011065a050e44d8047130d003e0398763001e18a404f87030e02050c360801107d600941968814828700ec27383b90c2212ac1ce8764801f1d8c24c8629093611845448811001e14bc29881430b1e0b745574143818a032c1f580250771003e3b18499093611843148a891022027c404871b0e061c1438b875905720a24062861707d60fb46b380250dca003c1818142902302bc2ae833c90131d8c52a8498900b221c02389468933201436080110e1e01644fe8499100a1b04008870f00b2202418c8d4e9013201436080110e1e016400b8809063221b4447480988fa20143b1880706321c0c25448078bfa190a402c76319aa1b04008870f00b211143808d8a8c9f007432740ed88e603b424447fd91c223b4023887e895312a44bf47f9871214fa3f2c1ef0d5d1f7e5ec85cb143a171c32b84530b5a105235cc3ab04d23b0c484464f8036004c35c883a8c8716a42df44a98c862432219c1d30e710e6625483988053193c014438f871e00a21cfc43300510a06140839e88931124014450f8a1e00a2332c665005110ae21580288fb7216401447d9900e00a2119c23300511f563fe80288d531aa40144231846200a20cfc19f00510e661cc8028807b00f401447d38fca00a2183c307005118fe31f80288bb7176c01445e78bce00a230ac6150051189e31380288fa32c0c014439d85020e72045c281011516562ca802881ef03dc01447cf8faa00a23e1ccb500510c3e1878028815702ac01445d98bb200a228cc51900511eee6db80288f6b374c01441b9837200a21ebc3d7005104de09b8028846b08d401447af970200a23cacb0500511a1614086848f031e040144035806a00a2157c2af00511e4e6bc80288a831504014478795fa00a23bec7cf00510a1e14380288a87150c0144775924a00a23b6c8ff00511da653b802882bf057c01447658efa00a23a8cb9f00511c4638880288e9f1d44014474d959e00a239fca7500511c36386802880fb01f4014407b80f600a213bc27700510a36146802885a30b44014408d8502023213dc27b005119ce33980288d1b0a04346468b85021a2a041c083005109e613c802885330a640144089811200a2043c0870051020604080288d0f1a1c0144237850208da14bc29700510a7614e80288cdb19b4014467f8cfe00a233ec67d005108be1178028845308a401442d785ae00a216cc2d900511cb629384a8822f014c08b47198b5221a237ac3890f391ba615f80a48dbf015c59646bf847223aa278c4fb0745007e00f89108437086c014427584ea00a214ac2ab055a2e0a12cc1bf04b1062614a802880d70b4c13480750222091c03587c882e704d447040d78a961c9427886c70bea2f5c2c087ab0312035c0b941718e461fe206ec16f01ba05c2084ca9d02121d72173c5a90d2e330c4e48455075e0b9c3f887ed0fa61e8436586cd08a20b32201c881065200a4201889d06b21f3c1958e4b10f51ad635f84350d691afe35f888087370b84302885717b21da455385c50b5a0e6a36dc12501b51b5e2ad85928d7f100c44e832b065221ec01484cf1af21ce43438e790a6236a235ac89d0d2b100c44044b9888212e435a8695156e158c62746b588821c1c44986b50c9219ec33e866b005239e429887170b521c0444c85fb0442171235ac4410e7112e622084b90d6719ac3558647189e1d5c15b855d0d4f02bc16a88608973110425c86a70eaa1b5439c46a78882151c29785310aba223c73c867b0e122234237869900761b6c42a896d110d1a6622d886a897313ec267887b0972223434a87d116ce223a34ac51f0a5639e2344cb7f00510a3e1c38b63051d1a0e335867b041519e633c8028854f1b4c15386ca876711841d94671974e00a21c1c52f070519be29084d48cbf26b4033890c8c9f080c268821b0a4214b4582884c81c703940714643808e224a2a2c88f008e25ea26ac4d50a562caa26acc29099e2d4a1d9c3c105710e3e339827b0c8d0d3e26a87df069d02e627f8de1078d02de2868c40804f112c30086ad0fd60ecc54883d10172009c05b854514a20e3a31ece1707f118763dc875c8beb37440c684368b7f0eb4635873c8a8b19542a244998ec600ec24c861d0ea90fa638e87310d961d1427d8866807f0fac51183e9019a00fa2a8c35b0641025604a875885630ac43ab43c3831a37441e1454991c22424008891700a6244a29fc5a907020e1c3bd44878222203a1c7c36f0fae0e3a05fc05d07a202fc0a84469875a25b42538475023e1ab222ac54b193111366cc844d09d6160a216c1e103e610da210c4fd090d1056243847308e21e721f0c2ad0d110f761548240869307f4432430199f6017a067c0cf08d10ba6302827c85cf1a5c1d787f10fda0b9c53f86cd0182111c248834d0ec90b9e327865f1b2632641fa427d8442172a115cda30e7107063bb819581f2376a0adc2ef01d2187c2e2850d06e904762a48392822f079c28580f905c20c04116811302ba087c50a8bd701d611542c286b50f0616fc22883dd07e5044e0ef834d023904260e7856e816b1b0450d86e88053230c0148a4a8167005c257409585ea1ee2014c707005101fe2ff8698805f) (q (ReplayFast.packedGroup 6 0x3de083802281c3042c07b407980f203844df407980f222740e78047122d07660ec810903c633ec1c8415582aa0b84178815d03821ddc10f8109048e0fbc1c8814e848f07bc67d8b2c833b0ca45c94079923a01e448b819d06560ca40118c8d040621bc3c3419d86560ca4098c21b00450406264806480f32cdc4e08bf7166e2704098870f05e6115c1238023122e1b0c19480790c921ce443e827b0f761d44323817906c617b40ce40798262115c00f8605020226241708857048e008c48b832910ee24fc10d886f028e017c4ab807503e60a145ec837b154e01e42f88996850b0dec098893f10ee08742e08aa1021209fc069882b0106010a13fc21f05c205243c585b707e61fc43de834306a6271c5c1876b075e16bc12141f385c2215c3028bb50fbe087c3c58a130c96195c3b5841480bf18141c081b3162e2ed410f81490b6e1e4402f81f3089a1e8455042478202262409882e108ae007c42b86050b6624fc43b80fb0a1632cc50a8d39146212244cb837b043e14fc2f842358b820422098c91d0262224444e413191f6245c195802306520c4c10d8a811b421c34437830702621c4441587370f6907961958022839f04044c4418189b201d468b809682ff135c01141278106296411a411d81f62f5a013c693004d042614a86cd05460a945c140e38c5a188204ac491103d024e3c68517082638ca047c3b70c49008e01181e5115d01960888075048e0b4c3e4402392b6228c03288a10046011c43d83b1117e0d643f94087823a1e72032cef91146008c23e85b3065215f445f8065000219f440c406588aa22ec4518329004611f42d9857d117e00f41708857114a20f445c8605012622c416d808f012a10d4139808704722e0c071834100c9021e451832905c2215c011847d0b6615f445f803d1172024c04a87f511460ca41708857004611f42d9857d117e00f445c8093012a10d4191810908aa22ec451804710f60ca4011847d0b6615f445f803d024e2d4c20788b90c0a025421a827305c2215c04788a900ea044404988b108de176c452883d0d1e0944043883301a605fc18380af04ce020422c821d01a20bc45ec81d708a61c54232408780ea08bc043815904ce039416182f11812122a093c4551176228c45c860508fa16cc2be88bf0046025421a827306520b8442b808f1152044401e809311620b6c2ed88a5107a13a40718239009e0eac6568547024e1d74128832303021f2c183863f015d049e01187f481c72e0c59a8341024a0c7c1f881ba812b228c023887b08aa22ec19482e110ae023c45480750046044423e85b30afa22fc01e88b9012622c430288a5107a0254139812716a6038c0e785010eb1073e19f859a836f08e402740e38046176c1d58cad16c2151c08a87550eb209fc3dc82d704ce18fc10e88330f96038c178412785c20b6c302840f0b761a1c39c84fb08462dd41f383ab195a1f9c18f81b7015b0b1465c8714812b136404a85470a6232b45a983ab0839023e011847d0b6615f445f803d1172024c458845511761814023887b114a20f41de8ae7070203bc57a80ad09f610d439c808f0c921a1c10f82a118aa2d4c1e0837c8127008c23e85b30afa22fc023887b08aa22ec39488a5107a024c4548381176a02b421a82df070502b61c08605008e09cc22581b3080a0f4a049c11100ea132413483d9083a2d4a03fc37b0be1008e4518047128a22f41948163117e10f401187b906420c8c13a85d1015e073c30e40239146011c43d8945117a0ca416b806f014202c405688a10e0e22d42d48455117617ec21e88b913920b8442b8163117e229441e8023115201fc5188bd9145e121407781bb047a2d5421b82db06a622c421a83c1098a14bc142407f8b52115445d85fb114627241708857114a20f4177821f09360e1c2e0853f0dfe122427684a300fe24b41dd8127024616dc3ce87eb01250eee452883d07e631241dd87ed012501fe1b2834300fe1ffa251c9c90bc22e0c34883430d59126e2d485fb1a56122c32b877a804716a42fd89c9077a04a45798381004608743258bb504ce08e40dd443d928a22f4451804702c622fc38388b508aa22ec19480010cfa0b6439c800d09f6117470f88a882730e04177848e815b115445d8945117a1c1c45a85fb1146011c0b188bf10f60ca441e80ad062604d439f8769109e398401280c71066027c21e8139115111ae16c8854812f025c057437d8ef21e3c274849d0f3a110c235837d07a602c402f40bd817a1b4a24cc2bf07811156380895a80671b1c01985230a96115415685f5031a026c2db8789105a06ec11e86a280670fd449e86c70c0217d4019822d126511966388cad0946316456c40e78236039c0a64457966e270443c88bf0656245a181c7511b76193a16fc51f09a9003e38786c1001e019c008400f801e038216dc12705b5005641180a2801f1c0436080110ec60c0c007832d08ad003e16f839d0606003c36080110ec6125c1db8843002a0c64315846512aa17f42df4465900e0cac19b88a905b20e7c119821b1039005618183190029115e4ca84cb10290b7e36080110e1e0cb416f43b988be14f21cec70507990c0e36080110e021c3c02c8d8a801f1b14007845708ca1b0400887630f722d7c3ab87590c9e1ac42b580ae801f1b1436080110e0a1c040a18337001e) (ReplayFast.packedGroup 6 0x188c13482c70a8e04542c181510886278a142c52f00f109fe18387b480d7134c03540d789fa035a067c0cf0dcd09de6dd802284ab08cc0114237835a008a104c2550cee26e20e4c05311f104a62938022811b1c74634408b8a4a008a02dc2770c8d006629989f880271c2400c8441001e0ac428f8707002601e415286c104fe00e448382f70032004c03c82b10e0e00e4470890704fe1ad418782070cf900e6167857d028e23b41a2832b1be6008c2a2855b0e55006600c830f065219f200cc4410562147c33882b30e12241c00980790882003c158851f0e0e09fc14282a503920ffc36081290d6a138c18784610c92016c2fb83630bf6065c104853309ee162c05785a3101e00e411b808d0032043c0454209802601e4220800f0562147c383870904fe0a9448386c102521ad4159830f0c92016c0e4828509c611841b1820906920ae2142c70908820ac428f86710616004c03c800f054a1104158851f0e0e0c3c324833d08c2164415c82b10a66004c03c8441001e1c1c13f830b05660a940e4833d08c20a141a4805b06c717dc2fd85a6867b09fc18c89470c12016a18cc27f0afa0654480430f88820ac428f873886171ad40098079001e0a9422082b10a3e1c1c360870904fe0b3c48382f7825219c2159c2b10a3e156c27c817d08820ac428f8023066a19c20e4c4410562147c0e487390dc2165c29982d483930ac428f82d50386072427c42b1802601e43418709002601e422082b10fc21ce2158c01300f2003c15284410e0e0acc17b81b50d820ac430a42b38e0e004c03c800f054a110436082b30cd61c2418782b30cd61104235830a85670c2c230801300f21104105867b0c5a0aca187c2b10652241a158c079056209fa185c01300f21104187820b0cf60c2c38482f68617004c03c830f041619ec23e857d061609fa187c01300f21104335870904fe0bdc2be830b9202004c03c800f054a0e0422086c105620c2c01180fb0e7213ec247430b8882133c33842f7920e0cac2d08738856304a411080c70d6909fe486857d12fd081e11084b6830b13142b08aba818f03e4401401b84420b8400d405b84420076692801b868e0672009c44100b6081c38480130a561c1c22d82c905ee09fc15881c90e6614bc347803b078202bc3788025097227ac2fb84a906c616a439d801b1092241c063890880371514434805880270c2c103870900b60df42208b91003a004c00d864f12420ddc1bc830f0a8e14bc2ae8e09030a2acc39e8318830b118415881848633081c1ed42b18d620ac4376430f85ee110438b837d001e0c2c5a887091242004c00e801b06f22e44327805b0eaa12bc358830f07660fec55942f780b6110417b430b80b611041854207840e016c220800f061634d2103c3190cfa08841038649154e0c6633d867500b60df42208e73061714c428f82f78c360cf2103c67b06fa110438b8531003a004c00d8379093d016e360805b0a62081c33e83291849081e220805b099a1ce202dc37d0882003c38b805b08b6119c23085870e0e106c10384c50efe1d643aa868f0d6202bc0e684f916a2382438c8e72840f1104103868f0ea9081e220805b0b0e1c1c38b8461002e116c1be800f040e244c4868b91120216a4434830b1211081e220871700b6118400b858708b60df4327830b00b611042c38569001e1c24104405b88821d64220837d0f7202841dd83990b2e075c10383491726008c25c800f1226110438b8707121a17ec2d488fd01620cfc23e80f306b21ff40a6815302420c64484868f0982178448082f700b61e6a1ddc7b908821c5c1be800f0776011c35a84d9098a081c3bf8597093a14ac1878b5107f7180c32183d38e0e39ca1ddc7b906fa11041dd84c3040e218c2cb43bb86fa11041dd870910c61ce21ddc7b9014211041be867b0cfa193c24e8349065e008a1ccc51f0a562e421bec4410d650d8e402890086330c64298855d0882173c1b18e090cf61a621b1c4410aba19ac3238757056e1a9a18cc4410ea90c3e28f852b1c1109fe220867b0a561bb416482b10e6508d61c48381046a09fa0c3cdfb122902160c3866e806f00dc0d284f3010a14f216fc307045e0622169c22f0f8505ae47088ed02d623d2152c06712250a0e187839884fb17c44774129866a16cc03c847d0afa0a9413e812912020a0c48885a901761bcc03c8065121215242a6819700a21a3c3a242838b6601e423e857d054a09f409489011222212447e8221028e0b4c17982e11462152442b80ef00ca17ec5178aa708a60e1c329828302ae1e7411e83fa80cb132403a862d09ca09a403283d90be50b4e2d9847d0afa23844888173062601d424b82d3004a184a169c31305a617ec31242d390b6171c08a837b14ae299c35b80ae84fb008c2d9847d0afa244434284cf112a24041c08609174a09f2094c3810c1216cc23e857d109223f41108bb5025209f450e85c70ca6198c07e87a90de616b420a84eb0f061d146e887ee85730cd401142a5803e00043424203801e007c38082b9054a01e4101859f05a506c612c81b1195d080e03c82df06321114387806712b6080c01481051d0d0b7e19b82d285b7080c01142d380f21c3c033891485731c3c381865e854b01e438780670d010a861f081bf0bad0a162c785730571078e007801e839f0dec27d8511092a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a3800d000a000c004801f00020d643ac4009801a011c001840300720ca400440398092013401c4009801a0cac01180050006151c004813706b21cd43ac4009800600f400680090dfa0bb42444009801a0014001804708060cac011803d00c2111c2bd860516ea0864004854710ae02b404a82c506d60cfc15682a90eb2352c18440ad801a011c00184030a9e04d204ac31f07ee0252030c5470b0a0da4030868f1545025621b86ad0b6e11c42778930807b00341958023000a011c201800909f613f428385790aee04dc302813508de153c01e82c5059631c418f864b05ca00bc365403d86d60cfc0fa400997f630f407284fb0f01000e0068005065a0cac01180470006002400f832901220b8461d803d11062fec61e80e509f6018e010871100c500f60068259000a1cec1958023015a04dc27d853b0a4e08641d18437012a17fc01e83d2826f086c01081a2815b0b8412c832b0c0a07cc42b8095015a08645508485083102b617083f3086e10e43c187ab0746206c23980ef09fa15640ba86da812b0a54056409180461ff4307823310be008409b80630cca058a004c00d000a000c2a3832b012a0964170809118762e0c1a08008812b000401183290bb21d543558e428123012c002854700021c5c12c823f0013002404880050e760dcc238846f0ab20ca440b84f10bb1024600282ef09120ca427d85d880130b8400082f10652176427d875916aa0cfc5428436800b0ec403c400385c60024002820d001a151c19580230e760ca40cf801f0122083c10982f10376096411d80950dfe073431983f10c7618dc38380030c0a25442548233046220c2001c003000a06fc55086cb07e615dc2258b3f1c010256238846f0902156410c8094839b002400284ef0e4e10e430c8507043106fe17180070006002400281f317b2114c241838704321bfc27786ac8377270c74a85c717b2120c1c386ff09de186439340918656008c2a38329033e007c171820d01221ff474a82330042087c2d6885f00c60854041809f04de0b7a048c3290a8e0cac0118b8306ca0d045c1833f041a1d743ac868f012209440dd873503471c1c0d141bb800e000c00480050c0a087c0308bd908a206ea0d1c4a90466018c41881050e2102462d88090833f00042ec87170eaa1aac3ac8e43067e08f45c14081810210bc129829c82c7027c183816283130c743e5807b05bd058e03d822f0539043e010807880c702bc3dc89ee80b3058c03c40418fc6020c52c81a5015e1d940be83b900c500e65b08134801b00343838e44801b0ca4006402184ea1542006c97f001a22340108041007216a42fd832b0046086c41f8eb900d208bc0418a59008632f413f4041801a223401c800d111a010419585db004620fc75c808300d208bc52c804304fe10941d04039807201e41958254808300e403c832b0046176c75c8233107e020c11782d314b205643f182df034a05f43ba4021879a2612006c05912fe00e403c885d065a261c01086c100261d7c33e81f1001a1ce405884fb0b02151c3aa87590e2e1a3c19f83590bf616a42f0836b11da08fc12c87968043261c01c8079004210d408787b90656008c2d080410f26081403e82bb1241043e01c807903ca10d426780410f260a6a010c987003e07c4010832b06d6008c161821b021e20fc041822f03121f440d18774821f1ecc0bd819e804300e403c860504e607c419f877d021e00841628715055a0cac47686cd00462a0432487b304fe20fa087c03900f20cfc3be81f1028e06bc1a181bf15a223b42c080e501e224e439f84fb00460c8c181872d015e1f543d9808907fa032c3ec4021867e00e4491885d07aa0cac170802302ba1ecc41f80830042087c17783ef0299008642e83d50c0a2f6451880e90042248c42e83d507e606ec518878305f203942d681510b8e08bc02b8be080730cb419481e5130e00e42678229021e02243e887c3060e0d241b8410f930e043c10d8775041619cc0e6410f8346019a01cc98703ca019c387873b0d861c1c16783290082086c0f881a300720dac16187950416102411783d680831a1c6cf403980ce07944c3803903460ca410d8443067e0d1419183210f6623b40bc8775107e1d3c18386870a761f44020842e80730ca401c810f00ce1c3c4c3873b0d8607944c3806704ba08a416182610fa2068c4904229845208bc1b6832b004605ec1938275051a0d240d442618ce609ec1eb82290399097612e89868073261c130803904bb0cac2d0403984c22fbc167897f00ce261c194825d003e181439d87390c9219cc53086870d96248434b8039032e17bc2ad872b03c909865f782cf130e0ca40f8832b0b0a160c01184fb0a8e1e4c39c86870e56248212ec0130cfa07c45278738821f261c033810f17de25fc16786090c0a17ec4a3801f002607c41b58583068a153447685e912f5043e4c3843f021e261c2d982cf03e20dac2c2858309f61d0c368801f00020674338410f930e004c00f86d30da21924347869717de25fc1678329028e176c15987e1039a09d4087833f068a23b42e98197062e17bc02a80510f6e04fc1bc825d04c201ec14e410f80ce0cac1b5802303ae068c3ea8775011206a40bc817b04fe043a0e6c321064e0734195830700461ed40bd836c856709ec32342b189b601e205dc4bd0176) (ReplayFast.packedGroup 6 0x1ba051c03f12021c0c486801111c2028c4408173092e0edc51986550961028e381890d007e240407c85cd062a0044068812f067e1c0448a83370e3a0a2c0cb80a315f2176c06e412f81a20c54381890d0ba60042068c03f12021c0c486801101a2097c51940dd8a862132068c315060a0a146f4871b1cb612ba01fc7010d0a034426e870f142201d4380803f060e03740e881c281bb0c1c0b78c85037100fe06881bf08fa1c3c508803f09ba01d438089150c5e085c1cf826b109a0374097816d190a03fa097c12f026600941258339035a02ba0e1c3070646072c0e1816e81a30044381890d0e02245432a80d10a12220407c8d2c837f28cc06880110e06167c48640d18e0224540df88e1062a0ce4342806d064636841ab8307015e0734039846300fa03420ecc685005106fe17981bf00321c0464241bf8e021a1200cc06d06460c9c15b80190eda02240df81d9004500660dd84f90032382c010406d82f205ec0be83070fa62134036808305a602bc0e6846301a108160a586e9028904160948b9081ff041407f884c84072a2c07080ae807f01d4007870309ba2954317841d07d637a401f846c840305e419141fd8b26186c0fdc1e1015d07e60e681bb0b2d07d616a8cf083e719b421541c7838e1c2c486814b0d1e02a401d8b910b521d840f584bb120221a448441c78e16243428e8021038e052c0f584bb0d1e00ec4808719121107c6056814083cb1a3c38c803a838f052c30d81450b2602b40e341d9839a1c4a0d4c0f103b1008e0d48022835706ac01141a7834e008a0f0c1fd0045073610280228393133c01141bf8a5a008a0ddc521004506e60fd802280fb01f401140838106008a082c1050045042e0858022835b080401140ff81fe008a081c103004502260448022834b14dc01141a38a76008a0bec17d004505e60bc802282f705ec011419f8e7615d20c6c73b0edd05d639d86ba80f31d7403c414b8eaa01e20a2c75900f105063ab8078826f1d6c03c412b8aba01e2093c24d00f1041e1ad807881c70d7403c40e186be01e206ac36100f103362b38078819715b403c40ad8d6201e2054c6ab00f100ee01d8078813f1d4c03c409b86b201e204cc75f00f1025e7698468812b0f0404b4091979a07e2042c2f3100101c62d483a8805300a44ad403f80e200fa03dc513051d01be268895a80d3182c58b406386de1f72030c4d90765017e238842080b31964174404d85ba038a025c4d905e9012603d87ce808f0b7422e4043801e39fa020c5b3041100362be800c807b00344834039922a004c00f40378692008a010c53100f100260a085610965000e00480210e12003402386b500061b3a010c0090656008c1948021013e01f401b827b0ce60c1c14c40378012051c02c83290656008c19680370862041c031403786520cac01180090042080403e82bb006e133c29d80030e022d4201bc00d06520cac0118009004208cc100807d0576086c0318701037204dc072810500060ff41bb8379086a0e0c39c8ea908de122c1c084f500ea0262017c43500f1008619580230012051c194802f02f202bc0108058805f00240a383230f720162004c32b00460cb4194821b00123aac0178037007200f428c84310006021201ec21b02f605e444280af010609d416f4039937a080c3dc8021108e0c8a01bc21b1d5601f4037871104020b5c0d280d102fa107c614402f8656008c196832904361004205827b0f761e540bc803680130cac011832904360cb40a1847d005e0a0c4428083001210ec13d80390152027c0bc8a81064a06943dc829080730ca4196814308fa0cac004843b04f6008c10d802f050600de442808305bd0026194832b0046086c1968143005e0a0c44280830c4e06ac0e18037018a033406582df043600bc14188850106051413d831d1852002414380e0806f086c0a1802f0506221404181ab0c4e070c16980ae805f042c0818884801316543a88a7280070ca400140058092012c59a8844800700e401b800d00120014001832b007a00bc048858103c20b8461d804705de0d9c2448b83125a2ddc10783a30f4500be0018009006e00e401e800d0656008c002804709f613f428385d9003e024409b82e1043e08943028c3b00be07cc2e085b908fe2a840848235044e01045c1892d0246124404d86ad0fe21f0401783af0bbe090a020c36506861b3401786ac807b2cc40064039806e0034004800500060cac0118047065202441708a311876039401c8c3d09f6018c4414039801a03bc07e82e1008e00e42c0818d0afe0d4c1b38b83125a00f41d187a3085a04ac11f814b072500f611d823d07e61e9406a4039801a0014195802309f612142ec813703e6007a01bc00900060034023800508060c4c09a830d152500261948037065a0034023889b0656008c10d80091d5615f4093888515c2137c0e487b306aa0d5c3f187ae806f003419687410652011c44d832b004601e4387859d043608cc01e80211d5622143f18083045e01a401b8a59035a010c0be827f084a14f2001c00d0656008c196870f008e151c001889b00721d042ce8079065200f610d82330eb20084755888506ba1f8c04181a5063a0b7a01cc00d008e226c19580230652086c75580090afa153426f8ae1024e2212004c21b1d5601e41198021110a1f8c04180410359)) (q (ReplayFast.packedGroup 6 0xf2010c06f122a1c240378915005e086c1028013003e23f4424803d0096220403d80ad0ffa0b8401081c11212240414284c1028a1fec259404b80de2454102807b01f6012c470817308de122c1c0890109b201d404a81ff1a2d0256189820301420252025c06f122a00bc03d802112120a142628217028a089c15f8399024e02cc480804b01c602ba059c3bd016500860378915005e03ec5b384fb14621ce40c281d30042051203dc02f03921ce40e9802102fa13e2037c33900f6081410d806f110202f448882b103c224040a88909076e079409b810b11c104de1708b1103ee048419f8239026e07b434d41518562086c14281c6817b220410d80110caa1814085831b017a006448040bd8216238408482e1109206244848b1103ee048419f823903f202f402b805d04c60d440d78306817b05441088351089e02f20c4c3bd021623844248285042606241d58017022a02fc4968b35067e0d4411c81f900f206bc0c980aa821704c40bf873f013606d419180af02f601f40e6884d021608da0fcc131045e050e0a1884c815b04cc39f820d0136029418b814506460a1469f4049826223f4424861f19b21cc4326821d043e08941bd837f0e421e74069884d0216020c02487c3042901be03d817f00dd01ee19c803d040a02b4158807b003d061e01d8614815b081411d8a1b122200f4394821b030e01bc440869f120218b4230846b0dde19b433f80ad172200840fc81fb0b2d01be39482db00dd08ee01e820500f701ec480821b0c0a195401e8729030e04c4036823b110203e429a8d2d1a5616e423f824185d6183211dc2db01fe069a11ac0d5015d08ce33f842e846307cc34481c2845319fc0e14227805e0a1410b859309320512111c6b5113507a6692834683c305fc15881e908c207ac0f081cd0b2202bc01080ad03e610ac33f8b908257081432c8b390256240210dc0111225068e1c086090346376a10cc10f042b06d405740cf836a043c067823683e3041c0f84209835a06e4104420d81361d42104c10f015d010e0bf84c301ee010a102c003121904ae0e4802f0e720b6c00984d90b26163c09585bb08c61a2c05781071695080638e84ff0a960762044c1a5011208da048c09117d205320fbc12105fd06d60718200819f01f4057400f8006003c15280cf03ee242448a801300a604ec47040cf89ca000c0da840103ee2454009866b000205a406741f7866e179a073c0e70f3907d62aa855314f6124433081f70c69076636383c283a302a432341cb807605020ddc003121106860018914828705ec191412f8df60e12021c043025d04f6208806280870e9411b404182f6069a018c0130d82010c09e803100820abc48a800d065e05fa018c0430c9200c209ec0430c9213ec56380430a3a06ec102806180262452021c013056206840e580ad027a13cc28e81bb00c2050c09e851d0086004c0c3413d83961b6432086d50342118415880430852004c6148aaf03d61364490864f0279072e0d08461056207d409580e3026d038607081408343068433c86c103a2072c334842904121c2c49041d180820cd40dd41cb8342010c11186788343010c214864909f6004c10a82190342072c32082091ce5072e0d0821512fe25341588217131a083439e854703950686158804303b206840e841d9802613ec3248043042a086410d894703b219b4111c3310279076610d82b10852088c0ec8ab28447085410d801309f619240218219085219041048ab28437004c27d86490086085410c822307020cdc10d42238c9213ec63285cb0442086e10487da843325544d589870c120e046324217850a052a10ac17f0a3a085419c82ae83a300ec0e8421582fe004c10a833b135508560bf801308521a34319864106760ac4021864900261b04439893b12aa074400b85a90426265458783ad10d22a9c10782ab0d4a088c41487bf0f06090423b84a484270a1429c420d85620742021c013001e26f4106833700850836009800f137a082619c81ba840b0034197867882870ccc0a141d989e6052a0e8c169029605042b181d51019072e158814a8387193c5c841bf86fe1ab20dec337122901ee48683810022244c32a860910920f2403d877303471ea42e1418989760a142594185805e06144868221086506160718107015e008428f801308161ce4140820509f2176c0c4416f89920092062c33f170608e417980e3015e1c2448a8337190a004403e8023035a06ac14480c50636155c131402380fa008a0b6c68f0bad0586081810b109904ce04d8140825f03dc082c17f0929037e32a80b7078e17e419b86cb08a217e436685a90212352c166823d0f9a1f146698600802300441ce40dd82f62132068c1a30209013e13c884c807f05ec3dd401180221c3c381890d007e2404213804f14222204380891501f20e040de40a387de24b45688090809f1c0c486803f12020e0402785a900221c043038914809f013c05182e10e06243401f8901084e0e0400888fd10920584380891504be1954182871b1bd2034444080f9066e0ce46a88a3110ae144c281821d043e037418381790ac20c8c0e884b281bb099411c82ff023231543ce40d1922a097c0c2868503b20c1c1cf404f807e2404381890d002224241db80df11021c0448a825f0caa2bcc0b08889009e354412584fb0782) (ReplayFast.packedGroup 6 0x6e0088003040a245400d86948043011c1028015003e088400882050006245434a8001010200ba00ac01f000601840238021003e000c48a816900a223840cb831300290146424820504420044029890900ca24040d9819c8043007c0018915005e0044009800111fa2124102814704422a9c32486630ca628dc5db837b120218b403a8021088601440b98d1b1925014610280110bf601cc2d482e1146203bc24184850dfe15fc0ab806f1b3501361a58390808f00440338406807f19541e386051bca03d4052403b927a199a00ec00500ed004600e8335002100861f6816f07cd007603f8021008e01e4440803f00220814110803b122201ec32c801c807700bc04c8881044221240d9890100a22384040803b03960134070823481032a9c32480c680a3081c4404047807e1c24102801100f2088447e884900fe008401e8047122201ec32c8b85120201d46a9805917b21714088837b070e0e242d685f1121202044708313032e09ac1e78050810328c40778086808f00f4102801100f201fc01f80210132088442481b31202011c01d81cb009a052c0ea8107015d011e04c8221154e192439c804701a207c405480af01c6050203fc003043501e6194801080bf0544480403f8d0a0042016c38100be319428381a28023000c0168021040a086c01f801f17f219f40c385fb0102220400888e100f21af404d8133022a1a3c1df831080230084102802d007e02044408bf9003e19f40c38a1b00220bcc18d807f03ce03c40a98a3100ae087404282628103007c5fc808111c205cc24b808b196600ba045c67d0e72034409480d481032fe400f867d030e286c03f802f01f628544018381043a240403a862d010a099a03fc67d17f21ce406880a9071d00fe016802f040a0084016803f043623f442480f900ee01fc2858cb30d7a285411680eb18b20e2410f86dc80ff212447e821b00ee23840a380798262026c09b820d04320c8c0e980a7038501de07c860502a900fe0108205005a220401f88e102e632cc0954073871208945174069835a06e4057404595ce03f4024403f8436181447e8849008a00fc28580fb0912123c0508a30807f220401f813101fd00fe440884911fa086c170885700922404098803f109a020c11781590e9a2e4406880bc807f00fc0854045909223f410d888105c2215c0248901008a142c65980fb091e01fc4844045808a2202024c605070206cc5da805f00d2087c0a487790f421e3c1804045826203fc0858673024d00b60018021040a24540a280451436007c10d80cf028e245419c802d0bee17ec21385e7120201240d2808b03850126039801100f2238418d826d04d61fdc0fc402d8672051c50d801f009224043168073005a13ec27f80790e5e01da03cc20d026e08645c8825700fa19fc15a4077828e004442488e106360b840e2815d014900b64808073003e18b40988a1b08fa00b43248077041a04dc10c8b9104ae01f40d282b480ef0044470831b05c209ac04f810f013900b6326890100e6007c3168011078e336430f802d038a018c18d840f041a04dc0e1407380e60862024c339009213ec3978077041a04dc10c8b910cfe117c0404077828e012439784ff0a1a13ec008831b028e2384170815d077a0ce442480a5043a01e403b867f0cda070c0be84f90a8e0334484812119d901e62f38078814b056c6f24079807605a4170884904da099411c824b170607dc703833f12120dd403c85c3019603341bd80af172201f4064823280930ef419c813100921924052809b041a04dc19182191722029e0bd816307f902960988147002223f4470831b05c2057404f8077045e21340bd821910160c8a03bc29d052e01f404180a700ed027e0b4803b0dd6110c2bf854700f20cfc071810705f61afc057404580420044360859d043608143028915019e051419c80c51202011404d820d02661cfc0fc868f043202941df82d7090d0116424821b08fa02cc28689010caa0f1c19c81470c0a004447e88e106360b84084815d008a16a42e180630e3e1a4406f404591c2051c08880ab1212188c134863d013e0112055c849162207dc19f823903f20504055868f035e175a059c655078e181466c861f0c9a00b403180b3088e07bc0ef86390da50316010821b067204c410286550c0a051447e884908960a9c365868f026623840c084fb0282052c0ea8107018a02bc0bd831d00fa0b7c4264181889619541e386050b0a336432681ef03be06fa0a2c21b027b057c01e40cf922a0ce40a28881027a033c01e415180ca2422067c01f019e06940458b910eda19b40e840cf81ee033a0a2c13d007a245419c888101ee195410d860504120864067808905ae01f427d808b0eda32fc2a0413d922a057c10d4137813609da06ac0a90282052c06a856e824f049c159413581a21ce2095c131041a03fc085c0d1019f082406740bd82fa06aa059c3c70b0a193409e8cd8815b0f1c30f85cb0b8a14342d587d70cb5028610f87f880f701ec10240958a520b22037c23d0f390086001802080970f0409a83130301008604a806f1102008410d8205007a012c009801f0cb2181411081e88097012c48a406f80de02560108709037901ee302801e80870b6c021406f807a00840258915066a004c00f802104360814110812a80970cdc010402f8e12))) (q (q (ReplayFast.packedGroup 6 0xb610280110c0a03cc34b8a5d198601cc1d58029068e1ddc10f8d2b0d961fe41bd84430dc61b7c1f240298dee0b8c172828b05521692012cad1185a05c43ce4019826200b2004c01100ce00240188729004a07ac005832d10923214009817f00520062016c237092a069c041817b06ed009601680250063000c71c402d800638e410d8009040a1814008870f0caa002c56384fb06721a5442480130bb605840178037039a0a7c168824b04ea00b4470831b006212ec4848df3067e0d340b683de8063125428d837702f61c4a016c00b005212ec016402f846e069c04180dc805b09d412783551a7e0c92014c1970e521c3c00886c1031a0ce410286050caa002c1f4868f0e7e17bc02a81fd095a151c6ee83168027081400886050caa1c7400585a90d2e35ac1508bdc8013007c004802d0006130c03a8875072e002c0098028805b002401680258672010a004c02d00120094001800b06720062012c003003e00b40f18011054a002401782f30c5a07ac230800b05b2004c47e8909004a065c2ed8c8502fe00c401a833f02850096008871d040a16a42fd802507c60dec51785c30c92194433086eb0d1e36742f08745041e154c12283dc805f08143b385fb0b5218b40f5846100160b6419c817f00620cfc3a8802f0756178c11c8311006a04fc09883788063004438e800b1b3a1d2434785470b3200dc1248030805f07ac67e83e30ab6095a004c011005a078c152801f0012010402880110d2a08142d48003005d0106001800b05b2016c00885db09761c7447080410672305402c833f064610340bd8179015e0de4233807d1269016e00b800300b312ec008871d11c212d460a8a01149101461db81bb0006004434a816911c20b840db81f6805f240448488e1075a21a4090802e80830ce403040098022078c152802d0016007c16c800900b2023c0cb800b02d20b6425d800300a20ce42ed817f006a2134081804080b30bcc00886950e3a081423e85a90bf605dc02c81bb000623f4480833910d20e141d686a10d3a024c563866100b6154c0fa83f5017e24f4086405b875a1ec44b684a708ea047c1a7405980b2004434a80170e3a002c25d84b5095e04542a3855b0f62374419f8003067202443a880e50112070a02cc2050bf600442d48177002e1c742c4855f095e017c19f835706aa06ec6ce8749015e00dc350869d01620ccc47e81f4801300440f182a5005a007c004813b00b2023c25d80950386147436b4059803e00b40f18011054a00240cb800b05b201460058339006e096c018c35500b10026008869500160b6438e820508fa16a42fd801702ee00c400481bb000623f44808339075a2c3c43482ab0d1e1a740498ac70c921984376844307a201740fa80968013004400584bb012a002425a84af0a8e156c3a281c30d1e19b40f9846700b61eda018c011040a17ec00b85a900160b6438e805100be0cfc1ab83551b3a1d24057868f0a8e119c061842b046200c427c831d0a81017e10285a9001606ec001890106722c3c434803704721a3c02cc2750581014600580110976002425785470aca156c3a2868f0dda07cc114402f894e1d0c3cf402d800600e2015c011040a0b840ae85a90bf600ac27f850d0e5e2a9c0ad85c3043e018c68c869d02322bbc6c4402b85c2004438e82050b521bfc563864d0cc208040ec83f51b2611ec3d6874305f9006e00080150022003e006800b02bd000601e8015003e0044006800f003600ac0058011040a245434a867d000203e4115402b840a0e0400f8849005a192448a81730002346c57a401b801e002c008800d1436005400f801b0016286c00f8011122a240434a867d000203e402880b50056200a00dc011040a002c48a890111c205cc33e800100ea18b4189854d016a1974135868f0bf608e41e58744801f00440068015003e0bcc002800f005a192400d402d840a1824016401b840a0bcc00281b3122a000439c84fb0271003e008800b001a286c00d8395005e0bcc00880050016245434a800f0cfa000408b8134805f0bcc00880050016081448a89010d2a19f40008117010202d4015c73901a20874322829680370044029800d00be0044029800b001a286c10285fb0b520044006800b122a2404484867d000201d431684c9016a1a3c3d685e1075608e45788266802b0044006821a80170cdc0058205002a08845c28003033a2452005c00b000600bc48a400b8036002c001890100063284032820504420054360806f00f6004432c802b03d21a52015c111032e11f40b984c709b201d41898af104d60eac6c3863080170814110801500de28c4072833500b20dec005819d12aa261c0f581048017081400a86c100de01ec1108659002217142d68a3100b200ac08489f505c22b246a980f901de0e6c00587850f821e9c12182bc8037000c480820500de005432c8221154e000c48a8111003623840cb802f002a004403786c100f6081432c8ad309260e9c484401b840a01bc00a865900220884553800300a6006c48485f106f60162037c01100cf019c10d4065840a354c00a4061881a00da028c0f303ce142c0cc404781b2053200ac3350029008670381190486060c0c84015866e000c00f80610042005400f8047003600440018915001e1a54470800102d2034439c87090c9200f41da86b90631) (ReplayFast.packedGroup 6 0xb9407482f1043a0a7414b8083009d001e00580090e1e00440cf86150d1e096c00481a10022002c04689090bb6367419f83170f6e04fc0b1884c800b000401e8709000a081400685fb0b5206840048011000200f4003832d158e1a5447080531212170c25f81ce800b06841028655001a17ec2d480110e3a1c3c004819f000200f400f801b0d2a0014397800312ce014c17089090dfe00641de8385002e1b1c00e83e103b6151c70d401d802200240298001170624b4291823d01b2066a00cc2050cc2194432480110012002c48080b50d1e1eb46c98d88801b06840048011000200f400d8695065a006442488e1122201ec029890900d6003448040198022006c34a8001007a03dc0d0800900160cb44708053121217ac25f8019081a01a200dc1a1000f000c002800711c1004e1028011001216a42fd81770e3a13fc286872f154e01c40ad821f0482077400987450f62374434e834e802b04bc0ae401380120044000854d0af2011c0cd40078022002438e82050002014c08982e102ba001c2d485fb002600ac37f801509fe14343978aa702b6087c0cd81191c0e05340c1823f0af21ab434e8744802b0b84008871d040a00242d486ff000200ac0ae8113158e193401086610232381c23c8183047e1ab2003c0090046001c00d84ff0a1a1cbc102860900220024170815d0226014c38e8001003a087c17785b50dfe00540cd401d840a004400482e102ba014c0008a3101d20dd409685c90ee21fa41c5401b840a0044170815d158e00842de80e91461001e011820500220024170815d0226014c000801b000e008427f850d0e5e02941ba821f02920072010c2050022002438e800b158e19343308032800f00240088007023200841a5892c80370b84008820500120574089802509fe1434397815b00360292012c20500220024170815d0e3a002c563864d0cc200cc10080e9023218040a687e51259008e102801100120b840ae811300a61c743028655017202dc006803f05de006e10f801a803b1e143b8401b80120044007801582320534496814f03de0132007c001040a0dd468c85c2801b004438e8009040a195422580b9021202dc0d880270d950006004847d001e000400482050036007417980f9001a142c5dd8a150d7a08b41c48c590ae100361028011002a0024302801b001611f40078147003a0e5400680f902ca212406b86c1006e091c0f483191a56087c11285b900461cfc666838d0d96175c1df86cd0aee34340204023840a0044004816501ae006c0ef8024803b006c0088015040a0024360847d001a23f400e816a80370044004801b08fa0034659802305e605cc34a4023802a0814302801b0012004428580fb16361b1c247837b09121be40b28cb315ca047460c8c3d01da0014666831f0e8e0f841a5887f04fa239a00dc01b05e6004400a8205001211f4006800b109223f434a8173008a216c480811500ea0c4c3b48a5701fe01a40b3401b8036004400a820500121814360847d001a002c00288fd0d2a05ac02982e110ae2424024890105ce01d408884c904d2040457883d9083a020c3a6820a8037003c008847d001a245200ac47d0029003e008871d08fa00241028cdf003500260088009001a086c004803d0022008c004800e8047002c01480110012003448a81c90046088c16d803080470044004800d005a23840058029122a072401c884911fa00d439f8037063201b401184a1064500de102800b0eee1bf456e8389007500d60088009001a00b4470800b00521cfc01b402d802200240068039005224540e4800b006a00b41118031826203fc017402d802208143028009001a0b8442b884911fa03e43bb8d2b00620e1c5ad802c806b00441028605001200341708857109223f401481d705b600dc34a829f01f20d1c3bb8b2d043e33ec05140318052004410280f903d20b843cc85e4805b08140758605006a08b2014c02d00220024006884911fa00f410280fb067200e4302802905c228c464380310526010c5ba803480870044102872508e2123437f4031802200240068205007a00b419c80390c0a03ec01482e1190e28c442488fd0a0a14540c58031006a11cc06d8115024a2424262804310e23522021c2050b822ed201ac205043e00440a485b70f3a1e84349817117a61b2c06086ae80630b84102860500220024006884911fa00f42d4869714ba272401884730bba036c391812305f204943008bf30e9500c610285a9043e002c00881490f3a1f1c3d0872304e2263a014c011040a002400688fd007a002c470817306262b9c5108901071201d402582d104921124135821d02220bc40148a5c805b0044004800d109223f401e820500161a54079833900721b043028031032a0c646f28d2b044a087c2dc83870352238439f802d032e0104282847f006a0bac37184c10dfe242439180e68083212447e8b7515fe2d6c3ce89090c6605d42ea4035802200240068205007a23f44248695067200e4302803101e63794112821f005a0c6469583870b72141423f82eb031e1bfc08a87230f3a0b1c08d8908805b0814004803d0022003447e88490d2a0ce401c8605006206540798de5044a087c0d48d2b06321a5c52e802d0ff21b2c36684c118c6030415189090d92063a018c6570c961ddc37e82e305ca318c56e85050de9)) (q (ReplayFast.packedGroup 3 0x125c2a683c50e89001e0028009032e2124006801103421c741028001007a002c34a8ac709f613fc28685db02c200bc0eb8007001e0054052815b043a07740a68153022a015c02e8317067e0a246ce8267199a05a4488400f840a00440048ac70a1a13fc4248001007a02b4480821f044a0bbc007814d022a046c1fc8908800f081400480110d2a002c0cb81a10e3a000401e85f70c1201ec2708901000e02ec33f89090386298c0be8a48801b000c10280050c92068432a801f000e17ec2d4800b00120b64330865100221c74387819f05e600643978385001a1a5420b8172801b002c424864900120044102803301a6) (q (ReplayFast.packedGroup 2 0x1409e40018e0e0002003c703000100163858001800200f40028709190900160088067000a000c47e4005800200f438481a1065a003400881a10e3a00141798009040a002c0038aa7043a003c0b983130a9a3acc5ee89010a1e2442007c0110d2a004c5634007801200440d0871d000a0bcc0cb800702e6) (ReplayFast.packedGroup 0 0xe000400189128003000434281a10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375787 : (runProg 6 (evenMask 217) (s2375787,get4 s2375787 0) p2375787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h93 h96 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2375787 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,Z795,(R u101 Z1892 101),Z2653⟩,⟨⟨Z289,(R Z3945 u96 96),Z289,Z289⟩,Z1076,Z2124,Z2796⟩,⟨⟨Z470,(R Z4067 u96 96),Z470,Z470⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2333,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u93 Z641 93),Z4135,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1726,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,(R u26 Z882 26),(R u101 Z1934 101),Z2685⟩,⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1132 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2824⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2359,(R u57 Z3111 57)⟩,⟨⟨Z693,Z4151,Z693,Z693⟩,Z1759,Z2484,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z938 u20 20),(R u101 (R u71 Z2000 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z344 7),Z4000,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,Z2254,Z2859⟩,⟨⟨Z538,Z4102,Z538,Z538⟩,Z1558,Z2378,Z3227⟩,⟨⟨(R Z728 u143 143),Z4167,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1821,Z2560,Z3505⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3923,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1014 84),Z2054,Z2770⟩,⟨⟨(R u65 Z424 65),(R Z4035 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2272,Z2901⟩,⟨⟨Z588,Z4118,Z588,Z588⟩,Z1598,Z2414,Z3293⟩,⟨Z768,Z1861,(R (R Z2616 u59 59) u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z808 u96 96),(R u101 Z1899 101),Z2661⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2800⟩,⟨⟨Z481,(R Z4071 u96 96),Z481,Z481⟩,(R (R Z1389 u89 89) u123 123),Z2341,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z653,Z4139,Z653,Z653⟩,Z1732,Z2463,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z891 84),(R u101 Z1939 101),Z2690⟩,⟨⟨(R u71 Z330 71),Z3968,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2201,Z2833⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,(R u30 (R u26 Z1511 26) 30),Z2366,Z3158⟩,⟨⟨(R Z702 u94 94),Z4155,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1763,(R u57 Z2490 57),Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3909 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z948 84),Z2026,Z2753⟩,⟨⟨(R u71 Z367 71),Z4005,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1197,Z2258,Z2875⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,Z1563,Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z740 71),(R (R Z1839 u44 44) u164 164),(R (R Z2566 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3928,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1020 84),Z2059,Z2780⟩,⟨⟨(R u26 Z443 26),Z4039,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1251 57),Z2276,Z2907⟩,⟨⟨Z594,Z4123,Z594,Z594⟩,(R u30 Z1620 30),Z2421,Z3301⟩,⟨Z773,Z1868,Z2639,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z821 1),(R u37 Z1906 37),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z305 7),Z3953,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1112,(R u122 Z2155 122),Z2807⟩,⟨⟨(R Z491 u90 90),(R Z4075 u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1393 u89 89) u123 123),Z2345,(R u122 Z3089 122)⟩,⟨⟨(R u30 Z671 30),Z4143,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1749,Z2471,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z903 84),Z1958,Z2694⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u71 Z1163 71),(R Z2218 u105 105),Z2841⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,(R u30 Z1515 30),Z2370,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z710 7),Z4159,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1788,(R u57 Z2503 57),Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3914,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,Z2031,Z2758⟩,⟨⟨Z386,Z4009,Z386,Z386⟩,(R u84 Z1209 84),Z2263,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4110,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R Z1577 u29 29),Z2392,Z3247⟩,⟨(R u71 Z748 71),(R (R Z1843 u44 44) u164 164),Z2594,Z3550⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,(R (R Z1044 u5 5) u29 29),(R u57 Z2070 57),Z2786⟩,⟨⟨(R u26 Z452 26),Z4043,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2299 u173 173),Z2911⟩,⟨⟨Z598,Z4127,Z598,Z598⟩,(R u37 (R u1 Z1672 1) 37),Z2432,(R Z3313 u96 96)⟩,⟨Z777,(R u37 Z1876 37),(R (R Z2644 u113 113) u123 123),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u37 Z1911 37),Z2681⟩,⟨⟨(R u7 Z316 7),Z3957,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1126 u94 94),Z2181,Z2813⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,(R u84 Z1440 84),Z2353,(R u122 Z3094 122)⟩,⟨⟨Z683,Z4147,Z683,Z683⟩,Z1754,Z2480,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u37 (R u7 Z1974 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z340 7),Z3976,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),Z2855⟩,⟨⟨Z529,Z4098,Z529,Z529⟩,(R u30 (R u26 Z1519 26) 30),Z2374,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u7 Z720 7),Z4163,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1814,Z2551,Z3491⟩⟩,⟨⟨⟨Z152,Z3919,Z152,Z152⟩,(R u84 Z1005 84),Z2050,Z2766⟩,⟨⟨(R u1 Z402 1),Z4013,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1221 84),Z2267,Z2889⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R u93 Z1592 93),Z2408,(R (R Z3260 u123 123) u125 125)⟩,⟨Z759,Z1851,Z2607,Z3603⟩⟩,⟨⟨⟨Z284,Z3938,Z284,Z284⟩,(R u93 Z1054 93),(R u57 Z2083 57),Z2792⟩,⟨⟨(R u26 Z456 26),Z4048,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1358,(R (R Z2325 u105 105) u125 125),(R u57 Z2926 57)⟩,⟨⟨(R u93 Z628 93),Z4131,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u101 (R u65 Z1698 65) 101),Z2439,Z3317⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),Z2648,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,Z797,(R u101 Z1895 101),Z2655⟩,⟨⟨Z290,Z3946,Z290,Z290⟩,(R u30 Z1085 30),Z2126,Z2797⟩,⟨⟨Z473,(R Z4068 u96 96),Z473,Z473⟩,Z1373,Z2335,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u93 Z644 93),Z4136,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,(R u101 Z1936 101),(R u84 Z2686 84)⟩,⟨⟨(R u71 Z322 71),(R Z3965 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2829⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2361,(R u57 Z3116 57)⟩,⟨⟨Z696,Z4152,Z696,Z696⟩,Z1760,Z2485,Z3424⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,(R Z940 u20 20),Z2011,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),(R Z4002 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2255,Z2862⟩,⟨⟨Z540,Z4103,Z540,Z540⟩,Z1559,Z2380,Z3231⟩,⟨(R u71 Z733 71),Z1822,(R (R Z2562 u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨Z178,Z3924,Z178,Z178⟩,(R u84 Z1017 84),Z2055,Z2772⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4036,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 (R u26 Z1244 26) 57),Z2273,Z2903⟩,⟨⟨Z591,Z4119,Z591,Z591⟩,(R Z1604 u96 96),Z2415,Z3295⟩,⟨Z769,Z1865,(R (R Z2618 u59 59) u179 179),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z809 u96 96),(R u101 Z1901 101),Z2664⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1106,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2802⟩,⟨⟨Z484,(R Z4072 u96 96),Z484,Z484⟩,(R (R Z1390 u89 89) u123 123),Z2342,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u30 Z662 30),Z4140,(R u30 Z662 30),(R u30 Z662 30)⟩,Z1734,Z2468,Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z894 84),(R u101 Z1940 101),(R u84 Z2691 84)⟩,⟨⟨(R u71 Z331 71),Z3969,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2205,Z2834⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,(R u30 (R u26 Z1512 26) 30),Z2367,(R u30 Z3167 30)⟩,⟨⟨(R Z703 u94 94),Z4156,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1765,(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3910 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z950 84),Z2028,Z2754⟩,⟨⟨(R u71 Z368 71),Z4006,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1202,Z2259,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,Z1571,Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z742 71),(R (R Z1840 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨Z182,Z3930,Z182,Z182⟩,(R u84 Z1021 84),Z2060,Z2781⟩,⟨⟨Z444,Z4040,Z444,Z444⟩,(R u30 (R u26 Z1293 26) 30),(R u37 Z2278 37),Z2908⟩,⟨⟨Z595,Z4124,Z595,Z595⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2424,Z3304⟩,⟨Z774,Z1869,(R (R Z2641 u113 113) u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),(R u37 Z1907 37),Z2678⟩,⟨⟨(R u7 Z306 7),Z3954,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1118,(R u122 Z2157 122),Z2808⟩,⟨⟨(R Z492 u90 90),(R Z4076 u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u84 Z1428 84),Z2346,(R u122 Z3090 122)⟩,⟨⟨Z679,Z4144,Z679,Z679⟩,Z1750,Z2472,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z906 84),(R u37 (R u7 Z1962 7) 37),Z2700⟩,⟨⟨(R u7 Z336 7),Z3973,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),(R (R Z2219 u105 105) u123 123),Z2843⟩,⟨⟨Z523,Z4094,Z523,Z523⟩,(R u30 Z1516 30),Z2371,(R u122 Z3195 122)⟩,⟨⟨(R u7 Z713 7),Z4160,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1791,Z2541,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z998 84),Z2033,Z2760⟩,⟨⟨Z387,Z4010,Z387,Z387⟩,Z1212,Z2264,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4111,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1579 u29 29),Z2394,Z3257⟩,⟨(R u71 Z749 71),(R (R Z1844 u44 44) u164 164),Z2600,Z3551⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3935,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1047 u5 5) u29 29),(R u57 Z2074 57),Z2788⟩,⟨⟨Z453,Z4044,Z453,Z453⟩,Z1341,(R u101 Z2304 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z4128,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u37 (R u1 Z1677 1) 37),Z2434,(R Z3314 u96 96)⟩,⟨Z778,(R u37 Z1879 37),(R Z2645 u123 123),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1913 37),(R u84 Z2682 84)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3958,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),Z2183,Z2815⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,(R (R Z1443 u90 90) u96 96),Z2354,(R Z3103 u123 123)⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,Z1756,Z2481,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,(R u101 (R u71 Z1988 71) 101),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z341 7),Z3977,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),Z2250,Z2856⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,(R u30 Z1520 30),Z2375,Z3211⟩,⟨⟨(R u7 Z722 7),Z4164,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1817,Z2553,Z3495⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,(R u84 Z1007 84),Z2051,Z2767⟩,⟨⟨(R Z410 u137 137),Z4014,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1224,Z2268,Z2892⟩,⟨⟨Z581,Z4115,Z581,Z581⟩,(R u93 Z1594 93),Z2409,(R Z3262 u123 123)⟩,⟨Z762,Z1852,Z2610,Z3604⟩⟩,⟨⟨⟨Z285,Z3939,Z285,Z285⟩,(R u93 Z1058 93),Z2086,Z2793⟩,⟨⟨(R u26 Z459 26),Z4049,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,(R u57 Z2927 57)⟩,⟨⟨(R u93 Z631 93),Z4132,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1712,Z2444,Z3318⟩,⟨Z785,(R u101 Z1889 101),Z2649,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3701,(R u1 Z10 1),(R u1 Z10 1)⟩,Z799,(R u101 Z1896 101),Z2658⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,(R Z1099 u150 150),Z2135,Z2798⟩,⟨⟨Z477,(R Z4069 u96 96),Z477,Z477⟩,Z1384,Z2336,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z647 u69 69),Z4137,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1728,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z884 26),(R u101 Z1937 101),(R u84 Z2688 84)⟩,⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2830⟩,⟨⟨Z509,Z4086,Z509,Z509⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2362,(R u57 Z3117 57)⟩,⟨⟨(R Z699 u94 94),Z4153,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1761,Z2486,Z3425⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,(R u84 Z945 84),Z2022,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z365 71),Z4003,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1191,Z2256,Z2863⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,Z1560,Z2381,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z736 71),Z1824,(R (R Z2563 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3925,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1018 84),Z2056,Z2776⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,(R u57 (R u26 Z1245 26) 57),Z2274,Z2905⟩,⟨⟨Z592,Z4120,Z592,Z592⟩,(R u30 Z1608 30),Z2418,Z3296⟩,⟨Z770,Z1866,(R (R Z2619 u59 59) u179 179),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R u101 (R Z1904 u69 69) 101),(R Z2670 u20 20)⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1108,(R (R Z2142 u58 58) u170 170),Z2804⟩,⟨⟨(R Z489 u90 90),(R Z4073 u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1391 u89 89) u123 123),Z2343,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨(R u30 Z664 30),Z4141,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1735,Z2469,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,(R u101 Z1941 101),(R u84 Z2692 84)⟩,⟨⟨(R u71 Z332 71),Z3970,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),Z2214,Z2837⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R u30 (R u26 Z1513 26) 30),Z2368,(R u30 Z3168 30)⟩,⟨⟨(R Z704 u94 94),Z4157,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1773,(R u57 Z2497 57),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3912,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z952 84),Z2029,Z2755⟩,⟨⟨(R u71 Z369 71),Z4007,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1203 u20 20),Z2260,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4108,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1572,Z2388,Z3245⟩,⟨(R u71 Z745 71),(R Z1841 u164 164),(R u122 Z2582 122),Z3546⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3932,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1022 84),Z2061,Z2783⟩,⟨⟨Z447,Z4041,Z447,Z447⟩,(R u30 (R u26 Z1294 26) 30),(R u37 Z2284 37),Z2909⟩,⟨⟨Z596,Z4125,Z596,Z596⟩,Z1659,Z2427,Z3307⟩,⟨Z775,Z1870,(R (R Z2642 u113 113) u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z833 u145 145),(R u37 Z1908 37),Z2679⟩,⟨⟨(R u7 Z314 7),Z3955,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1123 u94 94),(R Z2165 u105 105),Z2810⟩,⟨⟨Z493,(R Z4077 u96 96),Z493,Z493⟩,(R u84 Z1429 84),Z2347,(R u122 Z3091 122)⟩,⟨⟨Z680,Z4145,Z680,Z680⟩,Z1751,Z2473,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,(R u37 (R u7 Z1971 7) 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z338 7),Z3974,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1167 71),(R (R Z2220 u105 105) u123 123),Z2845⟩,⟨⟨Z525,Z4096,Z525,Z525⟩,(R u30 (R u26 Z1517 26) 30),Z2372,(R u122 Z3196 122)⟩,⟨⟨(R u7 Z714 7),Z4161,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1799,Z2545,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3916,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1001 84),Z2034,Z2764⟩,⟨⟨(R u1 Z389 1),Z4011,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1215 84),Z2265,Z2886⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,(R u93 Z1590 93),Z2401,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z751 71),Z1846,Z2604,Z3601⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3936,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u93 Z1051 93),(R u57 Z2076 57),Z2790⟩,⟨⟨(R u26 Z454 26),Z4046,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1353,(R u101 Z2311 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4129,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u37 (R u1 Z1678 1) 37),Z2435,(R Z3315 u96 96)⟩,⟨Z779,(R u37 Z1880 37),(R (R Z2646 u113 113) u123 123),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,(R u101 Z1932 101),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z319 71),Z3959,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),Z2185,Z2817⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,(R u93 Z1487 93),Z2356,(R u57 Z3106 57)⟩,⟨⟨Z687,Z4149,Z687,Z687⟩,Z1757,Z2482,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u101 (R u71 Z1997 71) 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z3978,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z2251,Z2857⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,(R u30 (R Z1524 u29 29) 30),Z2376,Z3225⟩,⟨⟨(R u7 Z723 7),Z4165,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1818,Z2554,Z3500⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,(R u84 Z1011 84),Z2052,Z2768⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1227 84),Z2269,Z2893⟩,⟨⟨Z584,Z4116,Z584,Z584⟩,(R u93 Z1595 93),Z2411,(R (R Z3263 u123 123) u125 125)⟩,⟨Z764,Z1853,Z2613,Z3610⟩⟩,⟨⟨⟨Z287,Z3941,Z287,Z287⟩,(R u93 Z1067 93),Z2117,Z2794⟩,⟨⟨(R u26 Z460 26),(R Z4065 u96 96),(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,(R u57 Z2928 57)⟩,⟨⟨(R u93 Z635 93),Z4133,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1723,Z2450,Z3319⟩,⟨Z788,(R u101 Z1890 101),Z2650,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,Z802,(R u101 Z1898 101),Z2659⟩,⟨⟨Z292,Z3948,Z292,Z292⟩,Z1103,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2799⟩,⟨⟨Z479,(R Z4070 u96 96),Z479,Z479⟩,(R Z1388 u89 89),Z2340,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z652,Z4138,Z652,Z652⟩,Z1729,Z2462,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u20 20),(R u101 Z1938 101),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2832⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2365,(R Z3129 u29 29)⟩,⟨⟨(R Z701 u94 94),Z4154,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1762,Z2487,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z947 84),Z2025,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4004,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,Z2257,Z2869⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,Z1562,Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z739 71),Z1831,(R (R Z2565 u58 58) u178 178),Z3521⟩⟩,⟨⟨⟨Z180,Z3926,Z180,Z180⟩,(R u84 Z1019 84),Z2057,Z2777⟩,⟨⟨Z441,Z4038,Z441,Z441⟩,(R u57 Z1250 57),Z2275,Z2906⟩,⟨⟨Z593,Z4121,Z593,Z593⟩,(R u30 Z1609 30),Z2420,Z3298⟩,⟨Z771,Z1867,Z2626,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),Z1905,Z2676⟩,⟨⟨(R u7 Z304 7),Z3952,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1109,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2806⟩,⟨⟨(R Z490 u90 90),(R Z4074 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1392 u123 123),Z2344,Z3052⟩,⟨⟨(R u30 Z668 30),Z4142,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1737,Z2470,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z902 84),Z1957,(R u84 Z2693 84)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R (R Z2217 u105 105) u123 123),Z2839⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,(R u30 Z1514 30),Z2369,(R u30 Z3178 30)⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,Z1787,(R u57 Z2499 57),Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3913,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,Z2030,Z2757⟩,⟨⟨(R u71 Z370 71),Z4008,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1205 u20 20),Z2262,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4109,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R Z1574 u29 29),Z2389,Z3246⟩,⟨(R u71 Z746 71),(R (R Z1842 u44 44) u164 164),(R Z2590 u113 113),Z3548⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3933,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u57 Z2067 57),Z2784⟩,⟨⟨(R u26 Z450 26),Z4042,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u30 (R u26 Z1305 26) 30),(R u37 Z2290 37),Z2910⟩,⟨⟨Z597,Z4126,Z597,Z597⟩,(R u37 (R u1 Z1666 1) 37),Z2430,(R Z3312 u96 96)⟩,⟨Z776,(R u37 Z1873 37),(R Z2643 u113 113),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),(R u37 Z1910 37),(R u84 Z2680 84)⟩,⟨⟨(R u7 Z315 7),Z3956,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1124 u94 94),Z2170,Z2811⟩,⟨⟨Z494,(R Z4078 u96 96),Z494,Z494⟩,Z1430,Z2351,(R u122 Z3092 122)⟩,⟨⟨Z682,Z4146,Z682,Z682⟩,Z1753,Z2479,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3870,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z915 u90 90),(R u37 (R u7 Z1973 7) 37),(R u37 Z2708 37)⟩,⟨⟨(R u7 Z339 7),Z3975,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),(R Z2221 u123 123),Z2850⟩,⟨⟨Z526,Z4097,Z526,Z526⟩,(R u30 (R u26 Z1518 26) 30),Z2373,(R u122 Z3201 122)⟩,⟨⟨(R u7 Z716 7),Z4162,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1813,Z2547,Z3488⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u84 Z1004 84),Z2049,Z2765⟩,⟨⟨(R u1 Z392 1),Z4012,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1220 84),Z2266,Z2888⟩,⟨⟨Z576,Z4113,Z576,Z576⟩,(R u93 Z1591 93),Z2404,(R (R Z3259 u123 123) u125 125)⟩,⟨Z758,Z1849,Z2606,Z3602⟩⟩,⟨⟨⟨Z189,Z3937,Z189,Z189⟩,Z1053,(R u57 Z2080 57),Z2791⟩,⟨⟨Z455,Z4047,Z455,Z455⟩,Z1355,(R u101 Z2317 101),(R u57 Z2925 57)⟩,⟨⟨Z626,Z4130,Z626,Z626⟩,(R u101 (R u65 Z1692 65) 101),Z2437,(R Z3316 u96 96)⟩,⟨Z780,(R u37 Z1885 37),Z2647,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3757,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z873 26),(R u101 Z1933 101),Z2684⟩,⟨⟨(R u71 Z320 71),Z3961,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2188,Z2821⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2358,(R u57 Z3110 57)⟩,⟨⟨Z691,Z4150,Z691,Z691⟩,Z1758,Z2483,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u101 (R u71 Z1999 71) 101),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z343 7),Z3979,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2253,Z2858⟩,⟨⟨Z535,Z4101,Z535,Z535⟩,Z1553,Z2377,Z3226⟩,⟨⟨(R u7 Z725 7),Z4166,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1819,Z2557,Z3501⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3922,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1013 84),Z2053,Z2769⟩,⟨⟨(R u65 Z418 65),Z4016,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1232 u96 96),Z2270,Z2899⟩,⟨⟨Z586,Z4117,Z586,Z586⟩,Z1597,Z2412,Z3292⟩,⟨Z765,Z1858,(R (R Z2615 u59 59) u179 179),Z3612⟩⟩,⟨⟨⟨Z288,Z3943,Z288,Z288⟩,(R Z1072 u69 69),Z2122,Z2795⟩,⟨⟨Z467,(R Z4066 u96 96),Z467,Z467⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2332,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u93 Z637 93),Z4134,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1724,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3320⟩,⟨Z791,(R u101 Z1891 101),Z2652,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375787 ok2375787)
