import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2165092 : Store4 := (node (node (node (node (node (lf 548899) (lf 132503030833321) (lf 1892515) (lf 3391869)) (node (lf 29138736029715) (lf 106115691405487) (lf 62129856946225) (lf 117658213859356)) (node (lf 10671579287) (lf 15906480325) (lf 3293443) (lf 117660629778496)) (node (lf 783718705347707014) (lf 6376087579) (lf 3440955) (lf 783718705347707014))) (node (node (lf 1122439) (lf 1387137825643986964) (lf 925737) (lf 12080021511)) (node (lf 117110136348821) (lf 12953575613) (lf 1666398940255895602) (lf 123156577386536)) (node (lf 35736342700049) (lf 53331750363153) (lf 3244303) (lf 116561655005256)) (node (lf 102816082665643) (lf 53332555702301) (lf 3244363) (lf 102816082665643))) (node (node (lf 42334217805837) (lf 1581225) (lf 8389533805) (lf 16107233392)) (node (lf 1261025489527685140) (lf 14228750533) (lf 2072701) (lf 138550008840236)) (node (lf 2886000675) (lf 51132995625029) (lf 3326235) (lf 16912449615)) (node (lf 8707709974640019669132) (lf 139103053717661) (lf 3277149) (lf 8707709974640019669132))) (node (node (lf 2214731785) (lf 139101174472891) (lf 1957999) (lf 117657945423896)) (node (lf 51129237069837) (lf 12175328519692063703106) (lf 1720444884832141406) (lf 12482797626)) (node (lf 2751766533) (lf 122060220711062) (lf 3178801) (lf 131956428636256)) (node (lf 35737416622121) (lf 140202833862815) (lf 3260783) (lf 35737416622121)))) (node (node (node (lf 2483101701) (lf 132503030800529) (lf 195720318058532) (lf 3539325)) (node (lf 15944596496389) (lf 140200686117023) (lf 132507192107217) (lf 138548935098396)) (node (lf 14966841503) (lf 647239) (lf 3416479) (lf 138551351017536)) (node (lf 26940786663433) (lf 14832853147) (lf 3375425) (lf 26940786663433))) (node (node (lf 1122313) (lf 1387137825643986964) (lf 7449976939) (lf 12886007872)) (node (lf 2080579607) (lf 869299194305052832) (lf 7986798679) (lf 139649252048936)) (node (lf 106113677910173) (lf 132505178579145) (lf 3358995) (lf 131954818023496)) (node (lf 1053944579064422562) (lf 68725718556701) (lf 3211601) (lf 1053944579064422562))) (node (node (lf 139271) (lf 1531963) (lf 8389500973) (lf 17046757502)) (node (lf 1269787) (lf 963883583378350214) (lf 1711436586065690716) (lf 12080144436)) (node (lf 1400995) (lf 1531274456545771540) (lf 3391779) (lf 117661971955796)) (node (lf 3288719399) (lf 53332690034775) (lf 3318163) (lf 3288719399))) (node (node (lf 5436219409) (lf 103916399599773) (lf 69826438324327) (lf 138548666662936)) (node (lf 10478164982626875768844) (lf 1794255) (lf 140203773386943) (lf 116560715481146)) (node (lf 88253503491431971867082756) (lf 1761481) (lf 3424565) (lf 138553901154406)) (node (lf 62125695672361) (lf 8265145767599913156766) (lf 3457393) (lf 62125695672361)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 130857387475110) (lf 3441023)) (node (lf 46730922074117) (lf 1144019871287591070) (lf 132507124760752) (lf 102265856147496)) (node (lf 53328528793629) (lf 1695943) (lf 3514795) (lf 14362001475)) (node (lf 11879653543) (lf 53332555817045) (lf 3506497) (lf 11879653543))) (node (node (lf 22541666230281) (lf 170427658059798) (lf 1941739) (lf 14227767303)) (node (lf 5838725143) (lf 1613893) (lf 8389615723) (lf 11543273516)) (node (lf 123708011454621) (lf 132506252353681) (lf 3375385) (lf 14228774996)) (node (lf 11068532859376786292772) (lf 123709890977949) (lf 3424597) (lf 11068532859376786292772))) (node (node (lf 1302673) (lf 11585104749883086422042) (lf 132507057873069) (lf 98966247473176)) (node (lf 10404368998033204142098) (lf 5436416071) (lf 16980476092) (lf 116560312827956)) (node (lf 29140078338083) (lf 120960574849172) (lf 3326247) (lf 138552693194836)) (node (lf 7449468967) (lf 69825498701855) (lf 3440993) (lf 7449468967))) (node (node (lf 14027202705) (lf 106115557073053) (lf 140203907735787) (lf 98966515908636)) (node (lf 8117414157133615939732) (lf 5436448837) (lf 140203706269886) (lf 131953878499386)) (node (lf 1368103) (lf 1745049) (lf 3359031) (lf 139654889193596)) (node (lf 62126769446953) (lf 1585320401457348688) (lf 3424627) (lf 62126769446953)))) (node (node (node (lf 73735) (lf 417827) (lf 7584145481) (lf 10201653272)) (node (lf 46732801187861) (lf 21475368992) (lf 974899) (lf 11274936360)) (node (lf 35736342732825) (lf 53331750395977) (lf 3326217) (lf 16912449603)) (node (lf 32438613270563) (lf 53332555767885) (lf 3227975) (lf 32438613270563))) (node (node (lf 110511187435657) (lf 170432221462550) (lf 68727060930667) (lf 15033171975)) (node (lf 18143619768341) (lf 5704884293) (lf 8523833435) (lf 117659287601196)) (node (lf 8265006124671490523280) (lf 6107603027) (lf 3522841) (lf 15435874383)) (node (lf 130303739125901) (lf 139103322218701) (lf 3408215) (lf 130303739125901))) (node (node (lf 1695903) (lf 104466222637210) (lf 132507057627309) (lf 109961363914776)) (node (lf 120409073885339) (lf 12101424440460528091144) (lf 139104060407996) (lf 131953475846196)) (node (lf 24741763391493) (lf 12618104422856248672278) (lf 3195179) (lf 131955757547606)) (node (lf 16040452263) (lf 105785658228184424664121374) (lf 3391845) (lf 16040452263))) (node (node (lf 3422724115) (lf 139100905971885) (lf 140203773452463) (lf 109961632350236)) (node (lf 1302559) (lf 5167947789) (lf 3227907) (lf 109964048269376)) (node (lf 6912532515) (lf 1008923978503880856) (lf 3506487) (lf 6912532515)) (node (lf 132503030849709) (lf 1585320401323032608) (lf 3449251) (lf 132503030849709))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 1925283) (lf 3416479)) (node (lf 46730922074131) (lf 106115691405471) (lf 7584210993) (lf 123155772080156)) (node (lf 12819095707) (lf 13758931085) (lf 3326211) (lf 123158187999296)) (node (lf 1384489) (lf 6107586587) (lf 3506491) (lf 1384489))) (node (node (lf 1237127) (lf 169328347856932) (lf 598057) (lf 12080701492)) (node (lf 116560313385109) (lf 106115691421873) (lf 8523800679) (lf 126455112319016)) (node (lf 53328528744465) (lf 62128917192721) (lf 3260687) (lf 117661166649416)) (node (lf 102815948431523) (lf 68725987057693) (lf 3260747) (lf 102815948431523))) (node (node (lf 9887797112474236461060) (lf 1581209) (lf 68727060930637) (lf 16912449543)) (node (lf 1261021641035644936) (lf 1630279) (lf 1711436586065690716) (lf 139649520484396)) (node (lf 10699336765825203077155) (lf 51132995624981) (lf 3391773) (lf 16913129596)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 3211615) (lf 8707709976289488437388))) (node (node (lf 3288473609) (lf 103916399665325) (lf 69826572574827) (lf 123155503644696)) (node (lf 51129505521677) (lf 1695949) (lf 1720444884832075870) (lf 109963645616186)) (node (lf 29140078338053) (lf 1761493) (lf 3309873) (lf 138553498501216)) (node (lf 62126769446959) (lf 140202699612375) (lf 3285391) (lf 62126769446959)))) (node (node (node (lf 4630585349) (lf 132504104607889) (lf 1892455) (lf 3359103)) (node (lf 29139004497941) (lf 140200551866543) (lf 132507124990160) (lf 139648446742556)) (node (lf 1318945) (lf 778319) (lf 3449251) (lf 139650862661696)) (node (lf 26940786647049) (lf 14967070875) (lf 3408193) (lf 26940786647049))) (node (node (lf 22541666164741) (lf 169328347742228) (lf 7315742763) (lf 13422362631)) (node (lf 47830836387863) (lf 565315) (lf 974951) (lf 98967589650476)) (node (lf 123705863954589) (lf 132506252353741) (lf 3195157) (lf 138551887888456)) (node (lf 1417261) (lf 105180088500219139439820828) (lf 3342673) (lf 1417261))) (node (node (lf 253969) (lf 1414162721943142426) (lf 7315497005) (lf 85772107743256)) (node (lf 32437673631771) (lf 1035941177416278150) (lf 208915598770268) (lf 109963242962996)) (node (lf 1351717) (lf 1531270608053633044) (lf 3309861) (lf 123159530176596)) (node (lf 7449485359) (lf 69825498701915) (lf 3342687) (lf 7449485359))) (node (node (lf 11879456909) (lf 139100906021037) (lf 69826438324271) (lf 139648178307096)) (node (lf 88521223397517) (lf 1925327) (lf 17114710238) (lf 117660227125306)) (node (lf 95119098552483) (lf 1761433) (lf 3473717) (lf 139653412798566)) (node (lf 35737416605713) (lf 1843297) (lf 3482023) (lf 35737416605713)))) (node (node (node (lf 4630683653) (lf 3557187619) (lf 925799) (lf 3506559)) (node (lf 46732801155093) (lf 1581121) (lf 132506990543024) (lf 105564391079976)) (node (lf 35736342749209) (lf 1827023) (lf 3547567) (lf 15033172035)) (node (lf 792726454291169416) (lf 68725987057755) (lf 3522881) (lf 792726454291169416))) (node (node (lf 40133852274697) (lf 170432221560870) (lf 15906726059) (lf 14228185172)) (node (lf 84023517438318590189256710) (lf 46734412161093) (lf 8389615707) (lf 109962706092076)) (node (lf 123708011454609) (lf 8265082710607389065360) (lf 3408153) (lf 14362001487)) (node (lf 11068532859376786292748) (lf 139103053766869) (lf 3490133) (lf 11068532859376786292748))) (node (node (lf 1433745) (lf 11585104749883086422042) (lf 139104127639725) (lf 102264782405656)) (node (lf 10404369013426501148690) (lf 4899528713) (lf 16980345020) (lf 117659824472116)) (node (lf 3020202019) (lf 1761367) (lf 3375401) (lf 139652204838996)) (node (lf 12819243183) (lf 69825364451415) (lf 3490145) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 139101174472877) (lf 140203907735783) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 140203706269886) (lf 138550948364346)) (node (lf 2751782947) (lf 1843401) (lf 3408183) (lf 2751782947)) (node (lf 62126769446929) (lf 1585320401457348640) (lf 3506547) (lf 62126769446929)))) (node (node (node (lf 188423) (lf 417811) (lf 7584145449) (lf 10469212167)) (node (lf 46732801122309) (lf 175926222913568) (lf 1007699) (lf 13892911144)) (node (lf 53328528777241) (lf 62128917192781) (lf 3178765) (lf 17046683715)) (node (lf 58827831877675) (lf 68725987057749) (lf 3490121) (lf 58827831877675))) (node (node (lf 110512261177481) (lf 1581237) (lf 8389501035) (lf 15033491552)) (node (lf 13745439023113) (lf 46734412128261) (lf 8523833403) (lf 123156845821996)) (node (lf 1335331) (lf 5704933395) (lf 3195163) (lf 15436734566)) (node (lf 6936768500368374268044) (lf 123709890863261) (lf 3424599) (lf 6936768500368374268044))) (node (node (lf 1695919) (lf 855787295844155546) (lf 139104127393965) (lf 10201194520)) (node (lf 119857371906203) (lf 14027399367) (lf 2089087) (lf 138550545711156)) (node (lf 3020234789) (lf 12618104419007622332438) (lf 3309867) (lf 138552827412566)) (node (lf 16040583343) (lf 105785658223678075989245982) (lf 3424613) (lf 16040583343))) (node (node (lf 1812127763) (lf 139100905971869) (lf 9372022478413690945710) (lf 10469629980)) (node (lf 2080595991) (lf 7315628109) (lf 3252619) (lf 12885549120)) (node (lf 6912598055) (lf 1794139) (lf 3522871) (lf 6912598055)) (node (lf 132503030849705) (lf 123710025212113) (lf 3187075) (lf 132503030849705))))) (node (node (node (node (lf 1335431) (lf 132504104607917) (lf 892997) (lf 3441021)) (node (lf 29139004465171) (lf 140200686117051) (lf 62129856716849) (lf 126454307012636)) (node (lf 14966579355) (lf 15906611405) (lf 3350935) (lf 126456722931776)) (node (lf 26940786663461) (lf 8255135771) (lf 3522875) (lf 26940786663461))) (node (node (lf 1368199) (lf 169328347856916) (lf 7583899689) (lf 12483354682)) (node (lf 1237015) (lf 12953575601) (lf 8523800663) (lf 131952670539816)) (node (lf 53330676293657) (lf 101553901283135817486237712) (lf 3293455) (lf 123158724870216)) (node (lf 129205167055019) (lf 68725718556749) (lf 3342667) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 1384601) (lf 68727060930605) (lf 16912539772)) (node (lf 1261025489527685128) (lf 56630687899719) (lf 208915598884972) (lf 102266661453876)) (node (lf 11476967587) (lf 46734814781461) (lf 3490077) (lf 17046683727)) (node (lf 1433647) (lf 8265136760400524181660) (lf 3244383) (lf 1433647))) (node (node (lf 5435957257) (lf 103916399665309) (lf 69826572574823) (lf 126454038577176)) (node (lf 10477894764999764770828) (lf 1794253) (lf 1720444884563640414) (lf 12482895930)) (node (lf 3557138469) (lf 15101255881) (lf 3375413) (lf 139653010145376)) (node (lf 35737416605737) (lf 140202699612319) (lf 3309935) (lf 35737416605737)))) (node (node (node (lf 2483134469) (lf 7084346957107568115856) (lf 7449927719) (lf 3383707)) (node (lf 46731190542357) (lf 140200551866527) (lf 132507124990128) (lf 94569274638376)) (node (lf 18144022470681) (lf 909391) (lf 3457285) (lf 13422362691)) (node (lf 3288670217) (lf 122060556427418) (lf 3440961) (lf 3288670217))) (node (node (lf 40133852209157) (lf 103366241058964) (lf 7449960491) (lf 13422878792)) (node (lf 5838675991) (lf 581699) (lf 974935) (lf 102266124582956)) (node (lf 106113677893777) (lf 132505178579089) (lf 3211543) (lf 139651399532616)) (node (lf 26941055131661) (lf 105181121531399715726917660) (lf 3375445) (lf 26941055131661))) (node (node (lf 9961593105864873607174) (lf 1414197357163462698) (lf 68726792233005) (lf 92369177608216)) (node (lf 32437539397651) (lf 1035945575865442438) (lf 139104127525053) (lf 12080242740)) (node (lf 24741763391523) (lf 12544200348022960848916) (lf 3227943) (lf 126458065109076)) (node (lf 3154468903) (lf 69825498701911) (lf 3375457) (lf 3154468903))) (node (node (lf 11879456905) (lf 139100906021021) (lf 69826438291503) (lf 92369446043676)) (node (lf 121506572230805) (lf 1925339) (lf 17114710206) (lf 123157785346106)) (node (lf 99517145063587) (lf 1843413) (lf 3506485) (lf 138554572243056)) (node (lf 62126769446957) (lf 53332690051153) (lf 3359091) (lf 62126769446957)))) (node (node (node (lf 4630814725) (lf 3557187603) (lf 843849) (lf 3539327)) (node (lf 29139004465157) (lf 175926222913568) (lf 1007735) (lf 11274838056)) (node (lf 53330676293663) (lf 1958095) (lf 3383707) (lf 15435874371)) (node (lf 1400875) (lf 53332555816989) (lf 3547567) (lf 1400875))) (node (node (lf 40134926082057) (lf 170432221560854) (lf 16040943787) (lf 14362001415)) (node (lf 86871620378758) (lf 5704851525) (lf 8389615675) (lf 13892943916)) (node (lf 8265006124671624773784) (lf 8855378520966094717072) (lf 3424537) (lf 14362992726)) (node (lf 11068532859376786243596) (lf 139103053766813) (lf 3539285) (lf 11068532859376786243596))) (node (node (lf 1302663) (lf 105016045559963) (lf 139104396091597) (lf 105563317338136)) (node (lf 102815008792731) (lf 5436416069) (lf 139104060407996) (lf 123157382692916)) (node (lf 3557072931) (lf 52232641470487) (lf 3424553) (lf 123159664394326)) (node (lf 16040452267) (lf 69825364418591) (lf 3514795) (lf 16040452267))) (node (node (lf 1543675923) (lf 139101174472861) (lf 140203907735727) (lf 105563585773596)) (node (lf 8117414155484147122316) (lf 6241755205) (lf 3187075) (lf 139650460008506)) (node (lf 3154452519) (lf 1843353) (lf 3424567) (lf 3154452519)) (node (lf 91882494582086001678942224) (lf 12986944728738600452128) (lf 3539315) (lf 91882494582086001678942224)))) (node (node (node (lf 319495) (lf 3959840803) (lf 6912811049) (lf 11274616839)) (node (lf 83417800140907063963435012) (lf 175926222913568) (lf 1007667) (lf 116559507521576)) (node (lf 53328528777233) (lf 53331750395921) (lf 3162383) (lf 13422420040)) (node (lf 58827831861283) (lf 53332555767837) (lf 3162443) (lf 58827831861283))) (node (node (lf 24740957921293) (lf 1482921) (lf 7315742765) (lf 15436144742)) (node (lf 18143619768329) (lf 5704818693) (lf 8255266875) (lf 126455380754476)) (node (lf 2617548835) (lf 6107619411) (lf 3244315) (lf 16107044943)) (node (lf 8707709976289488486564) (lf 139103322218653) (lf 3490135) (lf 8707709976289488486564))) (node (node (lf 927837191354318982) (lf 103366643761306) (lf 1080994218401956012) (lf 13892780056)) (node (lf 1286173) (lf 936859236700815496) (lf 14093884496544902529118) (lf 139650057355316)) (node (lf 29139809902597) (lf 12618104422856248573974) (lf 3391789) (lf 139652339056726)) (node (lf 1450033) (lf 140202833862875) (lf 3457381) (lf 1450033))) (node (node (lf 82814444134824463330082835) (lf 139100905906333) (lf 1974385) (lf 13892812828)) (node (lf 6375596055) (lf 15906513101) (lf 3260675) (lf 13893107776)) (node (lf 88859811084653856798556166) (lf 6376104027) (lf 3359035) (lf 88859811084653856798556166)) (node (lf 132504104607919) (lf 1013431976714698912) (lf 3219847) (lf 132504104607919))))) (node (node (node (node (lf 1327238) (lf 132503030833297) (lf 565285) (lf 3506557)) (node (lf 46732801122323) (lf 140200686117039) (lf 13577312605488510795824) (lf 131951865233436)) (node (lf 12819095703) (lf 663631) (lf 3391749) (lf 131954281152576)) (node (lf 2751782949) (lf 14967087323) (lf 3350935) (lf 2751782949))) (node (node (lf 1630343) (lf 1387137825643986964) (lf 1925227) (lf 12885426183)) (node (lf 1677910035) (lf 12953575585) (lf 1040503) (lf 138549740404776)) (node (lf 53330676293649) (lf 101553901350691461298487312) (lf 3326223) (lf 126457259802696)) (node (lf 1053937981860438178) (lf 51132995575837) (lf 3178833) (lf 1053937981860438178))) (node (node (lf 112711552966797) (lf 105565197238424) (lf 8389501005) (lf 17046683655)) (node (lf 1261025489527668744) (lf 98531217785703672605851654) (lf 208915598884956) (lf 105565196386356)) (node (lf 1351843) (lf 1531274456545771588) (lf 3359011) (lf 17047347326)) (node (lf 3288719403) (lf 1826911) (lf 3277151) (lf 3288719403))) (node (node (lf 3288604689) (lf 139100906021045) (lf 69826572574767) (lf 131951596797976)) (node (lf 10478164982626875818004) (lf 1925325) (lf 14093884496544902529118) (lf 13893058618)) (node (lf 3557072901) (lf 1843415) (lf 3391797) (lf 131956831289446)) (node (lf 26941055115281) (lf 140202699579551) (lf 3342703) (lf 26941055115281)))) (node (node (node (lf 4630618117) (lf 434227) (lf 6912794663) (lf 3408255)) (node (lf 29138736029701) (lf 864796144299262110) (lf 1085498367919390896) (lf 98967321215016)) (node (lf 35736342749213) (lf 1712335) (lf 3482023) (lf 14227767363)) (node (lf 10920688686960707141640) (lf 1810525) (lf 3473729) (lf 10920688686960707141640))) (node (node (lf 40134925950981) (lf 3422871575) (lf 16040960235) (lf 1695879)) (node (lf 5838659603) (lf 680003) (lf 8523849851) (lf 105564659515436)) (node (lf 123705863938193) (lf 132505178546321) (lf 3277079) (lf 14227767375)) (node (lf 59926672416781) (lf 139103322218715) (lf 3391829) (lf 59926672416781))) (node (node (lf 1187975) (lf 1414197357163462682) (lf 139104396091627) (lf 94568200896536)) (node (lf 50031738724379) (lf 1646665) (lf 16980476124) (lf 13893009460)) (node (lf 29139809902627) (lf 1531274456545656852) (lf 3260711) (lf 131955623329876)) (node (lf 7449468971) (lf 53332690001951) (lf 3408225) (lf 7449468971))) (node (node (lf 11879587985) (lf 139101174472885) (lf 110620845065368920025317422) (lf 94568469331996)) (node (lf 6936696433977169445004) (lf 128657491869900) (lf 17114579134) (lf 126456320278586)) (node (lf 99517413499043) (lf 1745097) (lf 3522869) (lf 139654083887216)) (node (lf 35737416572945) (lf 53332690051105) (lf 3391859) (lf 35737416572945)))) (node (node (node (lf 78582687194285503361908741) (lf 483379) (lf 843817) (lf 10200743943)) (node (lf 46731190509573) (lf 21475369008) (lf 974931) (lf 109962437656616)) (node (lf 18143888220177) (lf 1712209) (lf 3178761) (lf 16107044931)) (node (lf 32438747504683) (lf 68725718605909) (lf 3211591) (lf 32438747504683))) (node (node (lf 79791760605864921497911300) (lf 1396180759026647062) (lf 1941613) (lf 14362402902)) (node (lf 1253401) (lf 46734143692805) (lf 8523833451) (lf 116559775957036)) (node (lf 8265006124671624741008) (lf 5839167571) (lf 3490073) (lf 15033172047)) (node (lf 95119232770189) (lf 139103322218709) (lf 3359063) (lf 95119232770189))) (node (node (lf 1433735) (lf 104466222637226) (lf 139104396091565) (lf 10201096216)) (node (lf 120407194837147) (lf 44535120437257) (lf 139104060407996) (lf 126455917625396)) (node (lf 29140078370853) (lf 12618104422856248672326) (lf 3457321) (lf 126458199326806)) (node (lf 12819226791) (lf 105784551419033653416149022) (lf 3539297) (lf 12819226791))) (node (node (lf 1812111379) (lf 103915996946589) (lf 140203773485287) (lf 10469531676)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 3195139) (lf 12885450816)) (node (lf 6912548903) (lf 1646745) (lf 3473719) (lf 6912548903)) (node (lf 97318524526761) (lf 1585320401457250336) (lf 3252619) (lf 97318524526761)))) (node (node (node (lf 581639) (lf 1482805) (lf 925769) (lf 11275395112)) (node (lf 99516339658901) (lf 175926222913568) (lf 679987) (lf 117659019165736)) (node (lf 53330676293661) (lf 62128917192777) (lf 3211535) (lf 13893173320)) (node (lf 10994736874783114616866) (lf 68725987057741) (lf 3195211) (lf 10994736874783114616866))) (node (node (lf 24740957888517) (lf 1482905) (lf 68726792478765) (lf 16107044871)) (node (lf 18143619751945) (lf 13691846853) (lf 8255135803) (lf 131952938975276)) (node (lf 2885984291) (lf 1744981) (lf 3277083) (lf 16107823216)) (node (lf 8707709976289488486540) (lf 139103053717709) (lf 3539287) (lf 8707709976289488486540))) (node (node (lf 1187857) (lf 106115557187741) (lf 1135037413930401964) (lf 116558433779736)) (node (lf 18143888236557) (lf 876611) (lf 1720444884832141422) (lf 105565599039546)) (node (lf 3557105701) (lf 14967038151) (lf 3457325) (lf 126458870415456)) (node (lf 35737416622125) (lf 140202833862871) (lf 3211631) (lf 35737416622125))) (node (node (lf 1220629) (lf 7084401006900703232156) (lf 7584211053) (lf 116558702215196)) (node (lf 12819112095) (lf 14832738501) (lf 3285391) (lf 116561118134336)) (node (lf 127005338443943) (lf 6241869851) (lf 3391803) (lf 127005338443943)) (node (lf 97318390276241) (lf 1925351) (lf 3375485) (lf 97318390276241))))))
set_option maxRecDepth 524288 in
private def p2165092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b41ac45238a46013246bc3a911ad20861cd84c68b2b024c3dc44f789ee000a2c2c5950b0915f6306857c80df01bc410491587ba13ba051c0a301ed07e610381f900b9244e0688250922315943eac60d0fa9243e043879e921b051c00345df8136167e06884f9800613e429e42e185c211bc2cf85fd0bbd242e1c384ee921322a4112485f8f7a08aa2b4c85f098d04e609c8568920f11c4276490582be1932481c473082124061ea83d30ffd23fe239848c8f0718343c148d78132235a47ec0990f2523ee25784c68a47178c29148f989be05c4230841091ef081413882a891eb083c4404139827220aa479c6ed0dea0f3437548f188e612422b7c5950ade1e4a477c171046523b619b834891d70c54188841091d318f400348d5895e2352473c025004e1042472c28504be096415480d510d9238e10787cc91c3083c3e54823862a0c3c24845b38b66208c26548df898e237624d834691b70cdc1ad48d98932125c46548d7844a23562b48139098d10d621a81a682d705ac0d181ba91a70cf41e4835691a3181426148cf895e1382466c4ab0ed51806256875c8a13142430048cb844a23263ec8348918f164c14c48c58746131a2d2c5a505c1230e45388c18f520a6245fc093117522f644280c49177031c29bc5370baa15b411248b98ba20fe245bc39b069122d610b829511671ea445348b189360d22457c0a9014e1e7a456c15f104d22ae11388a9893e0d2242fc85f0691229e05684ad0469229641185368a73110426245358bf214d2289c5130a71147e28f804c8aaf1f7406345158a2a12b405687828a1f143c2ab45558bf21552451c08d112122863fc83f8913f0c7c1fc45a18b420b823f9c11905311f6e3f988928b5f1f6c2d7489d87de030244dc1250181226604c8897873a224a44ac2b51039224e15a834e9123046c447c035018d2236049834a8b47170427fc2e109fe168a445c175046522262ea8536910f0304442c2950f4b1e9429a488384221f32440c4ab02ee08ca43fc4b5098a1ec414b487d8036007411b47f1893a12643f8487b87660d4243cc093045516de30685b690ef0e2406d4875901219d2439c471089e122a305c60b0c1a15920fdc1fb00b921c6200800690df11cc275486d841607f402e486b850e13b22cec32f00b913d627a859d05c121a625784c4827317e43024135826a014409c486780c6018414e44e58126089424f834a89c7139424a84e290cb12ec126486389321274270486188ea07ec248485f8c0a16c62fc85b090bb129c11a485b8346095a42cc49d098d215e21b84d68a8b167c17045118a221512114c21104512156145828d00b9214e1ef84ee90a3035412e484f83460972141c281050521361e684e083ef07dc02e484b8782212613684d2908f0ef42694845877a210e13d84d285ff0bfc1604841878220fe13a84d2907b0a1c144805c90770d2c2d985110ada209a41cc7d90695100e20182ee9033115c40c483784e6134a41ac27902de08b22a1c6030a8520ce13c84d988ae1362418c437071e133a417c20108ae124a17fc30105fe133a3f5c58b041e1faa3cec47309d9159e115879d0acd20b62578449098920ae25a84c69053126c2634827841e089a412c2c105b90a0e141805c90471754303482183a603fc02e455f8bd6157a2ecc6030bb1142628485cf07f1207e40d86a4903b0cdc1a5481b88ae134240cc27309a1205e239866a902b14b429dc5fd0a751576301855c8c83190400347f387f21fcc2d748138c46001a408c2950442203e3c0858a8ab317f42ac480d8c661cc402e480b8c52001a2edc5f90bb518963128006901309bc269480787be13aa2a7c5e30a9d1fc63f88296900b04042e645538f4e154a082c10501b5200e0f286b2900303042b8c5710c1a14c23ffc04d05c2147c2fe859e8ffb0f0426947fb8f620a7a3fcc5910ba717542e947f787e61fd630087f38c06173a3f8c4df0fcb1f94305457b8a2615ea3f7c39d023e0fca080c60d0c1502d608080b48fdb046414f47eb8a12159c11047e98c2215d62fc85748fcf18442ddc5f90b751f9630685888fc7144c2b747e189120ff23efc0c30fbb159c3edc6030a6517b625084c70bda18342ff47d98f7615b23ebc3a9098d1f562f684a08fa7013401b851d0bf6145a3e8c0d504b11f3e050822c8a4f099411641c3808a070a282c04d0a0a149a3e6c15704451f2e0b282228f93090434b47c785620d2a3e2c2110f87057c11147c186d61c8a3dfc12505311ef628586048f7714442d947b9842208923dbc36706920cdc39147b58f620a623d9c1250532131c3d8c58b0f5f180c30047ad86620ff23d5c4ab03ca05dc14a82330f5316243d3c60d0ae11e962fc858c8f4703a4073803f0f430334065879f8006013427b85fd0a3d1e76284858b05291e6e24b834889f7000c27cc4fb09f11e662b585dd8bd617723cbc21104451e5610782228f27083c11245938a26164a3c8c3b3077e0bba3c7c6030b5d1e360288053051d1e2e03f822c8f13000c17084f90bee1682285c50b0ad11e1e25a84c48f0b0cc410484908a07000c28285028f0715c411a47818c06159a3bfc04d03ea14742fd8560825f04bc095805c8efb11d4276477b895a02b41ad4779876a0f0c177477781620f3c3bac359093e08d21cac39507920fca3b9c1ed052d) (ReplayFast.packedGroup 6 0x1fc1fe811302421da407880f701920114023833308fa179443787708bcb12ec26f8253039e10b402685e507b5249e3d385890af2166c44480dd0cd21d0438c86430ea2049414e81ef03c207c449d892b015a17cc44d83cf01060244283892709f524ae2e988890e821c64321875b06d21cac01a888f018a020c0488927125524ee2ba86110af222242b9857f042e1d0432184a70976138426f83cd07a20f2c3ad804d0a460da42f2853f0e5624ec129842d083a0f6a4a2c4210ed9249e09d85ee82b3249c49e8158928719944a0c4010bd524fe2128658927b09f4269493b81a201dc05380c0927310843b0493786361ffa49ac4230e5124ce21689318006156c0cf415982b2249a497c6771251249e497802e91e7249c4798862925f0a4c269827b048d24b621286be902b034440a80b2924f229c1b486ea8f17052c3c5492583ca0a5a43ac4a7042e11bc3d5c51d0465056643a81590f561a24379808d0232085c14c89218b1216343d38535114e223c3ad83690e551eae3d58921012e19c2490c217011a04643f985890b1a1e9c29a88a7111e134c13c891b8d960da436948758cd2025c32847ab812e1b123cdc369084a19e2280c08d018e030401580310a020e741fc834f060e0aac28e879b0465140638987370eca147448b41598da21d4404bc27909a500be3d5802f0d1e1a4433686a7012e202434940978c9a023410b81190fe616242c5858d0b221e9c3c785350ba6229c063869f06d20d9c34b86a1073a0fe416b834e805f1eac01786c10d56193c493866f011a246c3f9837306d2163435d86b90a6a02b444d402f8f5621d433486530ca2192c492821703ca0a5c2c487a7110219942be88af0b22174c2c585430b6e196c30b8657005e0dcc1b486630cc20e7408f8777095a0fe41f9823504660f1c1e680af02e619ac27584730cce0c8c28387a3012e13ea017c21703ca0a5c2c487a7110215f445785910ba6162c2ae81010cb6185c32b86591242198c1b38661095a08d411980b1015e05cc267802f09f624b4283402f812e00fc15b802f02b21402496c437007a056c0da492389761f52490c6650cae0e7408f83f907e60c6418f83c70cce2484437866a9243085c25384bb10ca137c1e5819b05c121d63d5814d05a914760ba892085ab147448f86890c861c643a0808d05aa0dcc1b487630eb60e7408d84ad015a248a28ec91f042e21d416a837306d21474056808d125a046c49780c09247248c060487590ea19c216ac2d5123b1c2411d86da85ab023416a8933123a02b410b8930926702b410b86f9006a24c6061892f8a2a14c216ac51d06ce24b449782d5123b00d448e42d582360e7404680c70a6614d43c785d1069e0fe440482d50d9524be08d839d011a1be444885330a6a1e3c2e8834f05aa0fe2496c70310121b5228ec70110121b4a0a6c1e50a3a0dcc1b4814d0ce61a0c3408125116905360f2808d02320a7c2c4858b0b1a16442be878f0a6a174c06380c1005600c405686eb0eaa085c0a683848a3b079448d86730c3619ec33b8679042e00d414b85890b1a16443d3857d020214d42aa85d3114e22bc34083670d06049428e80c501060244054892912332464495c0a90fa613ec19085c507f20fdc1c883d89253085c25384bb10ca093c27081990702167a493c8090d5d249640486549247085c29885330f4e15f42a18233115e03a40b9803d0f4524860b987d2923f1b7c37988090d89247640486ca917314d445c4385811a0e741a782ab07f20c1c00d824b814e023410b85030fa6065c125824d070a126c25e8349074e169248dc08d0232147614c85890b1616343d3857d0a6a0304063802b006a00c4386871d0d661b8c45782170fa605360b9814d033214723d5c6e90da21adc3d5869c923305cc0a6818e8f5719fc32f82170bd208ec37f81190f5610043a64917894e08ca457c21702ea065c1198495049921de0aa885d8e261cdc31c879e8c93078c21c87fe8c67083c2fe82250c5f1e042b9460d8426085427d460388821a922fec20f046917ee10782328bf3068c2f445f789f6111c2d045f5842e1eaa2f9c4ad122d17c631d80068bdf191400345eb8c32001a2f4c633000d178e31b80068bc3192400345d58c3e001a2e4c62d000d0b3618882cc85930c4416442cb86220b2a2c3c62f000d0b1e18482ad058d15462c385508a83161c2a045198b0e1462026c5c90099000e2e4800289fb178c27e45bd8bc617822a6c5f70a9916662fb85988a8b17f42a244f78bfa13da295c5fd0a5514362fd850c8a4b17e429245218c06148228ec6030a39140630185008aff180c2bf459b8baa16f22a4c5d50b35005e2f580168a8f17ac2f441438c1a050a03ec60d00f912862f984a08a5317d425045258be21282290c5ef0941050e2a381428a3b15240a1407d8a5201f2026c5250099143628e804c8a0f148402640178a1a005a280c507002d000e280800289fb13f400147d3803622ba3bbc4ad0eed1ede1b987b685c30c34170447b80321f4a237c21710b905f600e817c864b0c1c19243db861a11ba1ecc30b07b50f5e18583d6866b0c2c1ec4037803200da163c01f058d0c9e18383268167006c0594333861e0cd20c0c30f06650096012818087d30c4c1f44435862a11ea076c1d5086902d607688768047008c05a4917866e)) (q (ReplayFast.packedGroup 6 0x20242698949043e09e413d802e92930a4c12349478d360bba404c6910d3a085c326869310121a3c04984d304ea089433685650ada1e9c3dd85d3114e1a7c1b386a102360e7445f83f9069e0b5c49fc3690d2d20d61b3869e8f5720d42ea454f894e02b41e687aa809712ec2538217053216243d3857d020211bc1198865049e012c27084df014e02a40e88141070203440be854f0a7d24ee0498882925f0d2c1a783370d3e0d9c1ce86a09257104c3514929856a0d2a493c7811247162c3df492184ea19b248fc5e50fca0a623edc31f0fb524761fb848509c5246619c83910691243e0f88125053e162c3c087c491b31d7c46c87568dfb1bf4177488391061ee246cc3370f4122be21186e29147108c39248a18ada1eec446489d803600640614883901e0a62437c1570acd21361b484230d9520de451808d073a14cc3c78892902f1b3c17747f3824a046434147ab866e226c1ac85b70a611e8e3c7834e8f4302341ce83488bcb12ec0cf404b8976012a2dec4dd0fce0d5a2adc3690ab3108c32c450187220e642d24465824e053c0ae890e87df119c283429b82b6193a110c8a10535067e252884c8097128c23284de802f012c00b87510cd21bcc10b891d033e1d8c1b3875b02b2085c0f4c5150ac9079e2838599058d067e334875101261bcc10b815f044e067c3ad81ad815a0cdc2b2856d0b6e22243dd85f3113a0d220cfc3690223108c39540f78f02220a070c4250e55005e02580170dbe1ba432980e1123d038e1b386ea81c320dc3568157041e024c113856b0abe15b444485650f4e1b9437088a70dd6134c2678275086e19cc0d683670dda046c1ce88bf0182236401587aa81bf09cc26c4097809a148c2ad853f033e244a03ec0310246031a00bc04b01ee005c04b4041895a02b401f8237018606240da403f866e02b41a480e3018100f619d80a700f9005e10b80c90222134c267827304ea10dc00b86310e1e1cbc3a986b70cfe055c04583ef044215cc2b288810afa1d34457803d03d21fcc3a7403d842e022c110856b0abe15942be81b5036200f401f81990fa617f424a87a1049d005e267843709a609d41398217012605642b2856d0ad61e9c2be88890f76157c45388810a02055c45780e10496010406f8495093618cc2fd834b02e60aac00b81ad83ce00f40da40178152029c00b803f10ba1f4c1b3873281bf157c127824d019603340cc80df03ce06b400bc55906ce0dcc38887330c6a1c8c283803509f60adc00b455990ba1d540158017056e0e161b4872481bf10dc0da803d007e037a020c1590ada174c3dd809302360e7445f83f30692006418582af0081092e343868b0fe61a12070c21702b215943d3857d115e055c453856b0abe15b43dd8889012610dc0f481b5036206641c28559007a00fc06f824f092a18cc43e80a7015221741b387110e66092a06fc0df01c2032c066888f0f6e21722acc68306ce1a021c2c21702b215ac2af815703d206c40cc81b50ada174c3dd88890aca15f40498559007a00fc08d83850181156610b81590aca085c3d388a70f361a02280c8a70d7219bc28083670d75140645386b911460da43594111842e044441b86b702ae0fbc2b98533114e1d241b4872109a609d433f808b112211fe1b3874a87df1e04110883f011619fa088c4bb094e085c049883702b215942b687a70afa040444487bb0ba6229c27084df022211fc35c83690d660d9c44786bb07de224a23fc4a70bf605d423780a9014e085c44088a70976136c432824f03360f6c2de83810b8e14fc1eb850101a1044625d84a7042e20dc0ac85650202138418587a70bf605cc23780a9014e137c43e88a70ad6157c2b685d30f7622242be811108c6134c13a8865049e0e042f283d70b86171c29d85590a4603440cf81e7007a055c23f81b48bcb12ec25384e1042e093c1c0830b08de02a4053887d09b6140433780d1125e14fc0158523024622fa280c3eb0236140216ac33b0691025e04b85e510121b4435584d304ea0b522f2c0970dfe1abc36384d304f60b5204bc097106e1b1a088c4a702ea119c11987e909bd03de32a88090ca220dc32782170cbe1f342b2857d0f4e196c30b86570c3222044578665107e192c04c80f700820e7408840418ada14442b2857d01ce03a406580cf007a010428287a30b4a066425e824c81ef20dc3278157042e1f342b287a711021994269861901ee044633181110cce0d9c1b98661059212b419b85fb02e2248c40b841082230dcc49f40f78aca1e9c10b88810cca15f441b864f115e040432d86170cae047408885230a0a14bc07b866b099e10dc2f281e90cce1fce23982a109d917962b5855f0aca15f40d881b50336037c020824f097e169207bc217094e12ec23784e1049e0f3406680b2809703dc0254159812608920a6c3670d0503de14980c9843e091a025c1590ea219a437986db01921b040a68669042e24942c487a7114e1d6c2be88af0b22174c2c685550a6a04040f287410e32190c3a880dd06d20d9c3958763006a049406280c7014e024448c8929009621d2064c2170cd21d4406486890232023449087f28193085c06488810ed210042f740c984ee085c33487410c861d442b985790aea15fc444859b0c22249c3b1836706e61d6c39584ad066e02b42f9803506b6030c1e380c5058a) (q (ReplayFast.packedGroup 6 0x273e4fd8572830b083c2c987e30af6061414b49958ca6273c4ca865293ff110c26549fd898e131417d83930b4106161198185044527ee3c087c287930f3c1e487fe93f3022c08c85578aae08aa4fbc22b044627d6047860c93e7147c28384f70c1a020411248b99172031a4f7c39b1193024c46486090c0a1f8c2d889089193024c42c84c702b2126c4644439887227ba4f8c1e30c921ffc4f7c4b1098927b623384630ffd27ae19b8093116d1fde3fb84c693d30a643d280c4939327242e747f58fea0fc24f3c49d098527963da88688c4b100431249e3863e0fda400c8010bf9278622d84d6901f203c3df4485890a1ab425b84de8dcb15e42ba859b0c221b924efc7f907ed27661668369059526de2c4829c936b17342eb81010b26138c241829c935307cc14f493d853a26a424346e3896e1b8a49bc33706ad1bc60f1829c8dc712e43ff46ad864624da1a8c0ad114e127c1ac411788ae038e13c84d08083045c11e86c5041e24f437889d90ca6010437583690dc60d8c374809302b215b42b587bb0bba038c267838f1125038e21b84570d5a059415a84088083045c11e86c5041e24f437880e30dbe010437689d90ca6049405688a1136e1ba435689b504fe0f04267845502ca088c2b68889018201fc1a8836f057d23ce04588908f231efc2c485b702021b961ac849b033d045e34880e313b2045c12346e18fca25ba08bc0e30dbe010437689d90ca6049449e86f10dce045c227845508ae0bbc35681e5082e1bbc37086f508e613b42758109078e0f8c14a828f0dd616240ec84ad015a16dc20882c306b91b8637687bf0b121e9c08084db08461b8c1b488f2822f276432980e30dbe133c268827904f61ab433981e501c61b7c02086ed024a1b8437282950b12162c2c687a70f1e14d404484170dde0ffc3c886e9011a1e8408b89dd893e125c28e49d9932a273e1bb86e2932b09144ca493d80821bb44ec86e3063e038c36f89cf03da1ab42108691048a08f432986c5024a083c4ee86e902b215b42e983f9071e0e7449e867293bb038c36f89cf03da1ab42108691048a194c11e86c5136e276e1b186ea936f083c07186df00821bb409280ad11421ba44db827d0ce6022c29b80c093b3108434880410dda09141b4823d0ca61bac1b786c50dd2228610788a0939f108434889cf13af08f436249cf88421a444e782450ca5273e4eb86eb01c61b7c02086ed024a0d8c3748093139d275e02086ed01c61b7c09284ad015a275614e87a90bf9274e27583c707ee27463fc829c939f0a7c4e6c58b0f021e4a407c80f04491f0e10787c293970c1426949c98f1e0d224e3c8ed12cf0e3c26948af8fb2224a071c2410d22038c3758369115d038e12086910486194c11d86c5015a038c374836f0dc600d44e28967011620fc33949c5818614cc3c088ac81c7010407148a181262282071c09301c61bb24b3c3710782194c0458672914306b40ac48318126038e0d688ac8083228411d86c504821a4407182730d5a055c13a867306da1ba4121865312ce15ac2af856d0f7622242b287a7041e024c1b386eb11da20c402040e391420db437482430ca60904348823b0d8a259c2b687bb0126134c1c788ed01c5228645089c386da1ba24cac4230d2122861b986e306ea194c1b386eb066e1b7c25680ad11420ad44ca86c50bfa22343dd8578932b0d9c1b986e306ea194c3758337047a1a4401a8995011a211c33949c1812618ca4dfc45305dd26f608c8349137716bc06048a1856a0cdc4508673011a046440e89b98b6a144c4cf48a184f609f436286ad02ca228443c49b789a2134c2298790936b134422784d30f231b9c3c849b3823603024d8c3b709a526be2c987be935b045414c499b841e266a4d5c125117d26a62a3858e83b3075c0ec84ec934f059c11345ef90b617ba4c7c8a7131e17ca4d2c4a7013218ca0fdc20903f5268e3c0878f09c926864c885350b1a1fb24cfc0ad018102260158089018d267610c821b09ed1fee3fd84ca9337024c45b89998b6a1f8c0ac49978a6a17424cac34b0b5e030a4c9c24f00f60934127842b01a215042d24991811a0464447497d86720e5c4be84c6931f166c2bc47ed83e21fb2086c0cb021a039a4c6c2170bca1fa445347b387361eca4bec6050b620d1a101c73712f9070e10181c293170874290498983960b82445c2171115261e10b80a90469261623884ea9227127c19d89128a7312d429c4983887613124c0c46b09bd25fe323871b0ffd25f631c87130ffd25ee0f785a382420a7a1d5c5a3075525e607d824e92ef0abc1558346913b22744a987fe92eb07b434649738066031a28ec2330a3a08d24b8c1210a0d12fe24d84bd097e0bd42d2496f824a0a7a3a1c74305dd25b61e384e092d707c414b49698e620bba4b3c15f10f10cae19583fc822f00c408b80c692cb18342d0496380620484063494d823e0a621d6c94d06920bd41d6496187220fca4afc01b00320312137c26f04f619d24aec2f305e20d3a4adc27904f619ba4acc8890b220a624abc30706160fda2e0c2f7069d0bd61a482f506950eb627f85c1075925564a683d692a70abc155834a92a3044c14c494f83c20a5a07ec11301fa03024a6c33906fa0d2226ec30d061613724a5c2af0fa9252625d880987a21382017c4bb08ce137a00bc0170d4e) (ReplayFast.packedGroup 6 0x1a02398c4ad0eb51c7e049889a8dcf107c39046e59332149a367c8d504451ad61b187008d371c041b4867d88461be2113c15f092e12640498423044e1cac392856d0f7622da32ec4230e4d161e21187228abf10042f8454b86ce1d6a179c3f305e60fda293c2b5111910361e686e486ab083c18ac093101d0c4e09389a882d3002423d40a5815a270201fc03f0149000e001854b02d10c461bf8442861f0e6c19b85ec85d704f43cf42e9827e24c204ac0950455053e0a7860d010e0892171c27b0ff906de19b83cd139100fe209803f0e7e0c3c18a848a836b055c11540a18142149a0d3c1b701dd068e0bb823082db085c48b40b584c2134201fc03f082e029201fc73f007e1a6c1008822814b1cec2008586807f1a6c01f873f0322208a02dc20f122d00fe35a803f05d60b8c22f403f8e7e23ac39d805b007e1b9c10b89950e8e12ec052823d0d9d02962558311062605943ca85650f4e04043ea85fb046a103405284e706c20d5439a4059823222d201fc03f016a1b3c12e805902da161a05ac165082a1c7c12283690cba1cd410781e90f2900fe21b82e905d60b8c133826d0d9e19f40b287950ada15ac44487bb0abe105438f8823048a0da41b781dd0cba1cd4398803f0369016602c822d016a134a02dc05b05d6068c0a481a683530a5c3d88868834706a40d185868353016c17581490351213e20a86ca8fbb0dcc1b382c888070a5c3d8882c84731d3c36c866713de1d82118c239093208c20ffc60f09bd07de049839b0986182430287e30b6222aa0b5c7dd0181051e25286d2808f011c0d1884f04d205ac0ff814682d709a442781a3008e07dc201894502d51d0e211872c83ff100c3a141f78346011c134814682d71a9c428800502d607fc0fb485b8d4a057c36c41bb84d206ec42d41c18d4207c43b04147828e07020ddc1bb000a297408181f903a601740ff84011255297e257819e94bb068c134825c937f083c45341bb808e068c13481470375011e42780468807116c4df4047808e100a3e7c16f0f9d24ae495841708421d9a495c92b0d4924d621089348acf022c08c856694b70dac1bb82c89397272c2684a59892a1312490c6a10d4e0e744904a578f021ebc42c8224812b0254306484f84d2036442742818502096a52ac49105fa1232529c50b0c0a20b2114c39b045103ce06c80f294a30e6c1a74a4f88920594115850b0c0a21a2526c123006203120d2c281034a095a264c78f115508a62248165096a08a43de84c89497036412c4a49876a134a4fac4af10d621a4263844707261ffa23cc7810f5e08ac11189f51435053e0ae814f09f50096208840108f20092523c5710469291623183ac9487218c4404a41818a15c411c4a3f894e17f23a1c45908a21d0a51ec39d01320cdc46544858766133a183c30709090eb64a983ac937b02344de4791894a1e42489c339122500f6041803c94770e6c25784c70bfe04040cf49f183e627c21d6c30b07591e461e687909227126c489403f811a00fa505c019141525b624b896c90f7129443d49ed861a27b2356c3070d590f2618583c88eeb12b43ba4a0f803a283a4eec2af13b90d46256835092030c2c4804a39894e18ca2dec4a50b7917be13485ee92ff1d144bf4a378306005a4bec4b312f900f610d803c838709c40e1409f813e17aa4ecc02713b10b3601382cc8597009c1654a0b806200ac5054a35914e15ec29449bd875226f2519c45309a126ce05689b2946323042fd4a2f84ce134a516c7bd099528ae3a382ee94530f344c742c9804e0b22513c3cd13c5289613a8a2387861352510c08d112d0c86190812707f1287e19083f6943721ac4fe487b879a067c24d8356886b124c21a849089430d6c2cd84a085cf0b9c50d42bf857e21ea251c31f094528761af84ea91bf04241f445098f1e1ebc46f44a382360e8c284446d894611b426f49c9823e0e744e44a1b85da0f12180c2dd06020b02143c2870ef9202625388090a3d27264e483f2886b10bc21a4a19824e093409f81c70f3d285e291853f0ffe034425e824e942b023c01680c694270ea44764a118132022c32f47f787461fda462c4af118919f633e82ee92db126c4b6838c938722044538664932b0c5418984ea930722c426147cf84ee1f3a435c4b1130520a618f83f088f311e4435408582aa059c30684f7010a0892403c3c308aa135a348c473100d04a6096812900b9167647885750b39189622784d08aeb11cc275810909d90186032806107ed142628484ca8083010441486de808315d431286911422265409288c1138601043798995024a0a64453858b0dd61f941b186e893b7162414c49c3932a270c37488a713b5275e258843f0989270e4ca86250d22024c4eb45758dda270c4ca83670dd612b405685749053189412086908fcb1ebc3c7839b105222da3efc0ad041e024c3ef81588aeb15d44e086c48aeb189411e86908757083c25384af015a229c31985730aea022c3d7861110d2131c46784df06fa0bec21483aa8c93233c3f287be888707cc22186489423083c4eb4a0f82ea05cc3cf4625882e18923bdc3370ef52836092839b07e5282e4ce851e941311cc3ce84110802075c0124a07893e0d6a502c4e1100a0fca3f4c4df0fd208e2501c4ab015a0b1446d46258c4a1bba500c083012213da4fdc49d0989)))) (q (q (ReplayFast.packedGroup 6 0xf341ce88290b5a16c42db85d115160b441f84829952208fc363431982021e9c2708a4310c6138c1f88829096e12e411983191549264e2328ab506d6264c11f868e956b11941bb836b156a29c44a6858b0b221e042e987ef079a08fc47e86d2956b0ddc559c4230cf12ac63da88fa91bb237426f4aaf80360074118446586e211924fac29703de27d2554c1e508052a0e48b868c94ff03fc148446588ca2a0a0c2c20f095e061429440f181b203c23e6c21709761482232c36b06ee08fc23286f908461a4a232c4650d3a1a7c347833714761a9c3e6826d04fa01044a284bb12211f3634b8a7f0b0f134c4e584d1076a113c4a3446588ca1b443a483cd0f9a1adc5548aaf04d2161a557c751030a185452f4aa9808217940c286148b0f1cec22d849688cb161c1e684230d9618ac386871d08ca01043e68aa90d652ab62b287c2945728ac3ab4aab82e21042554c1bb0b912a9e15a86b2954b05d41704a438f4e04045214aa3909e1b5a488c2111221287e14c85890b1604043c08863044523a636285e50da51af635e81bb11d10e5650f86d685e70bcc1ca87fe95431ed446244658bca18542c987e30532253c4d684650f2d2a7e13e81bc92c30f2c4b04a9d9212162a234c41d0df107fe234852103fd235e1d488d6922324443cb4a9b84fa206a54cc44f04952a5e20e8720952b107434249098f021e3c48447cd83ca1f32549c41d0d6528ae20e872285970b2c1b04039878628aa010c021007103c61da80f095230e7404c88ec943f1004409411d823a287a547c6bb151b06ec2f84a8b879a24da0f3c30903cd21ee08085b7055a21ec388401f8036007c46d8634812b025411145e9837617a2544c1010bc9119623287b8919b233414b4a87822a0fca542c5870d3d20ee04c815f056a20ea4c9c69f0d3a19b41e6899295071a841bb88a2950322ac35d4a7f883e1a9253ec4630a011f3614b85890b1604043c088630f9927260dd85e28fef12bc3fb4993866e2722437c1e510dd235e04c84af11ae127c2b44079895e0e6c26386090fc617fc0808223045601e4109809b09ee147c1e888ce92f325e44c94a7b8ea612943a44a798e5a129439141478192051c36e41d783ae13ba4e4c0991391156e1ff82ee87eb0cbc47841d787ce0172064c0c90486075c120864d0ab6075c1fa4a7788461932531c765094a1d524a0c3e309d503260eb80c91282091425586649283032412281d712810fd6256866086fb0df41fa473b84d61342064c73b14c60dac0644a63819229a4531837714b6282449a4a758496134a038c48b00e2123250cc3730ab1233608a8a18807300e402e473b8e76129c4664a73894e1c2a300c4a70c01220e08f888294d71004405498990d62622533c69f08421d62023c0470bd5288e22d8a228e77129c39d455f8abe1d7a532c3e305dd29861df82ee933311c4177402588e60092490c4730915226e1b481110d4d2146372872c8e6b12b43a446e588461aa235ac5270e9512663a583bd0cfd125e2698453076a25a218ac72b0627206c359422790a21aba0ebc313092e024c24c81590ada1eec0eb88b71332089a0ebc1d71332126418981590ada1eec24b8227844e0d9c2938724844f125c2938a6083af089c372824109320c4c0ac850b0b1a125c2b687bb0f42024c465838f03ae0c5429386f8862b126418a831283af0da425587310e6a299c269827d04da226c3a38a6d14ca11cc3ce857511ce07ec14788f103ae0b6c2084313844e090435a849509321bfc39786310e1e12b43a483670e9604941898751124e0894111808f0102055427d87b514350c4e35a822704821bfc53584ad0e920d9c3a5812506d21c84318872f0dca129c49083130e9e11cc2ba88e709d607ec1f18a5507fe25a2490c6b509320894111808b02ca19fc35b827d13961344269845304970ed417742278d6a02dc10f84970932091c1138a630d3a0d9c04988cb0d420e3c1cd86a71242134a113c497093229cc04981590ada1eec12588b70956089a125c99904960d9c451424b88462982113ca73012612640ac856d0f76125c465838f016e087c12384a707d61e8453a8369044e134c13a8679084a092a53ac731107e1cd2539c6b5095a1d241b48a7188461c82537c4ab0ebd26661b48373133129b60f6896e94d712ac3a649df839a1ffa35ac9df14d6090425686b494d70d8c1b78a610846298a534c4ab14cd298e256869e93bf1b944ef836306de107c530c4ad0e4529765308423082e1c9a4efca6306c629942558a6708e615d447384eb03f60f1c248831714ba04944ef829894cf12b43ab4a65895a1d62531c293016e0322530c697082a1a8a52ec36306da26662568754932b09f43fe494582ca057c346437d8b960f62189c31f0ada142c2e9858d135a0c4c14f81e30a0a172c4f183f906fa0f6248bc1bb0ba923ae1b787428dcb129c24b8499095a1d741b4872d06c61b943a948e586ce1d723bcc1bb0bc100fe01f8778808f00fc02341bb807e06ea2cec03f0b3904a601f812883f700fc0fd42ef807e0bba037c03f00dd215601f8854907b00fc41e48d5807e23920fcc03f03f121b601f886c850700fc141405d807e0172097c03f025d22ae01f81bb000d226e25686b890a300fc0dd880a9047078c14b4747895a1c0239fc76b0e7710042f04735895a) (ReplayFast.packedGroup 6 0x249c11542f984da2742023c02f05a2011c3a5865f0cfe09fe04589cd1299011e06e802f0e960b4432f8125008e0104025890f0e9503960568a8a808f011c01785e8808f0b4401786b70e96197c5438a6c805f0b4402386630e2618e4017831b0ec2039454d826b08ae1a0c3f986ed0b2a12ec10885650ada142c3d3857d020222242c68865049e0a5406580cf019a07742468461014a08cc273875502820f5c1b485c50e4a06be50a84fa81cb198c18d821f0d760be434187f304fe092404989c1014a1e4c3aa850b06d2163414a81df0e4a024c3c9856b0bba15b43dd8511111202a4053820f0c721c4c39b88bb142a00cc3e9852302a214fc35a82b50672102406981af01c90cee19c833b01a10c6e1a6827d06350d3635d81ed069a0104136868307db05942b3434d8b2a142c2c68772805f0b44023802f0ec20d3440d86ba869b198c0498165045615ac2ee856d0f7602943aa83690e4a0ad441c834e85f3037412586ed0976198c0498165045615ac2ee856d0f7615942be821102ca1c4c39b89c1014a1d541b487250d6a0ad419c8409089625e2017c2d1008e198c04986390e261cdc18d82f90dda165449d84bb042215942b68121022615f408087bb049e00bc27083810a0a1b8c2e583d70572207218dc6830fe6174217cc0dd0982233404981ed0ee616242c581010f021e3c0ac849f10c629143f842f3883e108423d404786aa011a178c2b9069d096e1cc831b07f106e64f686e30972078c1f6893c81e31bc414e86e307a22472059c3d113d9011e07882d1008e09f4135864b0372194a023c0f105a2011c32981b90c9602cc40d86668373284444140b381ba096c0aa80b303721ee2059c6170cae196c04d808709fa13ec29782f10c2a17944a4802f0166141c09381f313a90bc6108858484b71e5c0dcc25b0ac9011e07882d10c2e195c32d881b0cce011c3258a11023e0e744a685890b1604042a187810f1e03a41158225001a127424f8213042a218c26f834d0a060f2c23182f90b49011e168804701e30b4432782f30c9603c413681b884b72a2440a40f185a2193c17980f10373194c30b86570cb61e7a078c2d101e2192c508839d153a2532078c64f026e199c3b9858b0f0207b430b86570cb603c448482250456084c10a87f102c6140c53e4137900e04562698a9909a103c63278165013601fc30b86570cb604dc0858115024e03c40dc866709a2201c55e41b983da1dcc2c58781044618341f787f0826f185c32b8299143e162c2c883cb0f021e3c2e98223093e183426986570cb60e3c1e183b507f20d1c17782f1084e168207ac0d901e203d402281b9026e03fc12d44c98f0213223eac5890202218a026c04d09bd0eb624d84b7075903f607e83d6808f13040234779855e0aac387888d0cad07fe3ca81ff0f25165e3e5844914590bae3bc86c283ff00442fe807503fd0b46168824506ee21420ffc297053217ec03381c905d5043e2cb82c680b712bc10781ff021e15942ff87950f2621a447d8011010e0e5c2fb813d0a5215ec02d410f841e1f52042c10f0109233654786828f9b1f342c5424b84da134c46689cb04952b162b687bb11292b0e3b98a878b16294e3c088e0919b18943b0411d94a61f2a04aca8b01620f3408e40858a3e141c0428094916f058c0a884f6813b15042804013954228ec1cd88fb0c0e174c46e86050b6225dc25785ff0202137c56086090b261e9c55782970a56072c04e851f093e267445b8013068d0bce08f85d0823b047c4a68a310b12164408085d3033e138c08e84b703a20bca2c2c5930fc6161446642d1848a0b42530c41f0eb1269e20f86d890730e3c42b84088f3f12ec3cf8101033e205204ec233013a08d240ac4bb041e1e9c2be8101147e093c4a484e100f60e0440a479f8aca16243c989ad010e1e7a1a4c09b057a20e41a448dd87a22a1a466c4bb053223343cb404d853a0fe40e5804c8a5b026c15e83490fb20d3a183c20f010e0c1a295c127053a01a41fc43498136269a04ecac1013a0d2424d8a6109be14bc0e88522813b2b0403a80b30a5a14bc2958523013a074400988dc8c171e5c30585e495830c3418584e28f3f15942c487930f2a0a5c04d815103d6077c3cf40f184da03c255fc60d02a2088a55ec44f05dd2aee20f872495731a4c40584011549036e12b80db04b92ade4a686708d5b1ab41ed82e10bce0c742824aa1823e2a8255ac21b141d2a9620b8704951710342fe46e393da1b8c26f44b989c6138425c89ec918f231c2eb4a61866e0cec05942d5810e0b5226cc27d09b1290e2e9889f0d95036e08180da93a3134c4e584d1076a113c4b449938d7e06ec320483b84f609f435543958ac60e5436c48298376204a2b1c80709a613441da844f102d0e5620d8394829f12bc1cd84c70c12164c4a787e30a0e053c03c43078676232a026c069009a0c1c2b181f48fdf0f343ba89d103e207841ce811f0fde28142e685cf093612dc25c810114861e3c271834705720b823bac3cd0fdd174604c8465939a0a621b8c06507f10b461b882d087430ecc5304319879a047408085b70f4e1dd40cf886309c60c64058823303a20e8437143f183e227444f142d188ca0b4434183770e960dac3aa833707e208fc36a43f18e4a1a8441d874a85a311944c986ff0cea0dac1bb87010df2)) (q (ReplayFast.packedGroup 6 0x16342aa85350b1617642c481010b26007405d8031149a0fe419080ad063a01940a2422f8d4a161c33640bb845e049400e809103ca0a742c4858b0b1a1e9c080878f0aaa2b0405d851f12ee0632148c23d03da259c092829d0b22174c12d89610b1a14d44af85890aaa071446e83f3113e0f3414882b3927e1a7a148c10115821e9c05d80650dc50886092807d03de22120d3c3410811019638883690e19000604e80ab12ce0002024ca830cd900060928065008212ec50283cb00020124081886707ee14aa081c58d0b2214d42e98371018d012609281c5009208f40d3803103de0a742c4858b0b1a16442c981010bb214d42aa85d3018a0fe418e8103028907160f983230441002e155800b03e227b4159803680030494032804100021efa081c6b110361c5a000c4bb140a0f441e5830b0b12162c2c685910f4e15f4080878f0a6a174c26f895f01660234048808300d208f425d821702da074428f81c500020b7c04b4069897628141e5825b12ee011a032c12500ca040c1a2829100d2018c45c43f7932e031a1a2c3d111ba28142e783258f1e22c2148c0650896040c09287bf01670fe44b085890b161634080878f0a6a02ca081c125047a08bc00e810303de07cc0d3401d8036006400e8a40845f04941e888dd015228142e6849d0f05040e225807f047a04944ab81030f561a32081c23d012207840f8851f053216242c587a70f1e25dc0e24065824a0a742c4858b0b1a16442c987a702021e3c2ec85350aaa174c4af896111ba0fe40818323063a019406380c512ee08f40d3814581060244560818f02e608bc27d85a1096e137c2948429068a1022081c3f912c2257c56080b300fe0244081822d12ee095c11e81450baa063405d851e8167257c56080c7069e22c44ae82ab0165040e4b08ac100fe0234048822d047a25dc081851f038a096c37141c5831a069e40f868c820701fc0e2829114fe040c12e80bb0d1a069c33640bb82ea063c05d8230831b267428e40e9831a0312059c2d7008e0c942d485a70a8a143425b89808157027401786d5016602ac007c12507ee19c400786d9118e067a007c39d011a049423e82990b1616342c885430f1e14d42e980e9001e0d3a1fbc0dd04da20ec02084bb024a1b343648621053216242c887a70afa04042e98217130e11bc0b680a709be23a44b0824f10ca07441b480d103361b2c29f85410a020c84291419f873a04943ba889f123502ae01786d5013a06bc36c81250d9a1b24310841b07320e4405585cd0bae04042c9829d0de207cc37183d1136902ae01786d5013a06bc20d839108d61b2c36a86d9024a1b3436486210f7e16242db810108260da436983cd066e0d640cf83f709c602ac25b84670d5911ae01786d5013a06bc4d3441b8db2106c225c9af0bad106e09283ef87e6227c16ac3cd123506be2b18671011a06dc36983690d9628842da8593156d003e00782d481e30a740f980f08167027401786d5035e02ca1ebc6cb06d223a20d7c125035e19c4046895913221b2c1b481b70da506be136883b124a1624080884d11d102ce04e802f0daa02cc338808d036e20dc48d40b3805e0e5204ec2d1005e19440598667013a198c0e6864b073a06ba17dc3690cb1073613d8136835f198c26081cd04f6099c0d781350c96010451b85890b22047c25d84cd0202174c26f83f908c20c5c24541cd8cc6195c09b864b023e15641b487ef0cc106be13c829703ca193a04fc09f0836100433240b3805e0b443288421013b08f4326402f805e1bfc04e82d10e0619544f78708813b0b4401787030caa1bfc31386f70df60274059838f073a0e641c8867510921b7c25d82110b2a15942b687a70afa2224432824f027e27044508233014e261c38081cd01a20da450b853d0df2048c0d740b3812622843c987010ada0da43dd80b285ab0d3c1fc80c700ca257416b8325006e14642d5420387860ed437e409d805e0b4432a87030dfe024c37b86fb10f215942b6857d02021eec48c820f1382228405480a70e02080c1c7839d0cea212436f84bb049e219426f80d1085a0272101c3690167224c37c404789be02cc270402f85a200bc023865f0e961d44257872f0e1e18c43df86490b12162c1e581010f021ebc26f886911f610a417d85a113ee16840aa816700f317dc3068081101d011e017804700f20b543b180930f2612bc2b2850b0202163430284df05320a5c43488fb0396048408982fb08520e5c101434d8d061fcc18dc3a915610b56017804706aa01e20fac46b0b41053e01580c680f30b443318669073623ec30385d30c0a16c430485930bfe040425786170cae196c46784df07a2053c0c1829705aa14ac0e580790a3e14342b088b703e9053e1cd88fb0bfe040446783d10c0e174c30485930c2e195c32d864d129e14ac0a7422588261d7a0aec78114ae08941cb8964829f01e40ae814e808f00bc168804706aa0b4402380930ec612bc3c985650a1604042c6860509be0a5c2408868808f196c32b86170cc619a4257839b11f617fc30487a70202164c3f184e107a207fa017c2d1005e197c3a58125008e1d3c18d80410976084414c85890b1615f4080878110ca137c0e7842d0e1e18c43dc879702aa059c040816512610c6e3a582f90cfe022c1a6826b06350d3617c867f0116206c18dc6b702ca) (q (ReplayFast.packedGroup 6 0x15f4080859308de222c4c38865049e233c26f897b00f610b41c0809680130a4c26d8003067e00043b18aa909b60a4c19f800305a2198c0008763151e0d32001c29309b60b4419f802f002a194409286cd0d92188400986db009a027400781af0db21efc2c4858d0b22040429a85d312c2096c1f7838f10ae000c0638009001600cc16a80608017011c0dc84b707a213d44f18517006d000e14984db05a20cfc01780150ca2024404181250026013436d809d001e06bc36c80030f7e16442e983ef0b1e151c0f686cd0d92188400b8323090e118c00540178526136c168833f005e0054328809101060494009804d0db6027400781af0db2000c3df85890b22174c1f7825b12c2040436686c90c42011c25b800b8a02054c2814003802a136c149833f005e0b4400986db0ca20274026800f035e1b6409286cd0d9218840018017008212ec0058391073200742c4858d020214d41eb8973008d007625d81250d9a1b24310829d0de207cc02386150a2615ec0638009130e0bca005c125068a002a00bc003002a136c149833f005e1aac02682d10ca2004c36d809d001e06bc36c809f0ce2288c00b838f09ae114c40b80d90f7e16242c581010f1e25b4203834a802f00743df4003802a136c149833f005e1aac02682d10ca2004c36d809d001e06bc36c809f024a1b34364862100fe020c04880b3008212ec00b839107320d0c001898b0b16173c30780f0802f04940e280170b12162c2c881010f1e174c03440178976049450283cb07a2071404186f10a3e14ec50080d1043a04fc12985830afe174c30780168167005426d8293067e00bc02682d10ca2004c36d809d001e06bc36c809f0ce2288c059838f09ae114c07a88168167004c26d8293067e00bc00a86db05a2194404e800f035e1b6409280b30b22174c1f740b38f7e194204fc1250d9a1b24310808d073a067c1a285cf064a002a04ec29309b60b4419f802f009a005400986db0ca20274338809f02b620ea04fc01509b60a4c19f802f00261b6c1688651013a0e54338409d81ba02341ce8ab7044202ca032c0a70b3d007609282b2802b004c11e809f002a1a9c00e827b00ca19b200ec015047a027c00e804100ca004c3538125009608ba00ec09f047a005415d80130d4e0494026814b045a01fc032822f009207b414e858d028a14d414880c6801704940e280b30de2143428b829d140a0f2c00e85cd0bae173c08085130f1e137c063800b069d007609281c501661bc444f825b01e218542898169018d005604f8013009a005400e818700810076133819a802b02ec04f804d029608b403f8967024a007404e8015018e0aac3d185328177004c04f81250e32190c0fa89610e8201340a5822d00fe088400a8399038100561108125013a02cc063896f0a6214cc3d381010f1e02ec00a834e813f08f4009804d0526136c16886690c9a0c7414984db05a208f43268013009a052c0db864b045a19a409b809f0ccd06de14984db05a208f432680130cd201340a5822d0536199c03f839d023e0a4c26d82d10fb606dc32c83690cc10a6e40d829a830f1efc2c487a7030e05b218ec2790535066e132819a8317174c4ab409d8442062c059896e802712bc3d984db05260cfc0178012809b136c149833f005e000404e804d047a0c720cdc0650d11013626d8293067e01340cd43218392072c3f4431d8002066c15d82df91361d6a0e0c1c10f7d0aee1e68a290be6092e3f3886283eb04942e685d70f4e04042c9851312de053c05d41c18b1216340e08535029d02ee0f781e10175053e048814e838304043d3851d0176127410d821909be13ec0fa419b80020b4401780130cd102ae3278041037617aa04ec2d10db612bc3d98650809b12bc3d9401791ba0132000c09d0156000400b823d0d4204640cd86bb03ca0a5408c808d0b1a14d42c5878f0b1204043d386390e261cdc4b18089110e063428e80a9015a170c4aa886283371a84046811904f2066c40d81c083370a742c68535111e1c9444380ad02070da43aa4017815608f4000809d05a2066c35081e50d0618e4389873709820b7c08581210226040c12586ed002e12ec4928217071e0ed41e185890b160bbc3d3857d02021e3c213888b10ea093c270834f0a0a0e0415d85a484971a0c12584210d410b7e3898737053a16242c687a7020214d418e80310056147443a82df093a010426f846704950c7606280ad0eaa0da445142df8b1204043d386390e261cdc28e818d10ea218c28f804107aa092c3aa84250709066e35086830d762a6c49c41038122020c05f80b9141e08c42a9818e800302ac04e800100ca09ec30d86770cf6256c13380410976049414c85890b221e9c2be81010ba6252426f8961042e11bc0b680a710ca093c0e881410336034429e853f0a8213ec29185010122040a032c39d011a049416f4001813a02ac000812500ca02341ce82df929a0ace08180b38b22174c092834501650196092823d00ca0acc11781e504420a742c685910a6a174c06080a912ce02ca159c1250a9e08f40f6829d0b1a14d4063814504420a4601982b2828b04942c68535018202a42c885d304b625842c481011582162c3c7801d01660e3c26b843712a606e2032c23d052208bc4b3806481772b0428e818d093a2022032c12503ca0a742c885d312c2) (ReplayFast.packedGroup 6 0x32440040bb90960be2052c4ad0149027e0648632813b03244e0406984fa288a033c0c90bf9016e06485fa803b046404680c0802704844d440018002004c02d801d06ce019c15a806901261e4c041856d0ad61eec2ee834f071e133c21b84570812059435c408588ae1cea034c00106ce019c1ba8069066e020c04c864b026e03f413e80410c9e12ec0b2891081072b143c9401d80b6004c000801d06ce019e000837500ce0dcc32c401d800200741b380a514c10076000801d010a0d9c0008069066e020c1ba80fd00821f34423877304fa193a042c2450ccd020e1ba833f0c2e195c32d864b142202142da889480b70004009801d00b60dd41b3823d0ca21b4c0568337011219c407e80828113046404689bb1129020e02084bb0139016e11e83730d95007e122823d0ca1004e000801d06ea0fac00986690a960cdc00f820f020628d200fc23d0db5004e044800100260d9c000801d00b611f40c1801f00cf0dcc0528722803f12bc0418093149e0ad44d1858b0ae616e4307801f052e28fc14c84df039602a40a940138112004c000801d019e1b5c36686210d92016c257847d03060d9c1b986d30d960b2405682b5017617cc1e983d500ce027a059c7a7020202ca04fc4af01e216242c587a702021ebc284823109be21ac1d2809e81e312bc14b82990642054a009c0890002007411e86210d92016c1b383730da6004c365405b800200741ba823d0ca2196c32b861708fa0d9c330820f066e016c1b98659056a25f40784103841e040c4c740898002033c04486d902ba02941b3875882bb00041ba866681130004044841f06e61caa081c20f012602b445389a50ae61e3c1d6400b8226002a044c441095e022443440db841e0562042c5930fc60a5c14c81f303c60212067c23d003902262ff86090202164c26f8483052d00760448001003a036c081868f0126033c2b687bb06e61a5c44a8834819f165443c8041019e2512081c08900020074422866d01b60dcc34b83670d3e0ad408c808d137224ba06dc0890205033e135873b02d2114c26983af128d022600083730111032e22e843301b50226211801d02de05740af88790a1616344b5872902fa0104044867901961acc13e83128197057c43c85650afa12ec108824d049e18ac38e809310de065c08981210a4614fc19d8910811300040b7815d0846057c43c85650afa05f402084bb04220934127856d0f762224315870d0e3a024c08c80cd019e032c40881e103de147c3db8089074e13dc0ce889c82fb108c000801d02ba05bc0af88790a1616344b58729098203f433c811902fa0c5413586b282fb05740b7809310dd05be0ae8001003a24d421186cb028a01040c2816f062605140be8040830b09ec13c86790d6605f60f2805906ce1c8a0b7c8470cf105a61dc89e082c3273c47a415d8ab20dd4000414584ce134426989cb089e0ebc17740fd877a212207ac41d0ed10076000801d0d4e0dcc088401d8002007407a814506e603f20adc1dd091903f634b88c9072e0e9404986990d2a1874257800107d60ad44d185330c1e056c44a84e50a16181443584ff09c2171c07e415b8b6a16c43f1860502b221e4434886b042608540b385f682a704843bf414581ea040e00083750c9903d607a83730001020e3998337010503d600e800106ce108c39183370309020e184830d061616f2034c3750cc1007600080690d1e0dcc00084af047e193434c86950c3a1a5c00e83670d3e0b2419b80ad00261a8c05d85f307aa019c041409d842e28d2033c0ad095e100c416832103d617fc28387a70a9a229c118821902f9004e2578a030b7e16e42dd85930f5e184414b829910d223ec46784df08da019c2148012810728d410b804c80d3020c034809c81e312bc29085ed0a4a162c30783a50c0a0a5c4c484de80d300041b9836700d102ee2df85bb0af61844059c8f9046101a620584af08461c74386862b0e4601a419b80ad088e10ec202897d0b4216942cc82c706b612842df82190436164c28985030166024406140b3806202b414c894f0226079c50584a0813f0744170409d80020dcc52e40978d7a1a12023c119011a011c3eb40838002020c1ba86508107000411f8a1880f7044c4b84069895e13144f281a90bfe1814089812103c21e9c2ed851f031a0af40b0840880c309340a0817c809b0124020403791920e9404989a3056e00da023c8a5018100de3d7843902b9007608c831a802f1ec43eb40158772133a009c3a51201003e1cb84c68007105432c400189b60a4c19f802f00061b540008009847a1a82000c0030526136c1688663067e00bc36a800100121aec0f2800f0ec6099c13d80410d061fcc14a858d0a6a264439280590205003e26d8293067e00bc00186d505a2198c000800915521aea005c1210a3d002613c8277069a1d8a000c00102b6000c00487630d76206c49c4009800617c414984db05a2000c331834d01ba12bc35d800102961c4c31c87370376010410b800b001d000626d8293067e000c00087631552000c00485f0801717fc00587a702e605b2004c0030d76136c149833f00021d8c004804105a2198c1a680dd095e00bc36a87130c721cdc09d816f042e002c007c8fb098a0e941cb800f0b121e9c2be897908dd003e21b829703ba05240de400b842e12bc2ff86090f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x81c0b341858c0a003c31a8733030906ce18581b28497107c39141858b1a18140c2422d89da11cc36b8373109d089620e868e8363163430281b082d7024c06d80ad02d5079e30487e30bfe16dc2f980db0da506de2d788ec83670c2449b87328363003c0c2c43901e21ffc4f885a282932a5433c410587160412021c04309e503b6276825700870524076400d836606c40068042808f02b40234147847a1a7a023c047093626f208fc7af001e1e3c26384cb0a1225dc25882f709fd03c61d289fe801f12cc00740e58d161a0c34386850d221a02059cabf09f5025637582650d0100be119823502f605e43e9400181ca00bc1b78000809702b402540598742134a000c4db0c02000404a8749015a0164059804b879a012a072c369005d02ce26d822c80f316242c587a70f5e21644534065918a022c42f4061815a027a02cc373005d012e20688a704960d42017c02f06c606140178059030601e404a811f03ce0104025847d0976136c0a381b70166084407280dd03ea04943df85890b1a1e9c2be810110f614d443e824f1292138450a838101e20184237817900c907d63aa8a9b114e1aec065ca530ae502ce369898d0da9012e1648183019607d407280dd0166049402540b38976060c3aa80ad0096027c11280b302260484040808f0aca16243ca882310ed07d636586d5024a23a4402829083cf0cfc14f80bb03ce039615d80ad01ca07d434142bb8da60ace0b48680853f06dc20f87590ec2039436c41b78d961c8c0728724823f0db4017c293030a047c253800106ce00ba08fc185036e016408f807883eb04640cac08b019d047e14984db028e000401786d1012a1d240fa867f01fa0104108841f023e229c2b987810afe1e5c432814b02ca065435b820108ae2a7a0fac08b015a28e20c2c23d00b307d402c818505370d8c34e41f580b20d8c21181850e4106de365872101920002065c75905361d8202cc079012a136c065804100b2051c00081f50d2e1b2c391872102be182c1b68724805f136c01786d080b306dc0fa86970e460a7c3948059131a1c9202cc3b700b220cc401429f83e2016439286e10bc9016642280590cf107d60fa84230d3e1a8414dc125123d07d61b681b7816e07d40db8378845b298c000874a83eb136c53c80010e41047e08f80010e9d06de26d81b7000206f2065c22d067e032c14d80bb053e07d2155c08b0aad0a7e11680cb05360cfc05d81c508461a7c117866d079a022c4a687d5101d0a761d98816853708b4065884b053607d634b86cb0cf2057c0fa429b883e216c36c81f50d0d0a463698a270da9032e1168267035e032a13bc4d3089e0e82065c267045a212c4e584d109a60ecc0658453074108b626d8277028e000434e86d1045a1c8213bc0b709b61804000869d0e921c84056803506f21a7442281450cfe1d3c08c81f11179094e0f683ec845b057c116422f86da1a82116c4db05261a74017803501fa27e433f4221887a1022011c36100460e3210ec44d087e169210ac397067215a2109c50d0b4e0c9a0f9c725083a1d7a0f1c0ad0f4e16dc0f941c18232276a0cfc0c9005d01e604a81c1033e01e4109876301ca0d8c3ad40e5819203920c5c08b013d05a608c808b08c901e60e08363033e070404a836d095e03240c58079042a05a203cc71100f2078a10ac2af041e05720b3c459092501e60aa8167095e032438886350eaa1efc324858b07961ebc4348a1b10d601e20c5c4af09ba1cdc30981250315078e25786350eaa11e4491416982d203240f1421386da07020fac11901161fac14c419f833e1b6c0fa81ff847a1a9a0fac19f022107ce50388a6833f07041b1819e83df107c365419f833e070404a836d03de08f40f341ef89b6180435081e30d3d079e36986d5015a1e420cfc1c108461c74386862b06da1c940cf8a5f06c61c8a0f1c3cd0c91070604a84db05260704064802f00020fac397870f0ea205a40e841e1882a1c820e8c3670e9107060e081850da1070611e81c0839b10543a641c1894e07020e5c6cb038b108c34741c180021c840dec4230d3906e611e86d0836f0d9c30041a988421a720cec4250e9d047e26d818514f5025608f80950526136c058416f8bd219fa058c36b06ea051c1684095823e194405886690c2e195c32d80c90002197c1b6866306c619841b78659012a192c0b786670192000432f819d12850256064809482df032400080bb026e194c13e860b02ca193a058c6510192000432f836d0cc60d8c33086510192196c32b86171516297c05886150b261f8c2bd81fe823f061411f865f047e0db433181a90cd208f4326811f0cce0734325816f039a2534325411f847e06a4334836d0cc608fc11e864d06c60dbc3308659079a0fc408f82e30c9506be26983bf07661894177416f8b22174c2c4865b0cae185c1b1836f0cc205bc32c41a9847e08f432681a90cc62aa4550864f0c961f3c2f541a9847e08f450c864c833f185430785930f5e253c4d689f4833b0dbc20c865880c3085c3d3857d020205b443284df03a210b403083db0aa2179a0cdc4210d1d065e08c87ed12ea0a7a0c3ca4700390616253800082fb127411a4061842e12ec030816c824f049c0e2416f894a0c620b4c0a5075502ce25380b282bb12b451a4153861a1ab2081c0c9122103c60648a30819f) (ReplayFast.packedGroup 6 0xcca061c3bd099e188c36c82bb089e205c1ee84eb08ea122409783fc817b02f406187f30012031c14c85890b1a16443d385b70a6a174c070826712b619cc0f688b50d0208f43cd866c81c31a0c3f9867b0cee134c1c7889f0cf208f41b4866d0d02053c02f40c78d0e1fcc004833f047a19b4063826712b619cc0f285f5116a1a1416a8680818f1a1c11e866d09a6272c1e28387082e13ac23986848187002413d884309a2272c1da843105dd02fe25681e2817b0024422823d06e62acc336402d88fa0fac20a80e48013002401686db012e0d543b140978db602942a5403785de0f94277402d801200dc0168373001d00b619f80b701221b5438987370c72027406d80a501521594285811f0f4e163402d81710026025c11c401388e62874208400f852602541b3800f013a036c05280a90a161634388875910460612007c3eb0d9a188436486cb0db20d9c36980ad0026044c14c89e90b12162c01687a70f5e229c21c80f1001e0c52009c001017a048400985890b1616dc3d785f3087203c400784ff0b8e0cd2009c00110460a5c28282bd0b96079c19a84b3002502f625680ad053227a42c482d303c502563ee8a0908e6239c3ce84110f0a05fc42a806f8aea0a3a01bc03706e6024436a80a506d2047a01bc33f016e01bc035823901221c9436a87130e6e18e404e80db006e02a4285858b012d01ae1b3806b012a027406d80a5003602a428587330e221d6404bc8230361025603586cd0c421b2436586d70db21b4c5018299052e16e408987af057901be23e806f01221c9436a8a6f0ebe1c4c39b86390126083c04e80db0152029c2b2856d0f4e15243dd800d00b622ec0bc817b0242217415b809481230bcc17c406f86ce29a4048811302420fac23e806f0126083c04e80db014a006c05e85650ada1ccc38887230eae1e9c2a487bb005e016c15b817b012b0d3c1d28213081e0b62048c36714d201bc049820f01b605ac2b2856d0e661c4439187570f4e222450a80c7006600ba037c6710c461b2c36b86d3083a05743478041045a0a2c42a812f042a13a43c2406b8b161e042c485b701b61b2c36b8a030da5012605286d68087083c2b288bb0f4e0036019802d005d002600487190e8200343b181250092010c3b6842505321cac2c4858d0f4e16dc29a814f00be0da43ad405f815a229c3bb8231149a2ad2021c049001200343b1812500861bcc10b805f06d21d6c05688b5114e15e444480e880bf060c02f40438092060c0048689001a1d8c092864504ca01ac1b4875b0e62010c145806f1412167416181dd03c626da037c75b015a04943b488c1034501ae00480490306003402fc33f016e1cac07a82d506f1012600481fe801b08f4005876d06e60384353400b8d4e1f741b98a0901ea1caa004c009001a012433b861b0cf602b4179868300be1a1c4b585890b1616343d387af0a6a229c118843901e2003c10d821902ea16842a284fb0016053a02fc1830fba0dcc504814880930034004804900be0bcc0ae863b0ec201041898a8080bf0d4c0c1833f016e0bcc0ae863b0082099402f8473141215d41bc82db09d613b424883e910aa01bc035838701e5017e132863b015a0d4c0f982cd0ebe05dc0d185730aee15e43d3878f0a1e22242cd85890be60f1c2778855065e2a3c0f2829500be030c3c5818e80bf0cdc01480bf0f8e0b72024c00d0012017c0ae804101220dcc205815d008212b404a87290e1a1c74315896b0092162401580310f4e078c0c6810e812b00d4024c0ad095a0d4c4f48113024202542c4858d0f4e16dc0f18535114e08c40d982ad0186086c024409592d624944c94091882e025c189876680bf060c3ee837314120b8c056805f0c5a1c9c0d185790b360b1a02fc265015a107401a80970c7a1c5439c81ab03ca03b41458855025e017c10a83c7131e17cc10d85bf0b26144c2bd8295018608c408980498122283a006c00d0cf61a041b38048801b00240068095023d0c5610d82190f11047e399811f0ea902561b4809485ab11cc50e8a08812b0be4451400d80120c541b3875903e20a5c2c4858b0f4e15743d780f1001e14e43888733087213d428d86370c6a010404a89c901da1ae442a844500be131452c800d093a08cc16a8234862b060c3ee837306ce2824515430b918e227a171c04102bb12d40ae4049823e1a0a004c0490011057619b815c80930c2c0248041047a187434a86990d4a085c28a82e280930c2c11e86a500920c4e0f68445052e16242c587a70f5e0c364fd88a6861708f417986a1047a1f7450486a3047a0dcc20a8696861308f40a383670d4100260a3836700120be609282990b22174c4ab811e85ef1ed426242c78be60f1c277828b10aa04bc10ac7ad07620b1a0aec21702b9004e1798609042a164c00942f3824a1ecc14c849d1165085605680010bfe18243d38593114e08c414c82970432044c0e4800b0a0a28042e5821506690b8e2c485ff052e254415e411f8002047a16ac0a913bd0b1e275847105de0eec195411f824a0e6c3d98299093a125425985890b1616443d3811f0ba608d42e38a0d01520f6215ec0f1001e27c212cc211119503563d389be8087095c12c8a4b0bde03541f48042857711541e184ce853f13b4269890b0523272c268842f05dd005622a8014840f105c3504167865a)) (q (ReplayFast.packedGroup 6 0x13aa011c0ad019d007652a82ee802f02341ce80468013000400480170eca00743b780230d52109439681250532163429a814f0b1216dc3d3871b0e8a017c1b4875c8047000400480170eca049414c858b0f0208f406d86dc802f000400483670eba005c05286dc803b11f400080090e361d14323801d0dba024c06d820f013a02942b2856d0ad6142c054875d0f4e1eec2ee858d00b605c40118765024a26ac14a802900c607740c481c906d214143bf86a90e5a064c0a58893056a088428040238012000400e86dd014a239200ec00100121c6c3a280170eca04940488771047a045c35486c303ca0a542c4858d0f4e16dc29a814f00be1d741b48742802f000400483730e5a08f4372400f8f7e1d8a005c05d10aa1df2004c00b0012023408c8023001e010c1ce82990b161634484853513661b4a007c00b004600240468119003a005c024806b047a0e7408c800f0e661d6404b869e803b002c011801d0012023408c833f052602dc239823d06f2282416182db11e2077414a85890b1600b43f280330f3a15d427581d307d20a3c1c38a2e806702fc3ad402d817e1d52011c01d00160024046811906a6008c1b48089005a0e7401982990b1616444848a4280670e74046811900021b6431f873d0e52036c107809d121215b445d88cb0152162c2b985cf0f7600cc19c829500b60d3c0e482d70a0a0df2044c01308e60b540c8894114aa156a011c0090046022411e8369073a046404a87290d2e1c7404bc127053216242c5858d0f4e1e3c29a87a1029e277204ac39d02320c2c41b86a48047002c004808906d208f40114089803a08f416a406b82321d6c4ac89b280931d540078762805b05a436a40238e4a1a844d08760803b00745348023005a01243ab402d801600240468043073a011c04681190e661c4401686d2808f06dc4d9404381c21b52011c00b003a002411e80230086003c3ab40438012003c20b81468047008c046804301221d6c35380ad136615c40d140438ec6011c3aa401d803a0da452e40238ebe02443b4401d86d2002c004808d0232007406480230e4a1c3438e8727073a00b61078909117614b42c58573052a018c0174023811a10543af88970fb2036a00ec369047a2a8a006c5330f1e003200ac4170d2d00360468a1280170024005837306ce010c0b486d2801700340058009047a0d9c533800f811a02b4256801d001e14cc0168040801b002c0048293012a0dcc00a800d0232008c021c0ad014a0224365402394d2023439987110da61c8c3ab804311f900361498095002a29a41b983eb028a0104006800f842e02b40c3400d81ca0c22005c00b001a025c1b9800f00d50036149800b06e6002404a8367012e023408c83a9008e29a439987110da61c8c3ab820f117624242b9800c801700240468119001608f406380f10eda0dcc0f880230e5503c60048119011a005a063c0170d4d002e1f58293012a0dcc11e836700160ea40638047011a1d5c39189910a6214cc3d3878f11522202072c7570e46085c4c885711101031e0238308802f0ea414c8017064a162a061c2ff05b900b63c78267138d005642983df09d6076c3488015051e0d9408382ca802b00541ef898510a60bbc1d7838d04aa134a011c2950f4a264200bc017053100260118009005a030c06d80a50a161a042c687bf0299030e061820f02b2142c2c687bf018e03860528754818f0da455d40c385260ef407e84cf017a0dcc052824a805b008c0648001018619dc33d8687041e036c05285650d021e9c1b4805b0cf205c401680130d061a1400689aa8187008c0048293018603841e183b501ca031c17780ed88e2261446f84ec81cb0e3c14980c301260da4072872901d322bc06d40e586d20ed41e180e505de11c4227898509da0f9c3c6828f0302074c24740e584da1344227803e81c30a4c00480230186024c064833f016e134c424827d0082083c2ca85650ada142c3d3857d0b6e22243dd858d10fa038406381b30ef207d409289ab0e3e246414a8063014a1ae405480a703be285c1cc82f081c3008c0048849041e032402085950aca1e9c43e850b0b1a15b43dd88890afa134c13e82930186024c1b480d70e521d8438b873d0d7e027405480a700b604944d58919052a285403181df0fa6285c291814105ea14fc48940d79092133c15d844f05de25041f1838d08ea13bc06b828e81870ef407e84cf017a030c063c0a50eb1030e1de84cf01fa0aec22780c305de04ac1ee8915051e11d427540bd90a60f7c05e80ff09d6076c14740c3877a133c15d844f05de0f743f084ea817b214c1ef83650f1a13ac1fe8489018d008e05e80c30daa049436486210ce2002401182990b12163c2c887a70a8e174c12d80e1071e0f0c1da8127113e0fcc40b86cb078e109c1b484eb0da611dc05683c90dae05ec11840e1824a134c2678849107610dc36281ed116a1b4c1b486cb063e121c23089d28047002405e86710db20aec06186d50526158c13686c500460ed426682ef08e2261427681090f1a0a3c1f481d306d206042474023842e1b6409280b7099e113c40b80e108e6276401188c30da503864a084eb0da60f1c4c7402387c6008a061c0bd001219c407e83bd099e211c41d80c308fa07b4362821705260d9c1b986d3131e22d41e3810b09de0ff43c680c785fa) (q (ReplayFast.packedGroup 6 0x1ac0208995047a19c41b180670da501ae135823d0e76272c2698453053901a622b8201099e121424683bf1331018e0048049047a1b440b4867e809309f4034849709a1006e00d809d0d3e01240208063042e229c3d385890f7e08ba033c217114e1e9c0e040498036018c0078363122e19b403b86a106de006c3538697059202f435286030945006e03c800f035602740248041041e01dc0358097096a006c0488113024a023c04080b90e261cdc31c87550ec2019c04a85730f4e09343c087af0b12088c21c882305d1025e3b180970eb501ae03c806300ee02741b782c905260124107804100d6191439584150ed201be3ce878d00dd01ae25a80090036044c090812500d602b44df809f0ae61e9c04780810f0215fc2c48223049a0a5c0e3887680ef0db4031401b8066006c05687330e2201da048c09f003602b4054875b0eb21ccc388809080930124031836d013a01e4062c7f3018a022c07040c58fe6008c159404980f2003c031809d018a049400781bb0092178a062c36d151902761b1806280f3018c04e8063001e002411e86db06c61b4c4148671018a1b541d18078818b0fac021407980f2253204ec04106c60db411e86d50da6085c09288c280c7031400487510d3a1c3c318872f001e02dc06387490e6a02b404e8a11011e0204107867f0196010425a89bf0ae615e43c0857f0b361e54126824f027e01dc08980630b3d032e00485e8818f002406287510d3a1c3c318872f001e0274063804100ee049423f40c7801202dc04e8a1102dd0316004869d013a03140308748818b002434e809d0f26142c2c687bf08fd027600481b8812b084425a80c90b0215f42c485ff052e1314221833d0a49024610884b50f7200bc2b2850b0afa1634302824f052e0c442624077842212d414c85890b1615f43c087af049a093c3dc87971056131409f842b00ee0dfc04785f680c70e0c1c08358805f20ac3de87b8801f003c004802f0d3a19b4346811900c61a9c04a869f018a07b40488029013a1a3a014c2671362134c14f83b3051a00a2062c0090d3a1a941b782c9017b282452e409580120a6a031c00f005e19b434680090d3a018c22281970b161ebc26583a3045d018e004869d0d4a0dbc34b83630d3e0b2450486a3058a02fc2c4836d129a1a82017c02f00c60254063823d018a046405e86b9013a1aaa05ec11903da032c1b780cf14da03cc2c886cb0ba60c7c44f89d3071e118405e84ce819f04641b6809d0da9032e12986d2818f031408c80090e9208f404e86d0818b0d8c00483690dcd025600780090cfe025409280e4812322d40204063801e0024031823d01221aac35b805f06c603cc35c4091847a033c07880c701ea0dbc1648119019612b405680f30d96024429880c5082a1b5c239841109d605c41e382310af2166c169835c812302b416487a7012208c42398aaa8197032c36940f58db21d64079c08b041e14dc4d940c78012031a078c11900121b4404e8748819f0d8c00483690e9e1c8404481cc80c7002433f866f047a19c41b180470d0100be0078009019e049401787510d1208f436d83630116008c3ad402f801e033c078802f047a05a4355402f801e033c0788125047a018c1b180f3015a112401740f384fe1b4a078c125001e002433f80e5847a19c41b180e1841e230c34040cf8012025411e80c78086022c3c9856d11120464004899f00d60db40e8409d815a0652035c06b0e95025633f836d0d0501be239879d082221540ec806e805f0a642c4858b0f4e1ebc52c817d0989003e004800f012a00bc35b86ab06c61ae44df87a70b120db43df86ba812f0494024402f8012003c04a802f1096010404e8363018e011c04b40c7818e04941e08363099e0dbc15d844f05de032c011807f057d032e164872311c215943d3805b082a05c44818756818f0d8c023836d0ea9027600480950782085c267836d0daa04941b186d3015a229c45a857903da222436c80c106de0aec227807f057e0bba017c009001e0254397870f0da20324107809d024a23842b2856d0a161e9c444858d137e29b414a87490e9e07ac1b480890e421d3450a802e817b10dc49e409d80121b4406e829309321d2c2678849017a011c3a4409590860f0403d4047819626fa007c047024a002404a800f0d6e1aac01980ad06c61ae2007c047012a0fac04e86db02ca1e54285858d001d027609282990b12162c3d387810f5e018c1b188e10da6112418640918da61b2c36b82c5017d018e09282990b121e9c557858b0f020024397870f0da2019c3ca8063015205440f581df0121025604a823d0d1902560ff8009024a0a642c4858b0f4e1ebc03d823d0892131424e8363114e1a7a03dc23d0d39018e092896f0b161e043d787950f26275c0a88163010213ec28189fd096608743c4839f0ff5011e004804700c6002402f823d001202543a587130e6e18e436a807b00d502561b68094812f1b4c5618758812b002439786310e1e1b440e8807b815a26fc04f85730f4e0204047878100f502463ca816313e501ee2c480b3052e077c03d406b86c61d52023c009008e018e117869c808f08f4023405f8d6e0db435d40478012010c023874b06c61d54024c0ad0065011e004836d006602b40e840438da20db436a403385321ea4033402d8fa20172014c3e90522) (ReplayFast.packedGroup 6 0x90412287070cce0004007876e81730f3405c4005800a03a2072c00501c90246002809080170014005412d800a22aa090c0050241044e002811282530014094412b800a07ea093c00510a9032e002883c80bb001446a4057800a07e202ac00510d9013e00282828053001402e402788821d3a003c007000b009c0c180050482032a013c027000a00a41b785c8804f001402785eb004e0ddc2e44027800a013c2f5823f1026090c064812705a2175401384210c821054083404f800a013c2f185d508460da42e4404f800a013c02b8055101a002440581270be208ec4508812824f00141b985c9024e108c2ea4127800a0dd42f5804f00ae01541b6880d06e617241b385e3066e08f4409806b0a4d00762ad801c804b009400e401380260072044c0890039048e2058a94824321c400e411f8816297208cc3f50039045e490801c822b102c4ec41138b3a0072087c79d0039042e2ba801c820f282400e40ff91fe007207ec8f1003903d60bf801c81e3100400e40eb88220072070c4730039033e1ff801c8197202c06582450c31032e0028001001e178205ec28509d900a6211861e803b02f43328029003a1c140658183048d007600e875f019e0db43a640cf819e00741b9875e819f00743af87270cca09043518035019e0d9c3ab40cf8cca00a43ef86d6803b03ac00e892a811f09cc519402d842228f200ec0290dae03ac351815f003a1bbc108802d0d0a088c2b68889011e1c9c1bb83690cca02943ab408f80521b5c07586a302be00743778211005a1a14111856d1112023c38288f304861992016c08f0e0a00b43b4809984ea03c408a402d805a1d3401486d7003a1bbc10880eb0d46057c1cd8139044500b6016836f0e4d00b607580e0803b03ac52e808f0e0a18f404c80cf0506097c01681fd003903c622a8a24805b023c382863d0132033c141825f0059033e31e8053041604b419788d50869026604c80eb14b902661b7868500521b5c07586a302be0fac3a68099045615b43dd80ce803b292c12b81a503aa0072075c08f04821c12074c83d03ad03960948091034203ac0df40d78422094206ac0350555023e047874d0012199405ec24506ee2972047c0010ed6023c351836f0cb9023e0c1808e8143083c05e40818b262492014c23b0e0a00a406a874c805308ec38280010ed602041b180290ed2035c050868507460392050c0810c7a243405040d781ae08fc11e86a306c61d5c2c4858b0f4e1ebc42c89c281af08fc332823b0e0a1efc0724081847e035c04080e586da1d7a040c23b0e0a1994000876b01021bbc06b82170f7e16243d389c306c61d5a06bc0d70e99038621186a281af08ec38280d5801208fc33240cd87b6179c1e583d102a60b841cf83f90246141201ec7a71116141c27d80cd0079033e1bb836911b21992065c001001e1daa05ec39b0b2d023e1228081801e199203bc11b055501d618182c080d703542d6401180d60044237816d10ca137c03a813d126501be056818a80d30d8c3ae406182ee0392023c0610d8e011c349823f0caa038433e4061843e011c12380b1008e1a4c3838a5b019e032a023c23d048a1b1c32a80470df20da41b9836f0e021c0c45086fe808f08f436380bd0e02091432a8061047a1b1c0348709048a195405e8701015a0b3c164820f0e0e032431486270dee024c0458081011e1bfc33a836d0e0601dc3858047044e1b7c25a89bf0ae615e43c0857f0b36088c0aa824f00de1c14162835d11a60f3c2cf40778caa024c37f836d0e06022c33a820f131a1b7c08e822680d3091432a80bd0e0202b4383823d0d8e01a438580d7013e022c03b86750176136436f86af012a18bc23740d78e021954041c093010502f612287070caa08f4363836306ce1bfc38180bd012603a406d856d0f76224c510838f01ae19d2074c24506ce1c0c1b186ff0e120e6c11e86c70caa024c07440a5811626ca034c7010e0e083c05286ff0a2a15943e187cb0d2601a435740ed86be0b22070c7070306033c1b4836f06e61c1438087470dfe1c0c07680f10b7e1ebc289857b011a228436380e10e120e6c51d870b14120b6c490843713ce229a070c3ff01c103c6067870503061c1c2dc80f114e603b434d40f1819e1c142dc81830e0e11cc50482c30ef6287438040ed815a236c2f982c3079a282438540cf819e11a2070c67504de080c26940cf81da03843638177047e1954383836f06e60da437f87030e0202b400b867501e21c2451d870b046215e42cd85f3078e033c27540f18406210a076c0e10d8e1c1c076844f09a2133c13d846906de0dcc17340ed8e1203b41b4846881db0bb43838701083a1be41b783730dfe1c0c51d80ed0e150396294857b046d038633e836f06ee0dcc1b486ff0caa1c044508702819f11cc55240cb94121c12063ca6b082a1c12062c50b0936234205ec19f0e150036006808c8097129c02540b982361fda04ec4b10876130a04bc32f0921025610887ca812309a409481a10501023604689b280f300043a980090cd501de049808b0dfe0f0433a406b849a073c26f406786c60b22031c2e505da117a00dc217114d003e004800f0036018c34e89950cda019c13c826b0d1e0104045821106da203c35040679396134426984530766251a031c01b001e018c4ca806706c60db4062406780c6)))) (q (q (ReplayFast.packedGroup 6 0x2fc058868d00021b0c06686b3019e022449640cf817e027435780b10d1a2a4c066c0bf013a02dc0c0836f0d6d02760678241019a19bc05f805f0d1a027435c883110821ada04ec09d0d19033605f805f0116090434688ad0ada222447980a50d660da435c409d86d2027202fc05f019a090434640cf84761aaa066c42302921aca02fc0bf016e060402f40bf8c9e0334327837714b61afc05f864f048a041c361800104861aba066c24508421a3205fc4150d650236046868d0177090412286af0c9e02c600081390d85023605d87c30162090c327856d1112108c359836906de052435c808d0d6d02ee3378275016302c41bb809c8163060435b80a386de027621186b281230ddc3e0407f870e05ba03dc29703d6077c0c3406f84c2197c33382770169019615c81928073019401c84cf09a20f0413a870b016201e2032c44f00c900e6421827b0c4a00e2032c03909b201bc03286a880df00e442186dd09b21b0c0a884d30cd609d4058406580721b0c424803910861b740b28065107e1c2a032c03910861b7437a821100ca1d4c1b182450eba1e540f4866a80cb0024122866a80730ed401c4049876a210a022c12f021605ba00dc23f047a1a7432f841700de008c37f80010ea608f434e801b0d6e041c1618195008a0da43a4812503ca02fc4db404580de008c37f800101121d4a013c2010925006e00d8437008a1ba401380230dfe00043a9823d0d3a085c02480e1020e122c16d8a70809308f434e80490cbe0ddc0f0404980461bfc44087a70b121efc0324027803610dc07180270ea1006e00d87530002024200dc0910036038c3a880490e9e01ec02286e903e221fa024c0450dd2085c00d80e30ea212d411e869d098a17fc30487a70b26220414b80e102b5006e03f875108b6114c4b480490cfe09e4269816b071e115c3a780450dd2027405187490036162411d894d0dfd028e08d83690e4208ec44f817f0dfd006e3d3801a80ff024402286e9096a01fc3a784c50c12164c4b5807a80ff068402286e9047a1a7401186ff00021d4c051815300fd028e01186ff096a0bdc092809d847e197a037c06f0e9d0116022809184761bfa022c04500021d4a022c23d0d3a0114037874f00ff105c097406f847a06a2022c04504c617e412e40458bd20412011c1330192090c120865f0d3a083c0118177008a15943d38237015a1d241b48a9680cb052454b404584821a743e18132804704cc120869d0046090c32f820f155a1e9c45381310e91008e0378753004604cc10782410d3a01143a88065023a1ada032c4bb041e18c438781ab00220e8c1c9839f0f86159428587a70afa181423781910f0d011602288190d6d011601182410d3a090c32f8133008a1c841b48749137e03dc2b94045848206f2011c2410d3a090c32f81330dd204f40228751103202ec4a2867f1422046c01180d50e920da43904045827a01bc3a986e90266083c120869d0486197c0af811d00ca1adc33f820504e2011447b80e5012203640d040458dd204cc107813d00de1d4c08e86b7019e090c32f82410d3a057c032867f04e212bc064821f08fa18c4387804f054e01140b380a312d20e3c1c480ef00fe22b42b2856d0a161e9c08085d30c0a016c46784df013a05d4066413d84821a740a48a70826708ec368406f84821a740378129882e0382037c1330196082c248832f0e422954121824100de04a40bd8025128203b44c28968826709040a0869c8253090420e869c80df0a1c0a7806f02a6068409e86b680df0a1c0a784eb02661224094806f0cfd053e0ae84ef0196082c0a7415d82ba0154014814f82d2124a09ec2870356053c099815d00aa00a40b4849101c2090420b869c826713bc4c284eb019625a42448133060a04f20a7c063029e1154227896902d6054c26982a109dd053e26884cf029e05ac4b48471130a13b40b182a3091d01be0a6823b0262197c368806f0e9104a6094816d0279068622c845112d1067e0ae84e9025612420cbc3a30d9d06560a48131059105460ab88eb0ea6108c049872d06d21d740a481ad104d04fe0a88984819b04fc066403d827e00f20c9c13f0f11064609f8978831f04fc25f418d827e14720c5c13f0a09062609f851e830f04fc28341598cfe056432540a3814623dc022804e830b08f455c41818c9e0024357417f8ff2253209fc121027e1b3420b823d0d31022611e80890592041a030c4ab00c105f61f583c482f70fac1bc413587d604d20b7c3eb07d104f61fe813c826704cc09e416d876204f20b5c3af027905a6198813c82c70fec09e415d87c204f20a9c3dd027905461ef813c829f0ee409e414d86ea04f2098c367027904a6098813c80bb0174143812882930dcc09e413f827e105c1228698827f196c0a4814d0df604fc004800f0e5e10741b7871c829b090420b86988293196c1b683730e5e1c74004841d0df6090434c414786da04f20a2c6b706de1aca033c36f00cd04fe09f814500021cfa0a2c13f0002105439680c905a20dbc03c413f808e001c20980f0827b157c103813d027d004610884b5019220ac01786cf0bfe1e9c2be81010021050620b810e827b04f41228662827f0904381413d80021d9409cc183001d04be07084ea811f0384038c4ed09d612340388109024e074c147405984e6023c02c40e98306) (q (ReplayFast.packedGroup 6 0xb24078800d00060384087810b00ce03ac07a828e8007058400780028037006c005801d016e04bc0bd844f08aa299200dc00508fa011c0058415012d002e00e847d000a011c1b7800b065e0ca41bb801b00420da4044809d05b60bbc256821701e2003412381390cbe00b419b864b149200fc08984cf012a122400f879509d600a42b283c703b21e9c2db835701d6103c119401b80160ca41978041024e006a010c0f108fa0014023836f06ee002425a801d001a032410883690122091c09c830f0cbd006e48384ed09de0bbc23a83e50051002e1bb800b08fa00140238021004e010400d836f003a002425a8037047a04e4430800d0c2e195c32f80290736208407c802f0c12026c04385930fc602cc03d403788fa0014023836f0042002400580270082012c224878701021822013c00b0042006c1b7847d000a011c093810f06ee00240a0801d08fa0014023823d0272018c006400b8036009c08280f70076049c01b800a80770ddc02080f1001a08440028021004e03dc082843706de032400d847d008e002417784b506f61e1c02e85ff0c1200a42be894b0fc603e43cb87b90f8a0554508800f00aa197c071824e804f009c002837701e2091a010c00506ee0084078812d048d008600d805d00520ddc23e8005008e0da4048887306de007400f8493099e042411e8139001a197c01f820f017d007e08584a908fa0014023843708aa0bbc1bd83e509de0a340208417042e003c02580550cae197c00f833702ca23841a481030aca15ac25e87a70bba08d402d8409015e05e4032401b86de0074002805106ee0da40448021003600ec022843708aa0bbc02980fd022a0b74158807500e604d4524804904da00340208165011e1022029c04506de0084104807f022a0c02022c01b00420dbc08b8115018500ee02b80ef0925006e1b78377000a008423e804706d20244028801d0036015c07e8493022a10dc16e84170562003c01d401b88fa0014023801d06de0ddc004836900a2006c006804502de014c031c0a10cbd014e002847d008e04e40a0812e801319a40048750808b0dbc01082e500c602dc08a882480370dbc1bb800506d2007423e8047047a006c004864d082e045c0318044807719a432f839b066e16cc1a3402180da03f423e8005008e105c0288053004200ec025401d8292007420b801d0306065408340978cb20024390401d88fa0014023800f003a1a5c1228658803b105423e8005008e003c0a6801d0c99015630b82450c39009620b806680271a7c450864c800b001400987c906de008c11d800d02920ddc00980050482193449f88a10d3d004e09484ed01960a2402a8097000a1f2427680cb051201540c1802500260462012c23b02c20032002c02504820a1c002820b0025009612082cf0592047c01240138486004c17d8a77002708ec00683630046024c0098423082a038407f8145017a25044a38041027e041422782290d4d004e1b18023012611f449f88ad082e15941b480130f4e05c402d414581c2295208cc02502320b22044c2ed011103a607486a481e303c411d818481e3051400085e1047a1aa420b80f0828b08f4090823f0281048e09186788283105c0254059828e01e201ac0590069009e0138034810b021401a40e581ca00d2031c1ab00c504f640c80348267070c01a40df81be00d202bc057006904b64178034822709f401a410983560832082c451006903de22c803481df115c01a40e3810e177a06cc17101d5025626c81650069023e3cc8094803b043c097819f02a6023c17e801c819f04b401a40c78f2e00441c980c6819b083c0cb40c78a1618142b2857d0f4e083c257882b0f0e11bc1cf8190817f28f4325407f820e038405b836906ee052427684eb05b6042c022807f09220a9402b81d3048e018c517828e80271ca40838013059102ee0bb812081230b3c048836f013b1984004874880c3108c1b7872a8097003c3264017801a1b7400086c700c2108c36583690da6005c3288149001a012c36e401786ee1b2a006c0170ca2003436c837703dd005e00b800d01761b62030c2410d1d005e363800902721b441b781ca801b0034328801f06ee296c063400d801a1b1c00486d106de1b2c363800f00c2002404e86d0801b090434780bf0486194400b80cd0d960dbc1b486d1001a1b4a066c24303060b3c20b80e100ce041c0bd80ed128226142788817054a2952063c6cb044a041a021c2050069005e00b8043002e002436380bf830605240ca86cb083a009200bc6db018e1b2c1b783690da21b4c00486c7002e02fa063c061038902fe33882750ac5018612081390d8d017623a849103a613b2006c0ad066e012c00686dd0ce20a1c02e86c5096a085c030810f054a044a05dc241033502262388089130902de08580e1091a015403840a381460234420836f0df1028e37f80a30163008c3a740a3814606a2046c08d01461a7437f80230339028e12086fe811b2104063408989da04240b7405f874a170201ac0bf011a028c355809300be00d436080890d720da45538a510ade16d2051c08d017e02dc11d8180811b023435b409d883a019a046c0bb01461a32044c06b13d500d605f80b7013a06040a280890d5602fc04e86af01621a3405b81810d6e00d44a289f90cde02343fe406780ce041a044c09d0d5e) (ReplayFast.packedGroup 5 0x15942b687a70afa22243dd887d1116261c03e89190ef206240c5853b031e004c237824f014e0342009c0090126036c2b687bb123203242b287a7130e142c302857d000600e43b8839b1336260c19d805f01ae10ac4bf400d80060014004823b002e002c23e80b1000e083c34584bb0c96024c30d80c902b2027c2b2856d014e02a43d3857d11121eec445824f00fa2464068853b0311001e0048003000a08ec00b847d0162001c00689ef08fa02c40048003000a08ec00b8007001a004c3ad806b1521004e00382411135003633588d70cd1001e11d8017000a284423e80b100120e740058007041e04f451e81b50cc215b41b487bb11261962003c23b002e0014508847d01620034004811b08fa02c4002823b01ba005c508839d00160924042826109a602d40b281b5060a132403b83070ada05f42998019005614443dd837b0182039c3bc800701f6034c09d84f8801b002408d839d001608ec00b80c90082083c2ca8259117e15942b68019005600c4288810d001a04f40b2819902e6050a006c2af0079002e11d80170482083c002864d00061aa4004800b00460d8c34f800d0d4e02e408e898d00990036120800b0046003400283630d3e193400486970476005c0798293011a19b2005c23b002e0904002864d0012003434b820f0192024c00986a7002a15b42b587e30f761774449889912520e3c336849b01be09d40b284d5086e002a00ac241000a193411d80db002d004e12080050c9a08ec00b89ef001100361b7800c801f033c020400d848208ec00b8005001211f40588369002500260a48131001203c400b847d001a051c058800f150a00540418696802b00240788017001a11f40a380b10192024c0078a85066e108c0af870d104e083c05689c50aca0d2401887a703190036002800308fa0032007c005000611f4120800d80b2011a004c47d000600143358001008e08ec00b82410c9a1f0c2b287a70011002e0d38528800b09141bb8004801302ec02d40058486000c23e804700022142001c0050006002c08f8a5b000609140834005848a000e23e8005008e00340058097082a11f40028047003a000c006800901c201c4085812f086e0f1c00781390256197c248839b062e1fd4265400f825e002c0768106801b002c0068659082a250a006c47d000a011c09c801e8007002c0018041010a006c0128267001a03241b1800f0592196410788e10aca1e9c20a80e111de03aa007c47d000a011c00180410042006c005802504ce0034042801d024a04e40338165001e048c06a8014804b06bc00d402184da04da00fc0250095000e124800b08fa0014023801b06c6))) (q (ReplayFast.packedGroup 4 0x2c0068110801f004400980050012090411d801701ba003c00a86170cae241406380aa801f002400880130476005c003836301ba002c31a871102be031c00740158022004c004898d001d004e11d8017041e04740088007067e0a4c051806100150046003801106de001c1b1823b002e083c1648007067e002c0648009000a000c23e815f002a19ac330865900260f3401a806f0f96010420e856509761e9c08084e700b6118406c4015811622b42b68889014a224439140138cd60334334401180162acc006c36f000f002c11d80170012001423e80b1000e00343258423106219e41b48680801b08ec00b847d0162002400889ef001211f411d8017001602c40088093001a004c00a8827035a02d412082de802b097c0a581570266010c02780e50551004e23e80b10012004411d8017001620c421b801304820b7c006825f08aa113c53a401388fa02c400480110476005c049800b041e0e6c00988e3018a232a009c00908fa02c4008823b002e0034001800b05d612bc0af81f68023002400180050cd60264334847d01620e6c11d8017041e090448286ce801b11f40018005001208ec00b800b0162083c020800d002619ac30b8657013219a41cd801102ae1b3a009c041001a11f400280090476005c00580b1000e083c064809301b6) (q (ReplayFast.packedGroup 1 0x11c0018005001601e400080688017011c000866b015a002c0788016801719ac0928032800f000c005800711d600440038013001a0f0406f400d801e) (ReplayFast.packedGroup 0 0x242105c000841301d10006004847d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2165092 : (runProg 6 (evenMask 217) (s2165092,get4 s2165092 0) p2165092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2165092 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1221,(R u121 (R u113 Z2529 113) 121),Z3874⟩,⟨Z443,Z1581,Z2863,Z3972⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z3325,Z4071⟩,⟨(R Z964 u91 91),(R u37 Z2291 37),Z3593,(R Z964 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1309 u28 28) u30 30),(R u52 (R u50 Z2660 50) 52),Z3903⟩,⟨Z485,(R u92 Z1633 92),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3992⟩,⟨Z775,Z2029,Z3385,Z4105⟩,⟨Z1051,Z2344,Z3665,Z1051⟩⟩,⟨⟨Z267,(R u124 (R u92 Z1438 92) 124),(R u50 Z2764 50),Z3932⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3158,Z4015⟩,⟨(R u1 Z823 1),Z2122,Z3449,Z4128⟩,⟨Z1127,Z2374,Z3746,Z1127⟩⟩,⟨⟨(R u7 Z339 7),Z1530,Z2806,Z3952⟩,⟨Z661,(R u37 (R Z1888 u5 5) 37),(R (R Z3234 u31 31) u64 64),Z4051⟩,⟨(R u50 Z880 50),(R (R Z2222 u105 105) u123 123),Z3545,Z4149⟩,⟨Z1187,Z2418,Z3822,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1227,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3879⟩,⟨Z451,Z1589,Z2888,Z3978⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),Z3331,Z4077⟩,⟨Z976,(R u101 Z2311 101),Z3614,Z976⟩⟩,⟨⟨Z141,(R (R Z1313 u30 30) u58 58),(R u37 Z2703 37),Z3910⟩,⟨(R u27 Z499 27),(R Z1656 u128 128),(R u57 Z3013 57),Z3998⟩,⟨Z787,Z2049,Z3401,Z4110⟩,⟨(R Z1075 u69 69),Z2348,Z3690,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z303 7),Z1447,(R u50 Z2771 50),Z3938⟩,⟨Z599,(R Z1813 u97 97),(R (R Z3183 u30 30) u58 58),Z4020⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2140 u44 44) u58 58),Z3479,Z4132⟩,⟨(R u7 Z1135 7),Z2383,Z3756,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1534,Z2817,Z3958⟩,⟨(R Z678 u30 30),(R u101 Z1895 101),Z3257,Z4056⟩,⟨Z885,(R u124 (R u108 Z2257 108) 124),Z3566,Z4160⟩,⟨Z1195,Z2430,Z3829,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R (R Z2645 u116 116) u123 123),Z3883⟩,⟨Z455,(R Z1604 u91 91),(R (R Z2910 u116 116) u128 128),Z3983⟩,⟨Z762,(R u101 (R u71 Z1997 71) 101),Z3337,Z4087⟩,⟨(R u92 Z1001 92),Z2330,Z3618,(R u92 Z1001 92)⟩⟩,⟨⟨Z158,(R (R (R u27 Z1362 27) u28 28) u31 31),(R u113 (R u101 Z2732 101) 113),Z3921⟩,⟨(R u27 Z512 27),Z1712,(R u57 Z3110 57),Z4003⟩,⟨Z800,Z2057,Z3432,Z4115⟩,⟨(R Z1098 u30 30),Z2359,Z3710,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1472 u30 30),Z2783,Z3942⟩,⟨(R Z621 u5 5),(R u52 Z1824 52),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4025⟩,⟨Z869,(R (R Z2168 u105 105) u122 122),Z3506,Z4138⟩,⟨(R u7 Z1148 7),Z2392,Z3760,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z370 71),Z1540,Z2834,Z3962⟩,⟨Z701,(R u37 Z1906 37),(R (R Z3262 u123 123) u128 128),Z4061⟩,⟨Z917,(R u124 (R u108 Z2265 108) 124),Z3572,Z4167⟩,⟨Z1200,(R (R Z2456 u44 44) u64 64),Z3837,Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u27 Z1250 27) 57),(R u52 Z2653 52),Z3896⟩,⟨Z459,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u57 Z2922 57),Z3988⟩,⟨Z770,Z2022,Z3359,Z4099⟩,⟨Z1028,Z2340,Z3645,Z1028⟩⟩,⟨⟨Z185,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2755,Z3925⟩,⟨Z547,(R u50 Z1729 50),(R u57 Z3117 57),Z4009⟩,⟨Z810,(R u57 Z2070 57),Z3439,Z4122⟩,⟨Z1112,Z2369,Z3718,Z1112⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1496 u89 89) u125 125),Z2795,Z3948⟩,⟨Z635,(R Z1840 u44 44),(R (R Z3210 u122 122) u128 128),Z4030⟩,⟨Z876,(R Z2193 u44 44),Z3519,Z4143⟩,⟨(R u71 Z1174 71),Z2406,Z3776,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z395 1),Z1544,Z2850,Z3968⟩,⟨Z705,(R u37 Z1912 37),Z3321,Z4067⟩,⟨(R u27 Z932 27),(R u108 Z2271 108),Z3578,(R u27 Z932 27)⟩,⟨Z1212,(R (R Z2461 u44 44) u64 64),Z3861,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,(R u121 (R u113 Z2532 113) 121),Z3875⟩,⟨Z444,Z1582,(R u52 Z2866 52),Z3973⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),Z3327,Z4072⟩,⟨Z970,(R u37 Z2294 37),Z3595,Z970⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 (R u50 Z2663 50) 52),Z3904⟩,⟨(R (R Z490 u66 66) u73 73),Z1634,(R u57 Z3010 57),Z3994⟩,⟨Z776,Z2031,Z3386,Z4106⟩,⟨Z1054,Z2345,Z3666,Z1054⟩⟩,⟨⟨(R Z269 u5 5),(R u124 (R u92 Z1439 92) 124),Z2767,Z3935⟩,⟨(R (R Z570 u28 28) u44 44),Z1765,(R (R Z3179 u58 58) u64 64),Z4016⟩,⟨(R Z833 u49 49),Z2124,Z3452,Z4129⟩,⟨Z1128,Z2375,Z3752,Z1128⟩⟩,⟨⟨(R u7 Z340 7),Z1531,Z2808,Z3953⟩,⟨Z667,(R u101 Z1889 101),(R (R Z3235 u31 31) u64 64),Z4053⟩,⟨Z881,(R u124 (R u108 Z2252 108) 124),Z3550,Z4151⟩,⟨Z1191,Z2420,Z3823,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1228,Z2594,Z3880⟩,⟨Z452,Z1594,(R (R Z2906 u116 116) u128 128),Z3979⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),Z3333,Z4078⟩,⟨Z982,(R u101 Z2317 101),Z3615,Z982⟩⟩,⟨⟨Z155,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2710 37),Z3915⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R u57 (R u27 Z3014 27) 57),Z3999⟩,⟨Z788,Z2051,Z3413,Z4112⟩,⟨Z1076,Z2351,Z3696,Z1076⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1468 u30 30) u31 31),(R u50 Z2772 50),Z3939⟩,⟨Z602,(R Z1814 u97 97),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4022⟩,⟨Z864,(R (R Z2141 u44 44) u58 58),Z3495,Z4133⟩,⟨(R u7 Z1139 7),Z2385,Z3757,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z363 71),Z1535,Z2821,Z3959⟩,⟨Z680,(R u101 Z1896 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4057⟩,⟨Z891,(R u124 (R u108 Z2259 108) 124),Z3568,Z4161⟩,⟨Z1196,Z2435,Z3830,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1244 57),(R u52 (R u50 Z2648 50) 52),Z3885⟩,⟨Z456,Z1606,(R (R Z2911 u116 116) u128 128),Z3984⟩,⟨Z764,(R u101 (R u71 Z1999 71) 101),Z3339,Z4089⟩,⟨(R Z1019 u116 116),Z2332,Z3619,(R Z1019 u116 116)⟩⟩,⟨⟨Z159,(R (R (R u27 Z1363 27) u28 28) u31 31),(R u101 Z2736 101),Z3922⟩,⟨Z515,Z1723,(R u57 Z3111 57),Z4005⟩,⟨Z804,Z2059,Z3433,Z4116⟩,⟨(R Z1100 u30 30),Z2361,Z3713,(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1473 u31 31),Z2788,Z3944⟩,⟨(R Z625 u5 5),(R u52 Z1828 52),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4026⟩,⟨(R u50 Z871 50),Z2170,Z3508,Z4139⟩,⟨(R u71 Z1163 71),Z2394,Z3762,(R u71 Z1163 71)⟩⟩,⟨⟨Z386,Z1541,Z2837,Z3964⟩,⟨Z702,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125),Z4063⟩,⟨(R u27 Z919 27),(R u124 (R u108 Z2266 108) 124),Z3574,(R u27 Z919 27)⟩,⟨Z1202,(R (R Z2458 u44 44) u64 64),Z3840,Z1202⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u27 Z1251 27) 57),(R u52 Z2654 52),Z3897⟩,⟨Z460,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u57 Z2924 57),Z3989⟩,⟨Z771,Z2025,Z3372,Z4101⟩,⟨Z1032,Z2341,Z3658,Z1032⟩⟩,⟨⟨Z186,(R u124 (R u92 Z1433 92) 124),(R u50 Z2758 50),Z3926⟩,⟨Z548,Z1730,(R u57 Z3118 57),Z4010⟩,⟨Z811,(R u57 Z2074 57),Z3443,Z4123⟩,⟨Z1123,Z2370,Z3719,Z1123⟩⟩,⟨⟨(R u71 Z332 71),(R Z1497 u125 125),Z2799,Z3949⟩,⟨(R (R Z647 u69 69) u73 73),(R u108 Z1849 108),Z3211,Z4032⟩,⟨(R u50 Z877 50),(R Z2194 u44 44),Z3524,Z4145⟩,⟨(R u71 Z1175 71),Z2408,Z3778,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1545,Z2858,Z3969⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),Z3322,Z4068⟩,⟨(R u27 Z935 27),Z2276,Z3579,(R u27 Z935 27)⟩,⟨Z1215,Z2463,Z3866,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1223,(R u52 (R u50 Z2553 50) 52),Z3876⟩,⟨Z446,Z1583,Z2869,Z3975⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),Z3328,Z4074⟩,⟨Z971,(R u37 Z2296 37),Z3596,Z971⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u52 Z2666 52),Z3908⟩,⟨Z493,(R u92 Z1637 92),(R u57 Z3011 57),Z3995⟩,⟨Z777,Z2034,Z3388,Z4107⟩,⟨Z1064,Z2346,Z3670,Z1064⟩⟩,⟨⟨Z287,(R u124 (R u92 Z1440 92) 124),Z2768,Z3936⟩,⟨(R (R Z571 u28 28) u44 44),Z1773,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4018⟩,⟨(R u65 Z843 65),Z2126,Z3456,Z4130⟩,⟨Z1129,Z2377,Z3753,Z1129⟩⟩,⟨⟨(R u7 Z341 7),Z1532,Z2811,Z3955⟩,⟨(R Z673 u30 30),(R u101 Z1891 101),(R (R Z3236 u31 31) u64 64),Z4054⟩,⟨(R u50 Z882 50),(R u108 Z2254 108),Z3563,Z4152⟩,⟨Z1193,Z2424,Z3824,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1229,(R u52 Z2601 52),Z3881⟩,⟨Z453,Z1595,(R (R Z2907 u116 116) u128 128),Z3980⟩,⟨Z759,(R u37 (R u7 Z1974 7) 37),Z3334,Z4079⟩,⟨(R u52 Z989 52),(R (R Z2325 u105 105) u125 125),Z3616,(R u52 Z989 52)⟩⟩,⟨⟨Z156,(R (R Z1339 u89 89) u122 122),(R u37 Z2716 37),Z3916⟩,⟨(R u27 Z503 27),(R u37 (R u1 Z1672 1) 37),(R u57 (R u27 Z3015 27) 57),Z4001⟩,⟨Z798,Z2053,Z3424,Z4113⟩,⟨Z1079,Z2353,Z3707,Z1079⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1469 u30 30) u31 31),Z2773,Z3940⟩,⟨Z605,(R Z1817 u97 97),Z3204,Z4023⟩,⟨Z865,(R Z2142 u58 58),Z3501,Z4135⟩,⟨(R u7 Z1141 7),Z2388,Z3758,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1536,Z2824,Z3960⟩,⟨Z685,(R u101 Z1901 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4058⟩,⟨Z892,(R u124 (R u108 Z2261 108) 124),Z3569,Z4163⟩,⟨Z1197,Z2437,Z3833,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1245 57),(R u52 (R u50 Z2650 50) 52),Z3886⟩,⟨Z457,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u57 Z2919 57),Z3985⟩,⟨Z768,(R u101 (R u71 Z2000 71) 101),Z3341,Z4093⟩,⟨Z1023,Z2333,Z3620,Z1023⟩⟩,⟨⟨Z161,(R (R (R u27 Z1364 27) u28 28) u31 31),(R u101 Z2742 101),Z3923⟩,⟨(R (R Z540 u73 73) u91 91),(R u50 Z1726 50),(R u57 Z3112 57),Z4007⟩,⟨Z807,Z2060,Z3434,Z4117⟩,⟨(R Z1102 u30 30),Z2365,Z3715,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z327 71),Z1476,Z2793,Z3945⟩,⟨Z628,(R u52 Z1830 52),(R (R Z3208 u125 125) u128 128),Z4027⟩,⟨(R u50 Z873 50),Z2183,Z3510,Z4140⟩,⟨(R u71 Z1171 71),Z2401,Z3763,(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1542,Z2841,Z3965⟩,⟨Z703,(R u37 Z1910 37),Z3318,Z4064⟩,⟨(R u27 Z922 27),(R u124 (R u108 Z2268 108) 124),Z3575,(R u27 Z922 27)⟩,⟨Z1205,(R Z2459 u64 64),Z3841,Z1205⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1253 57),(R u52 Z2657 52),Z3899⟩,⟨Z461,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u57 Z2925 57),Z3990⟩,⟨Z773,Z2026,Z3382,Z4103⟩,⟨Z1041,Z2342,Z3661,Z1041⟩⟩,⟨⟨Z261,(R u124 (R u92 Z1435 92) 124),(R u50 Z2760 50),Z3930⟩,⟨Z551,(R u50 Z1732 50),(R u57 Z3123 57),Z4012⟩,⟨(R u1 Z814 1),(R u57 Z2076 57),Z3445,Z4124⟩,⟨Z1124,Z2371,Z3722,Z1124⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1498 u89 89) u125 125),(R Z2802 u114 114),Z3950⟩,⟨Z652,(R Z1867 u116 116),(R Z3232 u64 64),Z4033⟩,⟨Z878,(R Z2195 u44 44),Z3528,Z4146⟩,⟨Z1182,Z2411,Z3780,Z1182⟩⟩,⟨⟨Z410,Z1546,Z2859,Z3970⟩,⟨(R u7 Z723 7),(R u101 Z1934 101),Z3323,Z4069⟩,⟨Z940,(R u37 Z2278 37),Z3589,Z940⟩,⟨Z1217,(R Z2485 u128 128),Z3868,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1224,(R u52 (R u50 Z2557 50) 52),Z3878⟩,⟨Z450,Z1588,(R Z2883 u64 64),Z3976⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z3330,Z4075⟩,⟨(R u52 Z974 52),(R u101 Z2304 101),Z3613,(R u52 Z974 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1312 u28 28) u58 58),Z2700,Z3909⟩,⟨(R u27 Z496 27),(R u92 Z1638 92),(R u57 (R u27 Z3012 27) 57),Z3997⟩,⟨Z778,Z2035,Z3390,Z4109⟩,⟨(R Z1072 u69 69),Z2347,Z3689,(R Z1072 u69 69)⟩⟩,⟨⟨Z293,(R u92 (R Z1441 u91 91) 92),(R u50 Z2770 50),Z3937⟩,⟨(R (R Z572 u28 28) u44 44),Z1788,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4019⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z2138 u44 44) u58 58),Z3477,Z4131⟩,⟨(R u7 Z1132 7),Z2382,Z3754,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1533,Z2815,Z3956⟩,⟨(R Z675 u30 30),(R u101 Z1892 101),(R Z3237 u31 31),Z4055⟩,⟨(R u50 Z884 50),(R u124 (R u108 Z2255 108) 124),Z3564,Z4158⟩,⟨Z1194,Z2427,Z3825,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 (R u27 Z1239 27) 57),(R u52 Z2604 52),Z3882⟩,⟨Z454,(R Z1600 u91 91),(R Z2909 u128 128),Z3981⟩,⟨Z761,(R u101 (R u71 Z1988 71) 101),Z3335,Z4085⟩,⟨(R Z991 u28 28),Z2329,Z3617,(R Z991 u28 28)⟩⟩,⟨⟨Z157,(R u27 Z1355 27),(R u101 Z2729 101),Z3920⟩,⟨(R u27 Z509 27),(R u37 (R u1 Z1677 1) 37),(R u57 Z3106 57),Z4002⟩,⟨Z799,Z2056,Z3427,Z4114⟩,⟨Z1092,Z2358,Z3708,Z1092⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1470 u30 30) u31 31),Z2781,Z3941⟩,⟨Z609,Z1818,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4024⟩,⟨Z866,(R (R Z2143 u44 44) u58 58),Z3503,Z4136⟩,⟨(R u7 Z1145 7),Z2389,Z3759,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1539,Z2829,Z3961⟩,⟨Z699,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4060⟩,⟨Z895,(R u124 (R u108 Z2263 108) 124),Z3570,Z4164⟩,⟨Z1199,Z2439,Z3835,Z1199⟩⟩⟩,⟨⟨⟨Z61,(R u57 (R u27 Z1248 27) 57),(R u52 (R u50 Z2651 50) 52),Z3895⟩,⟨Z458,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 Z2921 57),Z3987⟩,⟨Z769,Z2011,Z3351,Z4095⟩,⟨Z1025,Z2335,Z3644,Z1025⟩⟩,⟨⟨Z164,(R (R u27 Z1365 27) u28 28),Z2753,Z3924⟩,⟨Z546,Z1727,(R u57 Z3116 57),Z4008⟩,⟨Z809,(R u57 Z2067 57),Z3437,Z4118⟩,⟨Z1108,Z2367,Z3716,Z1108⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1495 u89 89) u125 125),Z2794,Z3946⟩,⟨Z629,Z1831,(R (R Z3209 u122 122) u125 125),Z4029⟩,⟨Z875,(R Z2191 u44 44),Z3512,Z4142⟩,⟨(R u71 Z1172 71),Z2404,Z3764,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1543,Z2843,Z3966⟩,⟨Z704,(R u37 Z1911 37),Z3319,Z4065⟩,⟨(R u27 Z926 27),(R u124 (R u108 Z2269 108) 124),Z3577,(R u27 Z926 27)⟩,⟨Z1209,(R (R Z2460 u44 44) u64 64),Z3854,Z1209⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1288,(R u52 (R u50 Z2659 50) 52),Z3900⟩,⟨Z478,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2928 57),Z3991⟩,⟨Z774,Z2028,Z3384,Z4104⟩,⟨(R Z1046 u5 5),Z2343,Z3663,(R Z1046 u5 5)⟩⟩,⟨⟨Z264,(R u124 (R u92 Z1436 92) 124),Z2762,Z3931⟩,⟨Z557,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3124 57),Z4013⟩,⟨(R u1 Z817 1),Z2117,Z3446,Z4125⟩,⟨Z1126,Z2372,Z3724,Z1126⟩⟩,⟨⟨Z334,Z1529,(R Z2804 u114 114),Z3951⟩,⟨Z654,(R u37 Z1883 37),(R (R Z3233 u31 31) u64 64),Z4050⟩,⟨(R u50 Z879 50),(R u108 Z2201 108),Z3531,Z4148⟩,⟨Z1184,Z2414,Z3820,Z1184⟩⟩,⟨⟨Z440,Z1547,(R u52 Z2860 52),Z3971⟩,⟨(R u71 Z739 71),(R u101 Z1936 101),Z3324,Z4070⟩,⟨Z950,(R u37 Z2285 37),Z3591,Z950⟩,⟨Z1220,(R u121 (R u113 Z2525 113) 121),Z3873,Z1220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2165092 ok2165092)
