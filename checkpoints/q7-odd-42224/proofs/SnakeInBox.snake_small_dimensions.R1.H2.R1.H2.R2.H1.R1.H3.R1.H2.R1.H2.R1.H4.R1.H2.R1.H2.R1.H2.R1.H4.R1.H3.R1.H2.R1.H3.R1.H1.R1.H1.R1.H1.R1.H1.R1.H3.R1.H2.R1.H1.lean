import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2366288 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 131407277777063) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 15503581351) (lf 208915598770268) (lf 15503581351) (lf 15503581351)) (node (lf 17114325179) (lf 94568200896536) (lf 17114325179) (lf 17114325179)) (node (lf 990910679573217428) (lf 131955623329876) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 10805715085) (lf 132506789159081) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 141304359002337) (lf 16040468655) (lf 16040468655)) (node (lf 15369576645) (lf 11274936360) (lf 15369576645) (lf 15369576645)) (node (lf 123709622509721) (lf 17047715964) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1253401) (lf 8855504637150434525356) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 3408201) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695949) (lf 109964048269376) (lf 1695949) (lf 1695949)) (lf 1008927827197329612)) (node (node (lf 106113677910169) (lf 8892402629997261095088) (lf 106113677910169) (lf 106113677910169)) (node (lf 12752044182) (lf 3482023) (lf 12752044182) (lf 12752044182)) (node (lf 132505178579145) (lf 14227767375) (lf 132505178579145) (lf 132505178579145)) (lf 9445746397716005191888))) (node (node (node (lf 1613973) (lf 127008828350631) (lf 1613973) (lf 1613973)) (node (lf 1044928033423917192) (lf 1153060609606779068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1441187619047604256) (lf 13892780056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 119311441748167) (lf 15302574180) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11879587985) (lf 1941613) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 141304358772929) (lf 1450033) (lf 1450033)) (node (lf 127008023060679) (lf 123156577386536) (lf 127008023060679) (lf 127008023060679)) (lf 14967070931)) (node (node (lf 972865490711117960) (lf 140203907735787) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 132504104607889) (lf 3424597) (lf 132504104607889) (lf 132504104607889)) (node (lf 15906513101) (lf 14362869824) (lf 15906513101) (lf 15906513101)) (lf 140202833862871)) (node (node (lf 123708011454609) (lf 2056403) (lf 123708011454609) (lf 123708011454609)) (node (lf 172627486793770) (lf 3375485) (lf 172627486793770) (lf 172627486793770)) (node (lf 123709085524113) (lf 15301640271) (lf 123709085524113) (lf 123709085524113)) (lf 15504023779))) (node (node (node (lf 13490069641) (lf 1071984270166769830) (lf 13490069641) (lf 13490069641)) (node (lf 102266259734699) (lf 140204578693311) (lf 102266259734699) (lf 102266259734699)) (node (lf 1153027620231053472) (lf 125354526933016) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 999917878962176198) (lf 2080982) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 5704458261) (lf 68726792429613) (lf 5704458261) (lf 5704458261)) (node (lf 132503030849709) (lf 1157563658807279808) (lf 132503030849709) (lf 132503030849709)) (node (lf 7969930299079227113608) (lf 138549740404776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 6510321749)) (node (node (lf 12819112095) (lf 140203773452463) (lf 12819112095) (lf 12819112095)) (node (lf 1540260) (lf 3408225) (lf 1540260) (lf 1540260)) (node (lf 778319) (lf 131954281152576) (lf 778319) (lf 778319)) (lf 8265145767599913156766)) (node (node (lf 11611218085) (lf 16980599019) (lf 11611218085) (lf 11611218085)) (node (lf 16980123837) (lf 3473789) (lf 16980123837) (lf 16980123837)) (node (lf 14698586323) (lf 16107823216) (lf 14698586323) (lf 14698586323)) (lf 195719848296484))) (node (node (node (lf 647199) (lf 128108608659625) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 1153061709118423230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 55530505183301) (lf 17046896664) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622509781) (lf 16913318012) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 10671562903) (lf 139104396091621) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766697) (lf 3211535) (lf 106114751766697) (lf 106114751766697)) (node (lf 647245) (lf 116559775957036) (lf 647245) (lf 647245)) (lf 139103322218715)) (node (node (lf 14966841503) (lf 1657386792527724592) (lf 14966841503) (lf 14966841503)) (node (lf 12752044182) (lf 3424613) (lf 12752044182) (lf 12752044182)) (node (lf 1827023) (lf 15301640259) (lf 1827023) (lf 1827023)) (lf 1585320401323032608)) (node (node (lf 1417381) (lf 17114816699) (lf 1417381) (lf 1417381)) (node (lf 12953575583) (lf 1753095) (lf 12953575583) (lf 12953575583)) (node (lf 186923151433748) (lf 2080975) (lf 186923151433748) (lf 186923151433748)) (lf 1044961022799544484)))) (node (node (node (node (lf 1351817) (lf 128108608413863) (lf 1351817) (lf 1351817)) (node (lf 1384489) (lf 208915598770268) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 105563317338136) (lf 17114325167) (lf 17114325167)) (node (lf 972894631594852500) (lf 138552693194836) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10805715081) (lf 1080992018976014504) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 141304359002305) (lf 12819226791) (lf 12819226791)) (node (lf 14295867589) (lf 13892911144) (lf 14295867589) (lf 14295867589)) (lf 119311441666201)) (node (node (lf 720660063086346376) (lf 9298226494919463764140) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751733905) (lf 3195211) (lf 106114751733905) (lf 106114751733905)) (node (lf 1925327) (lf 12885549120) (lf 1925327) (lf 1925327)) (lf 1135030266232520908)) (node (node (lf 123708011454623) (lf 9445818464107209818288) (lf 123708011454623) (lf 123708011454623)) (node (lf 532521) (lf 3252619) (lf 532521) (lf 532521)) (node (lf 114912724066449) (lf 14228774996) (lf 114912724066449) (lf 114912724066449)) (lf 9445746397716005191840))) (node (node (node (lf 1613989) (lf 131407143297191) (lf 1613989) (lf 1613989)) (node (lf 1044931881915957384) (lf 1153060608667254972) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115691421873) (lf 116558433779736) (lf 106115691421873) (lf 106115691421873)) (node (lf 122609976631447) (lf 1884374) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 14027071633) (lf 68727060930661) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 141304224686305) (lf 62125695672361) (lf 62125695672361)) (node (lf 117661570236615) (lf 125355600674856) (lf 117661570236615) (lf 117661570236615)) (lf 16846151899)) (node (node (lf 3959644179) (lf 140203907735783) (lf 3959644179) (lf 3959644179)) (node (lf 8855301943827497320592) (lf 3473749) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15906480325) (lf 123158187999296) (lf 15906480325) (lf 15906480325)) (lf 140202833862815)) (node (node (lf 1351717) (lf 1859795) (lf 1351717) (lf 1351717)) (node (lf 172627486793754) (lf 3391869) (lf 172627486793754) (lf 172627486793754)) (node (lf 8265082710607389065360) (lf 15302516836) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 15772475619))) (node (node (node (lf 11342651529) (lf 1071983720075411622) (lf 11342651529) (lf 11342651529)) (node (lf 128655344124075) (lf 140203773386943) (lf 128655344124075) (lf 128655344124075)) (node (lf 1153027620096835744) (lf 15436283928) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 972895731106496662) (lf 17047486560) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1253525) (lf 139104396091627) (lf 1253525) (lf 1253525)) (node (lf 106114751783081) (lf 3227907) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560226109437932765320) (lf 17047027752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389402717)) (node (node (lf 14966595743) (lf 1974385) (lf 14966595743) (lf 14966595743)) (node (lf 1540244) (lf 3490145) (lf 1540244) (lf 1540244)) (node (lf 909391) (lf 138551351017536) (lf 909391) (lf 909391)) (lf 1843297)) (node (node (lf 1384613) (lf 16980599003) (lf 1384613) (lf 1384613)) (node (lf 16980091053) (lf 3506557) (lf 16980091053) (lf 16980091053)) (node (lf 119861130461395) (lf 16912449615) (lf 119861130461395) (lf 119861130461395)) (lf 1603340847750348836))) (node (node (node (lf 647215) (lf 132506789404873) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 1153061708313116862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 55531042054213) (lf 94569274638376) (lf 55531042054213) (lf 55531042054213)) (node (lf 119311441764553) (lf 2080998) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 14429659287) (lf 132507057823949) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833321) (lf 3359035) (lf 132503030833321) (lf 132503030833321)) (node (lf 745551) (lf 14362705964) (lf 745551) (lf 745551)) (lf 123709890928845)) (node (node (lf 1318945) (lf 141303419347177) (lf 1318945) (lf 1318945)) (node (lf 1556646) (lf 3457381) (lf 1556646) (lf 1556646)) (node (lf 1958095) (lf 13422420040) (lf 1958095) (lf 1958095)) (lf 123710025212121)) (node (node (lf 1876133) (lf 208915598770268) (lf 1876133) (lf 1876133)) (node (lf 17114341567) (lf 15301640199) (lf 17114341567) (lf 17114341567)) (node (lf 186922681532436) (lf 14363033684) (lf 186922681532436) (lf 186922681532436)) (lf 131407277777123)))) (node (node (node (node (lf 1613961) (lf 131407143526599) (lf 1613961) (lf 1613961)) (node (lf 792726454291169416) (lf 1153060609606910172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 17114325151) (lf 109961363914776) (lf 17114325151) (lf 17114325151)) (node (lf 990909030104334484) (lf 17047388244) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 11879456905) (lf 16040960235) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 141304358904033) (lf 16040452263) (lf 16040452263)) (node (lf 15369674949) (lf 116559507521576) (lf 15369674949) (lf 15369674949)) (lf 1008925627771322520)) (node (node (lf 972865490711134356) (lf 1957999) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 132504104607913) (lf 3244363) (lf 132504104607913) (lf 132504104607913)) (node (lf 128657491869900) (lf 13893107776) (lf 128657491869900) (lf 128657491869900)) (lf 1826911)) (node (node (lf 106113677861009) (lf 9445818464106941382832) (lf 106113677861009) (lf 106113677861009)) (node (lf 532505) (lf 3449251) (lf 532505) (lf 532505)) (node (lf 132506252353741) (lf 1753167) (lf 132506252353741) (lf 132506252353741)) (lf 9445746397716005126304))) (node (node (node (lf 10268844169) (lf 1071984270166999238) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881915941000) (lf 141304358985919) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1153027620231151792) (lf 14362542104) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 118211661586583) (lf 16107880560) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 14027202705) (lf 62129722662957) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 141304224686273) (lf 62126769446957) (lf 62126769446957)) (node (lf 126457663258823) (lf 15436415016) (lf 126457663258823) (lf 126457663258823)) (lf 1810525)) (node (node (lf 6107389979) (lf 140203773485287) (lf 6107389979) (lf 6107389979)) (node (lf 12684927125) (lf 3490133) (lf 12684927125) (lf 12684927125)) (node (lf 663631) (lf 125357211287616) (lf 663631) (lf 663631)) (lf 140202699612375)) (node (node (lf 55528357404707) (lf 16779067602) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953559227) (lf 3416479) (lf 12953559227) (lf 12953559227)) (node (lf 8855378520966094717072) (lf 1884367) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 195720318328900))) (node (node (node (lf 110512261177481) (lf 132506789404901) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 1153061709118554334) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 131951596797976) (lf 565315) (lf 565315)) (node (lf 999917878962077846) (lf 131956697071716) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 14295441557) (lf 132507057873069) (lf 14295441557) (lf 14295441557)) (node (lf 132503030849705) (lf 3514795) (lf 132503030849705) (lf 132503030849705)) (node (lf 8560262138234951729288) (lf 105564659515436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8389369941)) (node (node (lf 12819095703) (lf 1657386792662171728) (lf 12819095703) (lf 12819095703)) (node (lf 1343636) (lf 3514795) (lf 1343636) (lf 1343636)) (node (lf 1712335) (lf 17047224384) (lf 1712335) (lf 1712335)) (lf 1585320401457348688)) (node (node (lf 15369314469) (lf 17114816747) (lf 15369314469) (lf 15369314469)) (node (lf 1564735) (lf 3539325) (lf 1564735) (lf 1564735)) (node (lf 1744981) (lf 16913129596) (lf 1744981) (lf 1744981)) (lf 1062977070778040516))) (node (node (node (lf 9961593105864873607174) (lf 132506789404841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 1148555359906676926) (lf 11879702695) (lf 11879702695)) (node (lf 13758963909) (lf 105564391079976) (lf 13758963909) (lf 13758963909)) (node (lf 119311441764505) (lf 138554572243056) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 14429708439) (lf 139104396091597) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766673) (lf 3506497) (lf 106114751766673) (lf 106114751766673)) (node (lf 876623) (lf 17047060524) (lf 876623) (lf 876623)) (lf 139103322218701)) (node (node (lf 6509830169) (lf 9445818464107210014928) (lf 6509830169) (lf 6509830169)) (node (lf 1556630) (lf 3506533) (lf 1556630) (lf 1556630)) (node (lf 1712209) (lf 131954818023496) (lf 1712209) (lf 1712209)) (lf 123710025212113)) (node (node (lf 11745435815) (lf 25502392428) (lf 11745435815) (lf 11745435815)) (node (lf 140200686117039) (lf 2080775) (lf 140200686117039) (lf 140200686117039)) (node (lf 1531274456545656852) (lf 125358553464916) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 128108608643271)))) (node (node (node (node (lf 1351829) (lf 131407143526567) (lf 1351829) (lf 1351829)) (node (lf 1044931881915957412) (lf 1153060609606910140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1581121) (lf 10201194520) (lf 1581121) (lf 1581121)) (node (lf 122610110882003) (lf 15034138720) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 14026940553) (lf 9224444023324234498218) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 141304358904001) (lf 16040583343) (lf 16040583343)) (node (lf 1026937276964864197) (lf 14362673192) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 14967087323)) (node (node (lf 972861642219094152) (lf 132507192090855) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 132503030800529) (lf 3391829) (lf 132503030800529) (lf 132503030800529)) (node (lf 14027432133) (lf 116561118134336) (lf 14027432133) (lf 14027432133)) (lf 140202833862875)) (node (node (lf 123708011454617) (lf 2056419) (lf 123708011454617) (lf 123708011454617)) (node (lf 335897) (lf 3219847) (lf 335897) (lf 335897)) (node (lf 132505178579089) (lf 1753295) (lf 132505178579089) (lf 132505178579089)) (lf 9445746397715736690848))) (node (node (node (lf 11342585993) (lf 1071984270166999206) (lf 11342585993) (lf 11342585993)) (node (lf 58827831877675) (lf 140204578824415) (lf 58827831877675) (lf 58827831877675)) (node (lf 1153027620231151776) (lf 123155503644696) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 122609976533143) (lf 16913186940) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1220629) (lf 68727060930605) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 141303419248833) (lf 62126769446953) (lf 62126769446953)) (node (lf 1477224663142154308) (lf 131952670539816) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 68725987057749)) (node (node (lf 10805829783) (lf 140203773485231) (lf 10805829783) (lf 10805829783)) (node (lf 12617810068) (lf 3539285) (lf 12617810068) (lf 12617810068)) (node (lf 647239) (lf 15436611648) (lf 647239) (lf 647239)) (lf 140202699579551)) (node (node (lf 55528357437477) (lf 17114833147) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559213) (lf 3441021) (lf 12953559213) (lf 12953559213)) (node (lf 14430150867) (lf 16107044943) (lf 14430150867) (lf 14430150867)) (lf 195720318328868))) (node (node (node (lf 647185) (lf 128108608659657) (lf 647185) (lf 647185)) (node (lf 59926672416805) (lf 1153061709118554302) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613893) (lf 138548666662936) (lf 1613893) (lf 1613893)) (node (lf 999917328870719638) (lf 17047519332) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1745045) (lf 139104127639725) (lf 1745045) (lf 1745045)) (node (lf 132504104607919) (lf 3547567) (lf 132504104607919) (lf 132504104607919)) (node (lf 8560262142083443769480) (lf 13892943916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 123709890978005)) (node (node (lf 14966579351) (lf 1657386792662171696) (lf 14966579351) (lf 14966579351)) (node (lf 12819161239) (lf 3391845) (lf 12819161239) (lf 12819161239)) (node (lf 1695943) (lf 1753155) (lf 1695943) (lf 1695943)) (lf 1585320401457348640)) (node (node (lf 15369314469) (lf 17114816731) (lf 15369314469) (lf 15369314469)) (node (lf 12953575599) (lf 3383707) (lf 12953575599) (lf 12953575599)) (node (lf 186923151433796) (lf 2080847) (lf 186923151433796) (lf 186923151433796)) (lf 1062977070778040484))) (node (node (node (lf 113261375897744) (lf 128108608430249) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819243183) (lf 141304359002353) (lf 12819243183) (lf 12819243183)) (node (lf 14295834821) (lf 109962437656616) (lf 14295834821) (lf 14295834821)) (node (lf 123709622509769) (lf 17047617648) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 117658348617879) (lf 139104127393965) (lf 117658348617879) (lf 117658348617879)) (node (lf 132504104607917) (lf 3522881) (lf 132504104607917) (lf 132504104607917)) (node (lf 12175328519692063703106) (lf 17047175226) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 139103053717709)) (node (node (lf 6510092321) (lf 9445818464107210014896) (lf 6510092321) (lf 6510092321)) (node (lf 1360022) (lf 3408241) (lf 1360022) (lf 1360022)) (node (lf 62128917192777) (lf 17047289928) (lf 62128917192777) (lf 62128917192777)) (lf 123710025212065)) (node (node (lf 15503532199) (lf 25502392412) (lf 15503532199) (lf 15503532199)) (node (lf 140200686117023) (lf 92369177608216) (lf 140200686117023) (lf 140200686117023)) (node (lf 990910679573217476) (lf 15436775508) (lf 990910679573217476) (lf 990910679573217476)) (lf 128108608643239)))))
set_option maxRecDepth 524288 in
private def p2366288 : Prog := (q (q (ReplayFast.packedGroup 6 0x102a069c06b0289031e03583fe818301ac06040c580d60b12058c06b016101460358050816f01ac05b401f80d6007a03bc21900ed02fe115840480ef07a403b408b804e00b4045406b80d60dd40a080c706f20c2415180e5068901ae1bc80bf068a01ac0ac815b07ba0db410180c4818f01ac1ee836d06ce00ec0a1406b80d60c8a05fc0bf06d601ac191807501aa00bc01b80c706c502fe05f822b04fa0bbc09f80e5061200cc1eb81ee818b03ec14e406b81ce0c2401980d5041a031405f80d301c60d140778337045e09f417780d500d604fc0f74155845e09f20a1c15702b2056c1f840c581c6064c1a240bf817e0dc40aa815b028609840cb830901ce039419180c50689083603d836a832f050c0ab815902b60db41b3820d0076065a0a1c1430486038c191424386e208741b6420382ae056c13382128287050c1a2419387aa0dd20a1c43906e102fe1e980bf087505060ab815902b60de41b683670536080c0c9826701ae084a05fc371017e096c1bc815902b6105a05fc371085210f4200814302aa05040ad8265017e0f54121443d87a610ee071834488530dc41bc8157085110e60ac815b06f210de153841687a70dc4191843707a60db221bc3dd064510a61fd836c88030a9c1bc43dd80fe0db21e9c21d0801065e1358196822b046c08a43c384ca052412f41f38462046c214411580de07ca000c11500010ae60f483dc848f086c123409984720262113c275044d030e08d817a81670ae406180b304f10ae603f821f078509e61ff8403003d046602e81b1057200c41e940018232000202ac0df00aa036a080c279020110d614e80d7032d10ce0c18181022e06b4214c2e103d90ff60af805d036610a40ec40cb810e022406543c381b6022c00a83fe8407056c0ac8294811b0054046412d840604b2044c087004a022211ac1b303ad064e0ab815902b60ff40cb40e1818602cc1ff801f0072038204dc03b033a064a04cc2150785024e04d8099046a024a123c24703d60b9a218c0c5010d028e07d810f021a028c05043fb842a0fea16ac22b05a90b0e0f682c3025d10be01783d683af075c13f442d85d609fa166c05d059910ae01b83e488530bac141442784f60bac0ea442580fe037a211c1eb04d90bb60f682ed02ed108607883de883f05bc136441d84de09b220dc031018f06d417240b5818e02d216ac2d503d905fe0bf800903010f2e1ff80db01ba02041e5424f849e0a5a1dcc3b904ad0bc60be8231057e0bc413e440584fa0ee412a43eb835e09fc17782c90749044e01881b502260eaa0bec231080902ae11780ab07d502f607780bc82270bbc164817c81fb0bbc1648176817b043c08980bd01f91066124827505290ece188830101de0eca1acc14d02a2075217dc36906b20bec00e441781f60a6a205c1130816043a20ac0e7062d104e07d80da84e703ec06e427184e209cc2034411880e08f41a8428b85160cd2207c0e306050ab61568355053e0d42156c2a3055a0e7a206c3230289033e03c80ce881703e405b440981de01e40684407868a0512161c2c30581101603781ee85ab0b5412b4179806206c40bc41f3815608b40af81f2857b057c0d8805f057a04221fcc07907810fc61f8819685170d14144828b04e209cc11f814484b302ac12c4227849a07ac113412b82ae04aa096c15702590bde11083f88143056c050405382b2014a0b6c15502d905ae0aa816a83a305640e842e78252083215dc2f70575030601482e681630304058801e880700f406e42e585ca09fa0cac03b03290fd60948194878f092c1e383f48803056c0ab821087ff03e407b801e87fb09a414a42d781860b5a162c10305890fee0f483f487f3031c1fbc01501150406080829687eb092c10643f3836609fa051c04f01b9014606f80dd014601421f8c26b04250b6e16d81ee87df06bc0bc43ed85020b96172817887d709f41dc825885c309ec16dc2e105b50fa6115827c87cf00d41f2c07301a90f8e03f80da875303cc1d443e1805e05e21efc07501a10f7610a81f6857b0af40ec43db82be076216cc26f05b20ccc07183d987aa0d5216cc26f07b20b641aa43d984de039418c83ad80e60eb21ebc06b01a90f5607883b087a706c408d817c87a300ec06e4121824207e203bc077011200140fc43cf8076037a076c0ed01a1014e0298029003d0f3609281f8879700e400f40b5816a007a107c24b00fe083a1e4c0fb041a0f1e1338296816f032405b801e814300a4050801e85cb0bbc164c2e505910f16094819681ff01d406a40fd81fa03fc00f43c383d207d21e0c0f301a10efe137828485c30b8417843bd81f60a5a176c2db05c20b2a173c09f00a3014400f40d981ee0362163c2c705da0b7a16cc0f107450b5e059801e83e709640f982d585be0b0e17682d6857307641de82c6827f0b9416c401d803a04fc15c82e7058500fe06d80df00aa00fa15ec2bd05a70b5416941d783ae0bae17583bd85da0b420c9c16f03250eee01b80d487730b8c16f43b781e2034a1dac07b01a90ece03d80d08763034400380d2875f05bc0c843ad806603521d5c1b504fd0b360d981d6856b0ad416642e385da0baa15fc2e105b50ade15b82be858b041400f42b385da0b1a000c001027e0acc17182c4875301c406843a7843a01fc04543a5823605da1d1c07301a1) (q (ReplayFast.packedGroup 6 0xb0a00cc12506d2024c0248361029e053410d835b023604bc05f82c1056605c4161817706ee08a40d6824b03ca056c131400585020dcc0248361029e053408b80bf000a086c1ad812f05820acc0da8176800b04940248019024e001400d819f06c9006e09b812906c90066049814b04ba092c1bb40178436024c09e813b0272006c00c801706ee00741258129048e096c1b380d3018a05841b183c280eb07a410c807503f2002407f4125824a0d0c07280e3070e0c1a092c10b024a0c82085c21900ea0f7c1b8807f0216021a092c23501ce0c1a049c09306b60a041b9804906c2049409e80170036006409c813b003a04a41bb819f02e20aa40ca837e812704f409d81390036006400b809306ee0074154834301ca0c1c028c1a100a1024e0a9832100920d84140837301260b4415981af027a04ec09c801b0032005c0a8814d074a109c17d822903d201d410c81f682a704f409d81390036006400b80e701c60c1c1a1801d05060dda092c1af085a0d62024c049017f04f409d81390036006400b8377003a0a041b9815101320d0c141816c80930a041b98049027a04ec09c801b0032005c0a9814d06ee0a941b781e3003a05bc0c18125017e0da20d4c28106e6054c0a6832c82ff06ac0d44049809205c609e813b0272006c00c801707160dda024c04903c606ec0bf817101a505fe024841906ed05c60b881b702fd06ee0b281bb03c1078e0cc836480930d940cc83af02520ddc1878343033201240b6c30701ce080c190404980ce00d40f181e7009206ec0b6420f8252083a015c1e3005607821c9c1c908310e2e0e4801c870f0e1c190428185020c1c1d880f106860e1c0718320870f01fc1e7836485030ec4078828086ff0dfc1a1430f81c6039419083e7060d0a06072834283a708ac1404079812a01e20d2c1d30349070e0e981c28383074c0e042b183a60ac20b5c1d302d507460e981d083cf079c18741e583ca0c3a0f1c1e3061d07860f0830e80d301a4187406380c60c3a0dcc1b9061d06de0db830e80cf019c187419983320c3a0d0c1a1061d067e0cf830e82d305a418741df83be0c3a0eec1dd061d072e0e5830e838f071c18741c983920c3a0b2c165061d06ee0dd830e837b06f418742a5854a0c3a0edc1db061d0abe157830e85570aac18742a185420c3a154c2a9061d0dfe0728306812706bc1ac40218042024a05cc0b901de0432110c09501de08821bcc0ef07450d2e01d83748653087403f807308610c3e1bf830f01ce0394194834b06f20dc21bfc37f070e037a1bfc07f06520dfc071834a86ff0dfc1c3c03b070d0dfe06e837981f60e4a17bc07f05ee031c1b841f3836a07ca04ec24b0529013e125821d005b0a5c01680c48053043c04e804f0052007a107c19b0321001e107800685af0b5c0034227844e001a1bac425000d002e005800680cb0194003437187c6001a121c243000d0186030800681b3036400342038406001a0c9c193000d065e0cb800686db0fd4003407780ee001a035c06b000d0dae1e2800685cf0b9c0034367878e001a123c247000d0d3e1fd80068287050c00340818102001a105c20b000d04a6094800684030804003425184a2001a126c24d000d0816102800680ff01fc003421d843a001a10cc219000d087e10f8006842f085c003421b8436001a109c213000d084610880068497092c00341fd83fa001a104c209000d07ee0fd8006840f081c00341ff83fe001a0f5c1eb000d07a60f48006842b0854003432d84560952151c26f01f60a8c14c4025804a010a140c2f305010c4e0d7827e84f30a8c1de4259853e0efa076c22f04b1034603980ec800f0e2c00380d506ce0c4c03980e70659001e1a7800701a203c41cc827906fe0d9c20d831284f30d9c18980e704f10d9e1a7828307350d3e1b3834f01ca0eb418942c5827e0b121b3c32d01c60d3a170c19d008d0a0e07d83d0849f06cc141417d82fa08c4170423984ea093a11bc335046e08e21b1c02502650d5e0b78432841b08bc1064283845e0a0a0bcc1b502f20b24177827e868b036c17b80c4841f08741074337869a0cd4037831c86470c2418e80e706050c2607282f981c60bfa16bc2750845089e1198226858f106406941a9835209b212bc2c704ad00761b2801c816302c4131401d86ae0be400e42c5845607b208fc037023d060e01b818282db009c0b642b9835e075a13cc42b065907c60ce8050811b01cc0464097812e07c203cc0790781038615380e0807b00f400f42618452097212fc3ad062908fe11e80d2844301e4068408d844202d4046807d010d023611080b5011a007a0bdc02f0456046c13e82ef059205ea03cc07300f20c6a08cc15f023108e611f8406819f00cc06740518066011e01d8045808e01140118050846b00cc1da409980be08d2005c0990472002c15c40038006002c09940d984a2040c14e406180c2020406c40e1822202dc0e7829a80cb01fc070406180ca018400f425b84ee073414a4243816a0e9a08fc11f030500b612e802d04bd08361dc827c840701fc20940a3854609bc0514197854e092c1de4193854e04a4125821b0791056e060829a82b30d4411984108147028c1de40b384ee1032035c06b0165055e03582d681c301ac070414580d609e205ec06b0179050e03583ca816b01ac05a414180d6) (ReplayFast.packedGroup 6 0xd4418a838d05060e7a00dc01301c60cba00cc01301ce0cba009c3e5006e0e0400c8013062a006c1ca837100da0d7408d83d502260e7200dc3810032004c18a801b08360e7200dc42100330d44072825e801f0eb418e400b8752005a004c23d0466034c0e38007855609bc04e4005842a08ec030400386320c3400183150496001418b826f053e09e412d830300120c14003830b02de0b5c069823d01a10026125829f04b609bc10d8247047e00b2003c31904de0a7c18680090362002c188811b074a0b2c15f81ed01c608a402782fe800b0c64001831504960c34002830b000e0c0c07d843701c200640e2805b0571001e00183150632003c003830880330a940e4829a801f000c18a830d0632099c0cb83030012003c0e28098801f00141858319061a000c18a8267001206bc0cb81e90622003c035811b06460d141824009854a072404e400580060c5418c8005006e099c0cb830301c60f9417f400586320c3420f8003062a001c1258005086e0c8a002c31900060c54125830d038a0724148809903660c0c0eb805b01c1000e186831900060c1400481c50392057c00283170366075417583f2800b0c641868009000a09bc136818b06ea0be4047830280130014001830d0632002407d830300320c5c137841f04da0c2c17c830500fe0dd41d4807300ee063400b80d50622084c056802f045a030c122825680330c6400480fb06060be4051831901f60c0c0628003060a038c17f807f0042086418883e9023602fa004c31906e2002414e829b04de0064154832280330c5c1b882ff00060c14129815f056202ac008c409002d00261b882ff00060c1418c82450012057c071830305460c5c00882df05c61024127801680230954076822b0765002618c8251048a0dc417f8009053209bc18b83090606006c05e8071002e02a410640098552103a002c003060a0c3418c826704d607a41888005001e104c004830300220dc414e801905fe091410282a1015e064418b80b902360b52008c319018a0c34002800f082600440fe8021064500461868319018a00140078413060600240f4826b04ce000c0c880b9002207ec17c802180e60222008c311060a094c108829504460a841f2817b062d003e13582670412081c21a4009861a0c64133800501b2037c01e84130606000c17c826b00e60f94044803703fa06940c8400583d2000c1828253061a0c640e4800508260c0c06f818f01b602ec07a82930422088c039800f07ca021401b80a9057a0c2a002c30d063207ac0e680d300060c140e4815f038a07a4188826b0012048c002400980fe0bfc001830503d20c4418580eb022a0c5c1fc8016800b00dc0c281ad037e075418b82d303a5000e18683190252022c040800304ce09ac0f5820703fe00140e781cd003e034c008811d01e500161b580d70539000e1868009000a0c6404580f700420c2c001807b062203ac18b82a3064500860408129033e0db406b803d053a00440b48201026d002607b808b01020c6418681c9039e007c20f830b0042002418b80eb062201ee03d82170241002618c830d000603e400483b7064503e6008808b06320c340018129026a080413c832281ef022c0408319061a04a4134826f04ea09dc18b80d3023a03dc1738217062203e40e481cf003e00440b18131033603ac02140f9861a04a40028191061603ac0cf40f784ea09dc069811d04d202040948201051e0dac01e801101e7058c09940eb835e08ac13d82ef059204fc1f7842f03dd022e18c8413061a0c8c001c12900fe087c05d808b00060222074c0f3002d03460df8258818f039418840bf858a0bba05dc0c501b5026e19382ff01360c9205cc30b03320c32051c07307760c2a016c24b0059027e215831c810f0a941c940298052043202bc24b016e015c14d4017802e027c0438300813f027c1b88017802e03ec19e409f81ce0c6a036c07f043e01b200bc0170636038c19a4017875a005a049c05f07b5023e07880a2810f0f4419d40718552006c088403f80fe00fa036c0f9018e055c1fb402184da05fc010406b81fa0c4a032c1a703a1004e03f806500e6004c042404d818a0a62025c219042a0cba00ec2af00ce0442000c3ad063203941aa83d9074203441aa833f00e200041cf82af003a0bdc085835f067a0e5c0f9842b070900061bc833d02aa0bbc09f82e9057608bc17e810b06e20e5c07a81ef00da0e4407580e903da01ac026804b011e00041af40718106021c03882210679021e194839e80e30eb418c822f07fa0d7c035839080ab01fc02a824280c307d40a3825c80870184185823500850186021806101ca042c1a3406181ce0c92024c09f0471010e1be804906720ec4021806101e20bc41c1404380860dc41924043864a01c41a380e5008501c607d838480d301c403f821d0176021a030c0e3068d01260248409068d012607180e5064a010e1bd834b061500860c38172803b02ec03880ef028202e406380f70041006e0318069003d00660e48298801b039c18c83910076038c1aa814300c200cc0068042800b05bc1074001800a000200bc30101ca0cd2002c28106e604941b4800506de06a411582df05c609f2002c37706ca001405f81650496024c0e4825b058d001600c8005024a0da4049804906c2053c0a6801706ee0d6c125811b04c2))) (q (q (ReplayFast.packedGroup 5 0xd0204dc42b00a101f6035840280c30eb4028400d80c20d4c015800c80c30144215806080db01f4036406180a2026c0308350813700240288043010602661d68302810708ac018c1b500620fb2007c083001d014601e805080d301ac00f4051864601441a4400d81d20032004c099062201a4004834c813301a41a6805d06e2039c195402980ba00a2036c06d01b501a60838069075a00f204bc0570101025602e83d1071d024e03680808123005c000408f847a059c131408b8692012404f40898856010a000c2950001021e14c800081030a5c000407b8536000203cc2a9000101c6126800080db040c000406b820a000202fc1cd0001017607d800080af092c000404d853e000201ec0e30079012604181f1064500ae15080008053036c01480dc802f0724000400980020a0c1c440078002002400381bd04b1001e003801704de0aac06981c7037200ac0264007802e001c0e3823f000e076c12c4021837206f4203401784de0aac1248295044e072c15582490466015c1318049002e040401040578466077412c404b8762001601e831d01e2006c198800500da012c18f8001064e08bc035828307fa0bfa025c05d00be0c9408f816f064d0016000805f064a012c17f8035007a0c7402e80f10662006c002832b04620d5c193404b807a0c7415380f10662006c1258005065608c413e82f305a603ec2098273010210dc02b81c5059a01c2002c24b00f600f418e82a704a60174078805f064a0d3c0f4804b0256096c002816f00f20f340e180cd030101ee01e831d03260c9a03cc1c9010e02740dd80b280bb017c192805d03320c9a02ec05f064a00f418e80f1066201e417f81b300ba09fc0eb82f3038a0b4c193819b063e0f6c0368001049610da03cc19d064d017e01e831d01e2006c198805f006201ec000832700d7072415480fb08260a6c0528245028a01c405480c9041a01b202fc2ff063a017c000401d816e007202fc283064d00f603c81070646039404483270342068c1e8809b00be06c418f80f501160cac08d83a500d60bb416782cb06620adc15f803d012e0422045c107046a0c8a044c32700f2041c191819d03420f3c0d183d103120c9402f81b1063e04b407a820b0412000420e833107560bd417982b705a6042404981d9015201b40ae8265051a09b203dc1b105c901e608383230066011c193400d851606f40dc8271046e0a1a000c001001a0cca03bc22b05b60fa2036c013065d01a6063834c80b703a402d40178162005a030c069002d016e0678016809f025419b403d80f2005a01bc095019500b604a824080430254048401b81de005a00cc0190036) (ReplayFast.packedGroup 4 0x1b400a8068801700640058006803300340728018801b0034003401986a6001c04c808b000a05e402140078096006401e8007008601241a4400780120014181801d009e00840038005055a0d440ba82d900ae007c000828502b2017c1a4402183620c0c1168115068207bc16e82b50692068c1f08046803f0b6402b8093010200040358065034e007c01d81c1011e00cc0298024803b0c0c02d8007800e00660208322800f00f40038303006a0b841a44007807a010c002800906a60c0c1d582ef07d60b241a083ef069200bc01d81a300890016002800701e20014003805d05b201e4087801900f6077c1444005800e001400dc05d06e10066087810d00c60282002c00700f2006400280288033039c0038019012a000a00cc003000e01e4033801900ba00140874019800e006c00480210046037401c801d0031008e037807680430174003401b800e01e400d8028802f015c10e8264800f001c02880e5001b0eb4001400780a2002400680610606001c0158353046200c404440078136018400680510012010c03e835305b2001c01f80170122021c053806b003e00841428225005a01fc0a481e500e6008c060808480430144004800d00c2010c03e835305b200fc0488071004100fe0288061007d01f6181808306a20d2403e81f3011a)) (q (ReplayFast.packedGroup 2 0xf5404a40078096006c000c0050012001c006801506820004007830302320222000c005001a00541a080090016001c000835303e60222000c01300ae087416c804d012e000402c80b5002e0f0c0b5802700a900560058007002a087c129807f00da01cc01b4015800e0054009400d81ca003200ac05506e2) (ReplayFast.packedGroup 1 0xa000402580e70005000603a8000800b08d4000c001002200240038005001606cc0be400b800e00041ea84150002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366288 : (runProg 5 (evenMask 217) (s2366288,get4 s2366288 0) p2366288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h30 h44 h52 h58 h60 h64 h66 h90 h91 h92 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3073 u44 44) u52 52) u58 58) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3078 u44 44) u52 52) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have good : Claims4 f s2366288 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2627,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z961 91),(R (R (R Z3183 u30 30) u58 58) u61 61),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u91 Z1592 91),Z3941,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2166 u122 122),Z4136,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z2692,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z3293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u66 Z1754 66),Z3988,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2256,(R Z4167 u63 63),Z2256,Z2256⟩⟩,⟨⟨Z546,Z2802,Z546,Z546⟩,⟨Z1224,Z3653,Z1224,Z1224⟩,⟨(R u101 Z1889 101),Z4067,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2377 u78 78)⟩,⟨⟨Z790,Z2908,Z790,Z790⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z3830,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2049,Z4114,Z2049,Z2049⟩,Z2482⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z2636,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1020 u92 92),(R Z3207 u122 122),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3950,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2198,(R Z4141 u43 43),Z2198,Z2198⟩⟩,⟨⟨(R u71 Z368 71),Z2753,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z3300,Z1182,Z1182⟩,⟨Z1799,Z3992,Z1799,Z1799⟩,(R u101 Z2313 101)⟩,⟨⟨(R Z598 u92 92),Z2834,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1228,Z3710,Z1228,Z1228⟩,⟨(R u101 Z1934 101),(R Z4071 u43 43),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2414⟩,⟨⟨Z804,(R u121 Z2940 121),Z804,Z804⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3873,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2055,Z4120,Z2055,Z2055⟩,(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R Z2645 u123 123),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R (R Z1070 u69 69) u81 81),Z3253,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1657 u92 92),Z3954,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2217 u123 123),(R (R Z4146 u43 43) u63 63),(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨(R u14 Z453 14),Z2771,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1212,(R Z3316 u124 124),Z1212,Z1212⟩,⟨Z1866,Z3997,Z1866,Z1866⟩,(R u14 Z2342 14)⟩,⟨⟨(R u71 Z739 71),Z2850,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z3759,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z4075,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,Z2430⟩,⟨⟨(R u90 Z901 90),(R u121 Z3136 121),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u90 Z1539 90),Z3877,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u121 Z2096 121),Z4125,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z2677,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z3260 u123 123),Z1123,Z1123⟩,⟨Z1724,(R Z3959 u63 63),Z1724,Z1724⟩,⟨Z2250,(R Z4160 u51 51),Z2250,Z2250⟩⟩,⟨⟨(R u91 Z525 91),Z2790,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1219,Z3384,Z1219,Z1219⟩,⟨(R u37 Z1873 37),Z4008,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2358⟩,⟨⟨(R u71 Z751 71),(R (R Z2885 u52 52) u64 64),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z3778,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4091,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u90 (R u66 Z907 66) 90),(R u121 Z3144 121),(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,⟨(R u91 Z1585 91),(R Z3923 u43 43),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z4131 u63 63),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,(R Z2591 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z2630,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z970,(R (R (R Z3184 u30 30) u58 58) u64 64),Z970,Z970⟩,⟨(R u91 Z1597 91),Z3945,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2167 u122 122),Z4138,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z2699 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z3294,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u66 Z1756 66),Z3989,(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2258⟩,⟨⟨(R Z593 u92 92),Z2804,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1225,Z3663,Z1225,Z1225⟩,⟨(R u101 Z1896 101),Z4068,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2379 u78 78)⟩,⟨⟨Z794,Z2909,Z794,Z794⟩,⟨(R u60 (R u28 Z1412 28) 60),Z3854,(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,⟨Z2050,Z4115,Z2050,Z2050⟩,Z2484⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z2639,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1021 u92 92),(R Z3210 u122 122),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1634,Z3951,Z1634,Z1634⟩,⟨Z2209,(R (R Z4142 u43 43) u51 51),Z2209,Z2209⟩⟩,⟨⟨(R u71 Z369 71),Z2764,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1195,Z3304,Z1195,Z1195⟩,⟨(R (R Z1813 u67 67) u97 97),Z3993,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u101 Z2316 101)⟩,⟨⟨(R u14 Z605 14),Z2837,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1232,Z3712,Z1232,Z1232⟩,⟨(R u101 Z1937 101),Z4072,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2418⟩,⟨⟨Z864,(R u121 Z2942 121),Z864,Z864⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3874,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2059,Z4121,Z2059,Z2059⟩,(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z2646 u123 123),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R (R Z1075 u69 69) u81 81),Z3257,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1658 u92 92),(R Z3955 u51 51),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2220 u123 123),(R Z4152 u63 63),(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z2781,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,⟨Z1213,Z3321,Z1213,Z1213⟩,⟨Z1867,(R Z3998 u63 63),Z1867,Z1867⟩,(R u14 Z2345 14)⟩,⟨⟨(R u71 Z740 71),Z2859,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z3762,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4077,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,Z2435⟩,⟨⟨(R u90 (R u66 Z904 66) 90),(R u121 Z3137 121),(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,⟨(R u90 Z1544 90),Z3878,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2112 u73 73) u97 97),Z4128,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z2679,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R Z3262 u123 123),Z1128,Z1128⟩,⟨Z1726,Z3980,Z1726,Z1726⟩,⟨Z2251,(R (R Z4161 u51 51) u63 63),Z2251,Z2251⟩⟩,⟨⟨(R u91 Z529 91),Z2791,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1221,Z3589,Z1221,Z1221⟩,⟨(R u37 Z1879 37),(R Z4009 u43 43),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2366⟩,⟨⟨Z758,Z2896,Z758,Z758⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z3780,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z4103,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2462⟩,⟨⟨(R u90 (R u66 Z910 66) 90),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,⟨(R u91 Z1586 91),Z3927,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z4132 u43 43),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,Z2621⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z2632,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z1017 u92 92),(R Z3205 u122 122),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u91 Z1598 91),Z3948,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2168 u122 122),(R Z4139 u63 63),(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z2729 101),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z3298,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u66 Z1758 66),Z3990,(R u66 Z1758 66),(R u66 Z1758 66)⟩,(R Z2275 u124 124)⟩,⟨⟨(R Z595 u92 92),Z2806,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1226,Z3665,Z1226,Z1226⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z4069,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2382⟩,⟨⟨Z801,Z2910,Z801,Z801⟩,⟨(R u60 (R u28 Z1413 28) 60),Z3861,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨Z2051,(R Z4116 u43 43),Z2051,Z2051⟩,Z2485⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z2641 u123 123),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R Z1022 u92 92),Z3241,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1654 u92 92),(R Z3952 u43 43),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2211,(R Z4143 u43 43),Z2211,Z2211⟩⟩,⟨⟨(R u71 Z370 71),Z2766,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z3305,Z1197,Z1197⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z3994 u51 51),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2329⟩,⟨⟨(R u14 Z609 14),Z2843,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u90 Z1331 90),Z3713,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z4073,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2420⟩,⟨⟨Z871,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z871,Z871⟩,⟨(R u90 Z1527 90),Z3875,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2060,(R Z4123 u51 51),Z2060,Z2060⟩,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨Z186,Z2674,Z186,Z186⟩,⟨Z1076,(R Z3258 u123 123),Z1076,Z1076⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3956,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2221 u123 123),Z4154,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u90 Z482 90),Z2783,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1215,Z3337,Z1215,Z1215⟩,⟨Z1868,Z4002,Z1868,Z1868⟩,(R u14 Z2348 14)⟩,⟨⟨(R u71 Z748 71),(R (R Z2880 u52 52) u64 64),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z3763,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R u101 (R u71 Z1988 71) 101),(R Z4078 u63 63),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u90 Z905 90),(R u121 Z3142 121),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1553,Z3879,Z1553,Z1553⟩,⟨Z2117,Z4129,Z2117,Z2117⟩,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z2680,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1161 71),(R Z3263 u123 123),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u66 Z1751 66),Z3984,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2253,Z4163,Z2253,Z2253⟩⟩,⟨⟨(R u91 Z538 91),Z2793,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1222,Z3618,Z1222,Z1222⟩,⟨(R u37 Z1880 37),(R Z4016 u63 63),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2369⟩,⟨⟨(R u14 Z771 14),Z2906,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z3782,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,⟨Z2011,Z4110,Z2011,Z2011⟩,Z2463⟩,⟨⟨(R u91 Z948 91),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1588,(R Z3937 u63 63),Z1588,Z1588⟩,⟨(R (R Z2143 u44 44) u58 58),Z4134,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩,Z2623⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z2633,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R Z1018 u92 92),(R Z3206 u122 122),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1606,Z3949,Z1606,Z1606⟩,⟨Z2197,(R Z4140 u43 43),Z2197,Z2197⟩⟩,⟨⟨(R u71 Z367 71),Z2748,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z3299,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1759 u97 97),(R Z3991 u43 43),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u101 Z2304 101)⟩,⟨⟨(R Z596 u92 92),Z2833,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1227,Z3708,Z1227,Z1227⟩,⟨(R u101 Z1932 101),Z4070,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2411⟩,⟨⟨Z803,(R u121 Z2939 121),Z803,Z803⟩,⟨(R u60 (R u28 Z1414 28) 60),Z3868,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,⟨Z2053,(R Z4117 u43 43),Z2053,Z2053⟩,Z2486⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z2642 u123 123),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1032,Z3251,Z1032,Z1032⟩,⟨(R Z1655 u92 92),Z3953,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2214,(R Z4145 u43 43),Z2214,Z2214⟩⟩,⟨⟨Z440,Z2768,Z440,Z440⟩,⟨Z1200,Z3310,Z1200,Z1200⟩,⟨(R (R Z1839 u44 44) u52 52),Z3995,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2341⟩,⟨⟨(R u71 Z736 71),Z2847,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z3715,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z4074 u51 51),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,Z2427⟩,⟨⟨Z877,(R u121 Z3132 121),Z877,Z877⟩,⟨(R u90 Z1537 90),Z3876,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u121 Z2093 121),Z4124,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z2676,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1089,(R Z3259 u123 123),Z1089,Z1089⟩,⟨Z1712,Z3958,Z1712,Z1712⟩,⟨(R Z2222 u123 123),(R Z4157 u63 63),(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z2788,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,⟨Z1217,Z3339,Z1217,Z1217⟩,⟨Z1869,Z4007,Z1869,Z1869⟩,Z2356⟩,⟨⟨(R u71 Z749 71),(R (R Z2881 u52 52) u64 64),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1384 91),Z3776,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4087 u43 43),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u66 Z906 66),(R u121 Z3143 121),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨(R u91 Z1584 91),Z3881,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z4130 u63 63),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2683,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1163 71),Z3292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u66 Z1753 66),Z3987,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2254,(R Z4164 u63 63),Z2254,Z2254⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z2799,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1223,Z3619,Z1223,Z1223⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4064 u63 63),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2372⟩,⟨⟨(R u14 Z774 14),Z2907,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z3827,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨Z2028,(R Z4113 u63 63),Z2028,Z2028⟩,Z2465⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1589,Z3940,Z1589,Z1589⟩,⟨(R Z2164 u122 122),(R Z4135 u51 51),(R Z2164 u122 122),(R Z2164 u122 122)⟩,Z2624⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2366288 ok2366288)
