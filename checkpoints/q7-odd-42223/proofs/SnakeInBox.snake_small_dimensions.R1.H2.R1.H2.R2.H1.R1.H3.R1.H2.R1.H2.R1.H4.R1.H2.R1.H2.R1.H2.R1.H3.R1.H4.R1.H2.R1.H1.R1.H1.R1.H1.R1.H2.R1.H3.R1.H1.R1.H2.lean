import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2469152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543273516) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 141300197630113) (lf 130857723101360)) (node (node (lf 647185) (lf 15436636262) (lf 647185) (lf 647185)) (lf 103915460059301) (lf 1712335) (lf 9445881521099197104318)) (node (lf 12282224791) (lf 12148170915) (lf 12839366271999406604316) (lf 3506485)) (node (lf 12819112095) (lf 68723839311917) (lf 6913024039) (lf 3441023))) (node (node (node (lf 872488965) (lf 13893009460) (lf 872488965) (lf 872488965)) (lf 127004935774371) (lf 1679557) (lf 2023651)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 1761491) (lf 3293443)) (node (lf 32437539397651) (lf 1098981675319574676) (lf 140202833862875) (lf 3522881)) (node (lf 106113677910173) (lf 864795044787617948) (lf 7315742763) (lf 1105999))) (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 13289160840) (lf 16577781975)) (node (lf 10134659219) (lf 35737416622121) (lf 1761367) (lf 3178773)) (node (lf 1286173) (lf 1107986125593821334) (lf 123710025212113) (lf 3211615)) (node (lf 1335331) (lf 69823216672815) (lf 13429720636300764741676) (lf 98966515908636))) (node (node (node (lf 11342585993) (lf 12885549120) (lf 11342585993) (lf 11342585993)) (lf 102815948431523) (lf 1679437) (lf 1711436586065690716)) (node (lf 1286293) (lf 12953460909) (lf 6241869851) (lf 3260711)) (node (lf 8117288054694580748428) (lf 9224218816401005428890) (lf 15504007331) (lf 3482023)) (node (lf 55528894308389) (lf 140200551833759) (lf 16040911023) (lf 102265856147496)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659287601196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 1007715)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 103915728511117) (lf 1712209) (lf 17249067201)) (node (lf 118209782145171) (lf 12282388627) (lf 15101305037) (lf 3424567)) (node (lf 14966579355) (lf 68723570810909) (lf 1108016365720846534) (lf 11274616839))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 100617059360931) (lf 1613957) (lf 2056403)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 7449600047) (lf 14430134419) (lf 3449251)) (node (lf 10404369013426501148690) (lf 1499191) (lf 140202833862815) (lf 3195211)) (node (lf 123708011454623) (lf 35738356244535) (lf 15906726059) (lf 15033171975))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 96768366002340) (lf 745549) (lf 8523849851)) (node (lf 1220629) (lf 35737416572945) (lf 12617996332616565440534) (lf 3195163)) (node (lf 51129505521685) (lf 34638576050203) (lf 141302345474209) (lf 3408225)) (node (lf 11476967587) (lf 140200686117051) (lf 15906676941) (lf 13087506460))) (node (node (node (lf 24740957921293) (lf 125357211287616) (lf 24740957921293) (lf 24740957921293)) (lf 129205167022243) (lf 14832771277) (lf 1711436585126035516)) (node (lf 99516339626117) (lf 11879653521) (lf 16846135515) (lf 3260715)) (node (lf 8117414157133615890572) (lf 35738222026797) (lf 6778806309) (lf 3449251)) (node (lf 95119098552483) (lf 35738356260913) (lf 140203773452463) (lf 11274936360)))) (node (node (node (node (lf 1597573) (lf 11543740460) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 680003) (lf 679987)) (node (node (lf 1433759) (lf 15302516836) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 14027432081) (lf 3162371)) (node (lf 87970997764232) (lf 11363464594523139899412) (lf 1008927827197264028) (lf 3391803)) (node (lf 1318945) (lf 106115557187741) (lf 1108016365720617126) (lf 12080021511))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 15369543813) (lf 1728691)) (node (node (lf 14026940553) (lf 15301836900) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 14832672917) (lf 3383707)) (node (lf 120409073885339) (lf 1396149973036711958) (lf 8265145767599913156766) (lf 3211601)) (node (lf 106113677893777) (lf 35738356211759) (lf 9224444023324234498218) (lf 15435874311))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 96768365985928) (lf 876635) (lf 8523833451)) (node (lf 10537312403) (lf 11879702701) (lf 1108007568553951382) (lf 3440925)) (node (lf 85837127663781805736230924) (lf 105015911211163) (lf 1153045214564843680) (lf 3424613)) (node (lf 15235080355) (lf 140200686117039) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 1597519) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 13758931085) (lf 1720444884831944766)) (node (lf 1237015) (lf 3959857203) (lf 14967070875) (lf 3440941)) (node (lf 4228128799) (lf 68723570860085) (lf 130307497435301) (lf 3391869)) (node (lf 125905692565667) (lf 1441187619047702560) (lf 16040960177) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 105565196386356) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 1728707) (lf 2007267)) (node (node (lf 3288473613) (lf 17046683727) (lf 3288473613) (lf 3288473613)) (lf 1433647) (lf 15101206673) (lf 3227907)) (node (lf 10738647176) (lf 11363464594523139899412) (lf 69825364418591) (lf 3375425)) (node (lf 53330676293661) (lf 106115557138605) (lf 843817) (lf 12482723847))) (node (node (node (lf 13221601413) (lf 13893025846) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 14027382981) (lf 2007221)) (node (node (lf 1204243) (lf 17046683772) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 134155184259220) (lf 3244303)) (node (lf 120409073868947) (lf 105015642742935) (lf 6510338141) (lf 3227993)) (node (lf 15100813457) (lf 69823350956063) (lf 68726792429645) (lf 17046683655))) (node (node (node (lf 9731907717) (lf 12483264570) (lf 9731907717) (lf 9731907717)) (lf 58827831877675) (lf 1794243) (lf 17114816699)) (node (lf 10537312403) (lf 106114751766697) (lf 794711) (lf 3178785)) (node (lf 121508719730843) (lf 7010609527555859234970) (lf 15504023779) (lf 3260783)) (node (lf 29140078338083) (lf 140200551866551) (lf 16040943847) (lf 139648446742556))) (node (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 90671650296583557193433100) (lf 663631) (lf 140203773386943)) (node (lf 10256777031044682629126) (lf 3691405331) (lf 68725718605853) (lf 3375413)) (node (lf 4228112407) (lf 35738221977645) (lf 1099004218327990436) (lf 3539325)) (node (lf 125905692598437) (lf 106115691421857) (lf 17248919761) (lf 98967589650476))))) (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 869299194305052832) (lf 1153052362329948336)) (node (node (lf 647199) (lf 1015875) (lf 647199) (lf 647199)) (lf 95119232770189) (lf 1695943) (lf 9445881518900173848766)) (node (lf 14429708439) (lf 12148170899) (lf 15101305051) (lf 3522869)) (node (lf 14966595743) (lf 68723839311901) (lf 7449927719) (lf 3506559))) (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 100617059377319) (lf 15369609413) (lf 2023635)) (node (node (lf 82209907429036952849055752) (lf 14362312790) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154468903) (lf 1794259) (lf 3326211)) (node (lf 50031738724379) (lf 1098977826827436180) (lf 123710025195679) (lf 3547567)) (node (lf 123705863954589) (lf 851282596235411612) (lf 7449960491) (lf 1695879))) (node (node (node (lf 73735) (lf 12214829110) (lf 73735) (lf 73735)) (lf 92919941079177) (lf 13960265864) (lf 16577781943)) (node (lf 10403094675) (lf 35737416605737) (lf 6376054867) (lf 3211543)) (node (lf 51129505521691) (lf 1107989974220062870) (lf 141302345490653) (lf 3277151)) (node (lf 2617548835) (lf 106115691405495) (lf 15906726117) (lf 100066027552796))) (node (node (node (lf 1187977) (lf 13893107776) (lf 1187977) (lf 1187977)) (lf 129205167038635) (lf 6241755205) (lf 1711436586065690684)) (node (lf 12147925125) (lf 11879686289) (lf 104576584825608357357961242) (lf 3326247)) (node (lf 8117414157133615939732) (lf 9224227823600260169882) (lf 15772442787) (lf 3359091)) (node (lf 55528894341157) (lf 9371810785588751483038) (lf 17114718383) (lf 105564391079976)))) (node (node (node (node (lf 1106053) (lf 123156845821996) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 1153027620231053472) (lf 1007699)) (node (node (lf 1433745) (lf 14362001487) (lf 1433745) (lf 1433745)) (lf 103915460010125) (lf 1513262256791076940) (lf 141304358772929)) (node (lf 118209782210711) (lf 12550824099) (lf 15101304989) (lf 3506487)) (node (lf 12819095703) (lf 68723570745373) (lf 1108016365720846502) (lf 11275395112))) (node (node (node (lf 4630683653) (lf 12080611380) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 15369543813) (lf 2056371)) (node (node (lf 14026940557) (lf 15033401440) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 14698569875) (lf 3482023)) (node (lf 87421711769747) (lf 30239992635415) (lf 140202699612375) (lf 3244363)) (node (lf 10805813393) (lf 35738356244527) (lf 16040943843) (lf 15033491552))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 792726454291169416) (lf 876621) (lf 8389615723)) (node (lf 29139004465171) (lf 11215841098488869093392) (lf 122609976533143) (lf 3277083)) (node (lf 85835946946058649289785356) (lf 67623924883483) (lf 1153045214564942032) (lf 3490145)) (node (lf 12013838499) (lf 106115691372719) (lf 15906676909) (lf 10469629980))) (node (node (node (lf 24740957888517) (lf 126456722931776) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 15906513101) (lf 2089087)) (node (lf 10537312389) (lf 12953460881) (lf 14832853147) (lf 3309867)) (node (lf 1302559) (lf 68723839311931) (lf 7315693605) (lf 3187075)) (node (lf 99517145063587) (lf 35738356162593) (lf 9372022478413690945710) (lf 13892911144)))) (node (node (node (node (lf 1204359) (lf 139649520484396) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 811075) (lf 1666398938913718322)) (node (node (lf 1695903) (lf 15435874383) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 123709085556881) (lf 3187075)) (node (lf 87970997764232) (lf 1387141674136125476) (lf 1826911) (lf 3440955)) (node (lf 35736342749213) (lf 103916399665325) (lf 9076870067985174806694) (lf 12080701492))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 1630279) (lf 9224480056518695862450)) (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 16443285653) (lf 3227913)) (node (lf 102815008776339) (lf 1396146124410372118) (lf 9371954918371161129118) (lf 3195219)) (node (lf 123705863938193) (lf 35738356211743) (lf 1941613) (lf 15436144742))) (node (node (node (lf 22541129293829) (lf 123157785346106) (lf 22541129293829) (lf 22541129293829)) (lf 1400875) (lf 12175328519692063703106) (lf 8523833403)) (node (lf 12147925139) (lf 106114751783081) (lf 1108003719927611542) (lf 3473693)) (node (lf 88521223397525) (lf 138001528610971) (lf 1153045214430625952) (lf 3457381)) (node (lf 8338730055520019054755) (lf 140200686117023) (lf 69826438324327) (lf 125354795368476))) (node (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 26941055131685) (lf 15906611405) (lf 1720444884026638398)) (node (lf 47832446984211) (lf 3557187619) (lf 9224371956933029675162) (lf 3457325)) (node (lf 6375612447) (lf 33539064438813) (lf 1099008066820260036) (lf 3416479)) (node (lf 125906229436579) (lf 11806208975238779502624) (lf 17248936145) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 12080144436) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 1859779) (lf 2007251)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 1712273) (lf 3252619)) (node (lf 10738630792) (lf 1387141674136010772) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 53330676293649) (lf 106115557138589) (lf 827433) (lf 12483354682))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 2751782949) (lf 13356277897) (lf 17114783975)) (node (lf 1543675923) (lf 8781505959783715651750) (lf 134154513055892) (lf 3293455)) (node (lf 981871590655615122) (lf 855784546461073558) (lf 6510338081) (lf 3342681)) (node (lf 15101075617) (lf 69823216705591) (lf 68726792429613) (lf 17046757502))) (node (node (node (lf 11342520453) (lf 139650460008506) (lf 11342520453) (lf 11342520453)) (lf 10994736874783114616866) (lf 1925315) (lf 16846250171)) (node (lf 12147925139) (lf 97318390276241) (lf 23086235734) (lf 3178789)) (node (lf 121508719763613) (lf 9224227824150620029098) (lf 15772459235) (lf 3285391)) (node (lf 55528894275619) (lf 140200551866543) (lf 17114718443) (lf 94569274638376))) (node (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 647239) (lf 9445881521099734106334)) (node (lf 10671546515) (lf 3959840803) (lf 68725987057741) (lf 3391797)) (node (lf 6375596055) (lf 35738221977629) (lf 9003074083391570215076) (lf 3359103)) (node (lf 99517145063557) (lf 141300197744801) (lf 17248919729) (lf 100067101294636))))) (node (node (node (node (node (lf 286725) (lf 11543371820) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 1153027620231151792) (lf 140753461969072)) (node (node (lf 647215) (lf 1597564) (lf 647215) (lf 647215)) (lf 130303739125925) (lf 1827023) (lf 9408965512754617893054)) (node (lf 14429905047) (lf 12550856883) (lf 123709890977949) (lf 3359031)) (node (lf 10671579287) (lf 33538661785629) (lf 131407143297191) (lf 3539327))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 13758931077) (lf 2023603)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (lf 7449468971) (lf 1728659) (lf 3350935)) (node (lf 10404224882845128286226) (lf 9002857884217955877012) (lf 140202833862871) (lf 3178821)) (node (lf 12953329823) (lf 864795044384964764) (lf 16040960235) (lf 14362001415))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 13960249480) (lf 16577650871)) (node (lf 10403111059) (lf 26941055115281) (lf 5839151127) (lf 3227927)) (node (lf 15944730714125) (lf 9076653868811560468630) (lf 123710025212065) (lf 3318163)) (node (lf 2886000675) (lf 106115691405487) (lf 15906726061) (lf 102265050841116))) (node (node (node (lf 11342585993) (lf 117660629778496) (lf 11342585993) (lf 11342585993)) (lf 102816082649251) (lf 7315628109) (lf 1711436586065559612)) (node (lf 1220741) (lf 106114751733905) (lf 14967087323) (lf 3457321)) (node (lf 8117414157133615939724) (lf 1548349) (lf 1876069) (lf 3539315)) (node (lf 55528894275589) (lf 9371810785588483047582) (lf 140203773485287) (lf 11274838056)))) (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 1153027620096835744) (lf 1007667)) (node (node (lf 1302663) (lf 15033172047) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 15101206733) (lf 17248821441)) (node (lf 7896026205551422750854) (lf 12550824083) (lf 123709890863261) (lf 3522871)) (node (lf 14966579351) (lf 106115557187765) (lf 1071983720075411622) (lf 11543085063))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 15369609413) (lf 1859795)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 14832787653) (lf 3514795)) (node (lf 102815008792731) (lf 34638307581975) (lf 140202699612319) (lf 3260747)) (node (lf 12953329821) (lf 35738356244511) (lf 16040943787) (lf 15301640199))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 92919873962120) (lf 745551) (lf 8389615707)) (node (lf 29139004465157) (lf 97318524526761) (lf 1108007568553951430) (lf 3326235)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665770) (lf 1013431976714698912) (lf 3514795)) (node (lf 15235063971) (lf 106115691372703) (lf 15906480301) (lf 13892812828))) (node (node (node (lf 42334217805837) (lf 12885917760) (lf 42334217805837) (lf 42334217805837)) (lf 1053944578930204834) (lf 14832738501) (lf 1720444884832075870)) (node (lf 12147990677) (lf 1466419) (lf 14967070931) (lf 3375405)) (node (lf 2214846491) (lf 33539064504365) (lf 13134568224772871192612) (lf 3219847)) (node (lf 125905424130211) (lf 11806208975238779502624) (lf 17248936173) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 100067638165556) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 1614019) (lf 2023669)) (node (node (lf 927837191354318982) (lf 1015887) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486540) (lf 14027432081) (lf 3195139)) (node (lf 10738647188) (lf 1387141674136125460) (lf 69825498701911) (lf 3522875)) (node (lf 53330676293663) (lf 103916399665309) (lf 843877) (lf 12214255623))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 15503909063) (lf 2007269)) (node (node (lf 14027071633) (lf 15436054630) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 134155184259268) (lf 3162383)) (node (lf 120407194820755) (lf 1396149973036613654) (lf 9371950412022486253726) (lf 3490135)) (node (lf 123708011454621) (lf 69823350956087) (lf 68726792478821) (lf 1015815))) (node (node (node (lf 1188959098322862084) (lf 125356808634426) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 32438747504683) (lf 1794253) (lf 17114816747)) (node (lf 1220755) (lf 11879702697) (lf 1108007568553853078) (lf 3490077)) (node (lf 88521223397517) (lf 102816351084699) (lf 6913040483) (lf 3178861)) (node (lf 1351717) (lf 105015911309487) (lf 69826438291503) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416811) (lf 14832738445) (lf 141304358887615)) (node (lf 47832447049751) (lf 3557187603) (lf 1810525) (lf 3522861)) (node (lf 2080595991) (lf 68723570860077) (lf 1099008066820260004) (lf 3441021)) (node (lf 99517413531813) (lf 1441187618913386528) (lf 17248936113) (lf 11275305000)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 1613893) (lf 2007219)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 15101206673) (lf 3260675)) (node (lf 1269787) (lf 846776247694688404) (lf 105785658223678075989245982) (lf 3440961)) (node (lf 10625756950164884652048) (lf 106115557073053) (lf 1925227) (lf 12886007872))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 3288670247) (lf 13960265924) (lf 17114783959)) (node (lf 1812111379) (lf 1450033) (lf 1098999269451923604) (lf 3326223)) (node (lf 981886983952629915) (lf 1107989974220161190) (lf 6510321697) (lf 3359067)) (node (lf 123708011454609) (lf 69823216705583) (lf 68726792233005) (lf 92369446043676))) (node (node (node (lf 1122437) (lf 12885450816) (lf 1122437) (lf 1122437)) (lf 10994736881380318601250) (lf 1925339) (lf 16846119099)) (node (lf 10537312389) (lf 11879686313) (lf 1794139) (lf 3211559)) (node (lf 121506572181645) (lf 9224227824150620029082) (lf 15369789603) (lf 3309935)) (node (lf 29140078370853) (lf 140200551866527) (lf 16040943791) (lf 98967321215016))) (node (node (node (lf 253969) (lf 15302418532) (lf 253969) (lf 253969)) (lf 97318390292645) (lf 778319) (lf 9445881521099734106302)) (node (lf 12282159251) (lf 12282405043) (lf 68725987057693) (lf 3424565)) (node (lf 10805829787) (lf 68723839311925) (lf 1099008066820014244) (lf 3383707)) (node (lf 125906229469349) (lf 106115557105825) (lf 140753462198480) (lf 102266124582956))))) (node (node (node (node (node (lf 548869) (lf 13892943916) (lf 548869) (lf 548869)) (lf 125906229436549) (lf 1153027620231151776) (lf 140753327751344)) (node (node (lf 9961593105864873607174) (lf 17046683715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915460059277) (lf 1958095) (lf 17249067233)) (node (lf 100615985488019) (lf 12282388643) (lf 14832853149) (lf 3408183)) (node (lf 12819095707) (lf 68723570810925) (lf 135805189808295) (lf 10470088732))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 1876165) (lf 2056419)) (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 14698602707) (lf 3416479)) (node (lf 10404368998033204142098) (lf 1098981675319459988) (lf 123710025162911) (lf 3162443)) (node (lf 15100813471) (lf 1564735) (lf 16846266603) (lf 14362402902))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 792726454291169416) (lf 647245) (lf 2056315)) (node (lf 7748434236364146507923) (lf 35737416605713) (lf 6376054807) (lf 3277079)) (node (lf 51129237069837) (lf 1531963) (lf 141302345474257) (lf 3342687)) (node (lf 11208532131) (lf 106115691405471) (lf 130307900350637) (lf 105563585773596))) (node (node (node (lf 1384585) (lf 123158187999296) (lf 1384585) (lf 1384585)) (lf 129205167055019) (lf 14027432133) (lf 14020088513050138345532)) (node (lf 1482901) (lf 12953460905) (lf 14832853203) (lf 3195179)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 7315693667) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 1581121) (lf 131407411994799) (lf 13087604776)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 565315) (lf 811059)) (node (node (lf 1433735) (lf 15301640271) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 1712333) (lf 141304291655872)) (node (lf 10134659209) (lf 1482805) (lf 14832738461) (lf 3359035)) (node (lf 14966841503) (lf 106115557187757) (lf 1108012517094375590) (lf 11543830572))) (node (node (node (lf 10000343173) (lf 102266795671606) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 13758931077) (lf 1859763)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 16443482309) (lf 3547567)) (node (lf 102814874558611) (lf 1396149973036711974) (lf 140202699579551) (lf 3342667)) (node (lf 15100813469) (lf 69823350956091) (lf 15772442795) (lf 15301927012))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 96768366002312) (lf 876623) (lf 8389615675)) (node (lf 1243008891726479364) (lf 106114751783085) (lf 999917328870719638) (lf 3391773)) (node (lf 85837127663781805736280076) (lf 94905178124558541550665754) (lf 1153045214564941984) (lf 3539297)) (node (lf 11476983971) (lf 140200686117047) (lf 1067481769849749676) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 15906480325) (lf 1720444884832075838)) (node (lf 12147925125) (lf 3691421747) (lf 16846151899) (lf 3391789)) (node (lf 2214846487) (lf 33539064504349) (lf 125909316706469) (lf 3375485)) (node (lf 99517413499043) (lf 1441187619047702576) (lf 16040960209) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 102266661453876) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 1630403) (lf 2056437)) (node (node (lf 1187857) (lf 1695868) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 1843409) (lf 3219847)) (node (lf 10067542152) (lf 1387137825643986964) (lf 69825364451415) (lf 3350935)) (node (lf 35736342732817) (lf 103916399599773) (lf 6913040425) (lf 12214919222))) (node (node (node (lf 11074117765) (lf 12214460470) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 8486466157489704943750) (lf 16443547829)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 120960373522580) (lf 3211535)) (node (lf 120409073901723) (lf 105015642841255) (lf 1843297) (lf 3211609)) (node (lf 12953329809) (lf 69823350956079) (lf 68726792478765) (lf 1106044))) (node (node (node (lf 9731907717) (lf 126456320278586) (lf 9731907717) (lf 9731907717)) (lf 32438613270563) (lf 1925325) (lf 17114816731)) (node (lf 99516339626131) (lf 12953460911) (lf 9076798001593970114710) (lf 3522845)) (node (lf 121506840682651) (lf 138001260044443) (lf 7181475939) (lf 3211631)) (node (lf 29139809902627) (lf 105015911309471) (lf 13503516619794991923246) (lf 10469998620))) (node (node (node (lf 918820095555379332) (lf 15033172035) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926672416805) (lf 8707854109071898083468) (lf 141304358756543)) (node (lf 10256632915856606773254) (lf 3959873587) (lf 68725987057755) (lf 3178801)) (node (lf 6375596059) (lf 68723570860061) (lf 1062975421309026468) (lf 3506557)) (node (lf 95119098552453) (lf 106115691421873) (lf 16040730801) (lf 139649252048936)))) (node (node (node (node (lf 1089541) (lf 12080242740) (lf 1089541) (lf 1089541)) (lf 100616656707747) (lf 1459208065340948484) (lf 2056439)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 12470404365078690807826) (lf 3285391)) (node (lf 32437673631771) (lf 1098981675319574692) (lf 123710025195735) (lf 3506497)) (node (lf 10805829789) (lf 103915996946589) (lf 7449976939) (lf 1597575))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 3288670245) (lf 114362498449544) (lf 17114783927)) (node (lf 1812127763) (lf 35737416622125) (lf 134155184144532) (lf 3490065)) (node (lf 981886983952621714) (lf 1107989974220161174) (lf 12986944728738600452128) (lf 3277149)) (node (lf 8265006124671624773776) (lf 69823216705567) (lf 13429788191944845590604) (lf 94568469331996))) (node (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (lf 102816082665643) (lf 1053962173398220994) (lf 1144052309766652090)) (node (lf 12147990677) (lf 106114751766673) (lf 6376104027) (lf 3227943)) (node (lf 6936696433977169445004) (lf 9224227824150619963546) (lf 15772475619) (lf 3342703)) (node (lf 29139809902597) (lf 140200551833775) (lf 17114718439) (lf 100066832859176))) (node (node (node (lf 385041) (lf 15435874371) (lf 385041) (lf 385041)) (lf 97318390292621) (lf 909391) (lf 9445881521099733975230)) (node (lf 14429642899) (lf 12550840499) (lf 68725718491165) (lf 3473717)) (node (lf 10805829783) (lf 35738221912093) (lf 1892455) (lf 3408255)) (node (lf 125905424130181) (lf 141300197728433) (lf 140753462198448) (lf 105564659515436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ee41d84d91079 0x7245ec4270969 0x116c00e48bf81a6 0x2306113824e88b7) (w 0x230e0f581fb0039 0x231632a865708bd 0x231e1cb83510529 0xb2c35a876b0ded)) (q (w 0x1dcc37d48c9810e 0x2435286a29197 0x127417486048d47 0x233e3278662919b) (w 0x8d2468c6a90df9 0x234e1278251038e 0x114c34c87670e55 0x1abc39048d58012))) (q (q (w 0x235e17783148e43 0x1a623b0c7610ea5 0x1ada34cc0090d36 0x2404386950eda) (w 0x3400b820a8d37 0x236e3be870491b3 0x12ac31948dd8e32 0x23863b9877091bf)) (q (w 0x1dcc38d48e38e36 0x239e47183f091cb 0x23a6281850908bd 0x1dd2475c2f10629) (w 0x78418948ed91a2 0xba4030824e91df 0x23ce2e5857491e3 0x23d62e582030ae9)))) (q (q (q (w 0xb9c04a806111a5 0x9d41f748d387a6 0x92213ac34d0cc6 0x6f404a48f785ce) (w 0x73c11a48f98352 0x23f60f1831291f7 0x1c405b48ff870e 0x240e0ee83129203)) (q (w 0x1a9604386a50d79 0x19a235ec071052d 0x74c00e490589ea 0x24260768324920f) (w 0x242e17381a50815 0x234a486c7630c25 0x6e404a48d3879e 0x35425284b8921f))) (q (q (w 0x244e3be876e9223 0x1c0a48ac4a10999 0x1df438c47038d5e 0x1c263b48708922f) (w 0x128426849198f02 0x2476184801c9237 0x7248fc5130cd9 0x248e18189218602)) (q (w 0x1c32492c77d0ef5 0x245c3bd470d8d5e 0xc0c06d8320922f 0x24a625084d2924f) (w 0x24ae3b887730e91 0xfd23a5c74d0e95 0x15c425d492d91c6 0x24c628584b8925f))))) (q (q (q (q (w 0x1442499c8dd0661 0x1db4394493588ba 0x24de04384530d6e 0xc8249cc3bb0ce1) (w 0x4ea49dc0e70c4a 0x1d6c370493d8312 0x407b82190d8e 0x114a10cc0050006)) (q (w 0x9ec23284e10b42 0x1aa436886f102a2 0x24fe1c283110dfa 0xc094825908a5) (w 0x1b24040807d000e 0x48c12e49418e52 0x1604309494388a2 0x39c21388268b03))) (q (q (w 0x18124a2c4b9096a 0x7f4126494785ce 0x1604262849e9293 0x9ec37686b10ec6) (w 0x84003800308ca 0x864195809d004a 0x127e03e807f00a6 0x93a262c0e7022d)) (q (w 0x160640c87dd05ce 0x1bb63f181bb0fdd 0x1d8e12681fd1161 0x19ba2c0c4c50b01) (w 0x131c338494b8b06 0x253e17385fe929b 0x1a9c38d83ed0b01 0x14424f81510d9e)))) (q (q (q (w 0x27404d80230042 0x864196821101e2 0xdcc03e807f00a6 0x250c09489410696) (w 0x1ccc370821b127e 0x1a7c36486e70e52 0x436186c70d2e 0x8400380050006)) (q (w 0x26c04080250046 0x14c10c832b013a 0x9ea1a5c07d00fe 0x1bbc24fc15108ca) (w 0x1bc424f47338d9e 0xc4437e86a90da2 0x1a9c38d83ed0b02 0x1d6c374449f8e66))) (q (q (w 0xdcc094825d0d96 0xc224844b093e 0x8c0108051000a 0x14c03f807d004a) (w 0x229a224c09d0136 0x464225c8690376 0x1ba63768118893f 0x212e425879b0039)) (q (w 0x16023a8c7690ea1 0x3c4108895180a2 0x1294063495380a6 0x255e06a801c92ab) (w 0x45c173885f0f3a 0x127c127824d03da 0x125c21b8442893f 0x256e24b855292b3)))))) (q (q (q (q (q (w 0x1fbc376895d8d1a 0x16fc27e849f0fc6 0x18b425a449f89ea 0x844078849e92bf) (w 0x9ec10d85a10b2a 0x1bc43aa86dd02a2 0x1aa434986970da2 0x24fc37e87270e52)) (q (w 0x1c00289530622 0x8c0108051003e 0x27404d8081004a 0xcb419580010892) (w 0x1f403f80530432 0x110a24fc0f10422 0x2564412493f892e 0x131440e88210f26))) (q (q (w 0x15fc26085bf09fa 0x1a4c10d87550b2a 0x114c34b87270dba 0xc4427085a11282) (w 0x1bbc37d815104f6 0xfb438d86a70d9e 0x1440038005093e 0x20401280230042)) (q (w 0x3e4224809d0136 0xcac00080030696 0x1fc0298219065a 0xd2e078821100fa) (w 0x1437389431281 0x14c4a8444980fe 0xd2c1c2837f0422 0x34c490434b81e2)))) (q (q (q (w 0x7d4406449f863e 0x7e43fc45bf9292 0x1b3a2dfc5bf104e 0x5441f6869391ca) (w 0xe0c3b1882a91cb 0xe6424f83268ec7 0x127e3c587e70fc6 0x91a490c3830fe9)) (q (w 0x16fc40c87f905b2 0x18b42bc4941898a 0x209c31a8427128a 0x239427a85bf098a) (w 0x241a2dfc9410ec6 0x12ec3168631094a 0x18e421380e70406 0x1e2c3ed87f10fba))) (q (q (w 0x14400f85bf0fce 0x27404d80230042 0x864196821101e2 0x94c03e807f00a6) (w 0x148c27945bf8696 0x241e3b686e68ec7 0x250604a81a50231 0x45a4a1c37b07d9)) (q (w 0x252600e894581aa 0x1ebc43e895183d2 0x1e3c4a44953901a 0x254c0fc81ed1006) (w 0x1c6a4acc24d12a7 0x250c18889619196 0x7c4ac494386f6 0xd2c10880f100a2))))) (q (q (q (q (w 0x258e1c487f492b3 0x129400e81f103a5 0x13d425a862d0c62 0x1aa4368896302a2) (w 0x18d421383170dfa 0x1f9c3c587db0fe2 0x8400f85bf12b2 0x84404d80250046)) (q (w 0x1fc02982190656 0x16fe1a5825300fa 0x256646180d3022d 0x86c12d89070db9) (w 0x1400085550aae 0x1a5c36180f88aab 0x1b742ca821a8aaf 0x168412d86e70d2e))) (q (q (w 0x13143fc49078ada 0x2596262881892c7 0x7a440e87931291 0xb64123896783ea) (w 0x1ffa4b2c96312ca 0x241a4b4c2dd05ce 0xc5c37f86ab0ea6 0x1400089650ea7)) (q (w 0x8c0138051003e 0x14c2aa8211004a 0x259c126490780fe 0x7c483894312c6) (w 0x26c012802300a2 0xcb410880f1013a 0x16fc03e82190656 0x241e03f80530696)))) (q (q (q (w 0x18740e988bf0639 0x1e2c3f3849f0c32 0x31a24fc7e30732 0xc0c06983210c36) (w 0xe6424f81ef003a 0x127e3f1878b0fce 0x424f87530fb9 0x8c013801f000a)) (q (w 0xcac10880f1004a 0x1554129807d0432 0x9e02987db00fe 0x129400e81ef03a5) (w 0x13d425c862d0c62 0x18e4073892111ca 0x1f6c01389430fba 0x16fc48387e70f16))) (q (q (w 0x8400f82530696 0x27404d80250046 0xcac1968211023a 0x1f403f80530432) (w 0x1bf43b486f0804f 0xd2e1c2831104f2 0x9e438d87730ddd 0x16041f6c37f07da)) (q (w 0x1db4364434b8696 0x201c4a0449f8d86 0x155616c82d30f1e 0x217c3ce89510ffd) (w 0x1556126824f0aaa 0x15522c0c59510d5 0xcb419580270696 0x1fc10c801f013a))))))) (q (q (q (q (q (q (w 0x26c078821100fa 0x8c012809700a6 0x3e22aac0510042 0x1b8434f86c709b2) (w 0xc00085950436 0x25643fc45bf800a 0x93416e88030f1e 0x10d422146e1849e)) (q (w 0x3c402886e08ea7 0xcb419589430422 0x1f403f80530432 0x8c012809b013a) (w 0x84028834b0aaa 0x27404d80250046 0xcac196821101e2 0x1f403f80530432))) (q (q (w 0x13143ee434b804e 0x125c34686068aab 0x15744ab84ba8dc3 0x54245fc6350c5a) (w 0x1fd4472c38909fa 0x11142588552920f 0x1bb408984970d1a 0x1f8c48389218fde)) (q (w 0x1bf435486d10fba 0x14426287dd062e 0x26c01280230042 0x1fc10c832b01e2) (w 0x31a483c05300fa 0x18bc2ae801d01a6 0x109c2bc49518c5a 0x18dc101895112af)))) (q (q (q (w 0x10da4a8c78b0fce 0x15242f084b90942 0x12e24acc6070c02 0x23a422f89658946) (w 0x108416889590b8a 0x69c2218445012a 0x44c2df87ef092e 0x25c028863901ce)) (q (w 0x1e2c3f587e701e2 0xcb419589430fba 0x27403e807f0432 0x1fc401180250136) (w 0xfb43ed895100a6 0xd2c48389430fba 0x864196832b004e 0x940118021003e))) (q (q (w 0x26c029807f00fa 0x9e08e80f1013a 0xcba10cc301063d 0x942195c2f70692) (w 0x7ac18f432d85ce 0x93c0e3820e8693 0xcac094434b84a2 0x1a7c36186cb01ee)) (q (w 0x114c224872d0d2e 0x9e427084650b42 0x1b44378815104f6 0x1bf435886a90e0a) (w 0x41c2831b0df2 0x8c01080070006 0x26c040807d004a 0x72003c027013a))))) (q (q (q (q (w 0x22fc2bc80d503da 0x2522013c427022e 0x20743c9832d03da 0xcac173834a8657) (w 0x7c26280071032 0x258a003c0f100a2 0xb4c04a432b861e 0xfb64b4834a865b)) (q (w 0x18d421388bf0af1 0xfb42b289530b7f 0x1c195878f1006 0x1e0788051003e) (w 0x1b5a195c2250129 0x120c22143ed8d5e 0x1aac37f46af8902 0x9e31a80268d97))) (q (q (w 0x1b5e1698223049d 0x252378c3cb0675 0x250e15689078302 0x252610f83070675) (w 0xf2c1a1c6250685 0x254611186f18de2 0xcba4a9c3c70129 0x105c220495985de)) (q (w 0x259e00e8963882a 0x7a4026896b928a 0x25b616c8251049e 0x25be1e7863f0cf9) (w 0x3c4028801f12d9 0xbbc18b4971800e 0x25d64b4825092e7 0x25d24bbc21d048d)))) (q (q (q (w 0x1e74138896b03d2 0x87c183834092f3 0x7a4166897692f7 0x25f631a895692ef) (w 0x7c003897112f1 0x15f2003c0f100a2 0x193c33249718b96 0x2074013882692ff)) (q (w 0x3c4028801f098a 0x8842ca88289303 0x13642ab498392d6 0x1bbc39982790892) (w 0x20941fa871b0d4e 0x8c01080030002 0x27404d807d004a 0xb5404a444986fe))) (q (q (w 0x208422481a70aaf 0x13143fc85650696 0x14404b80f11302 0x14408c8007003e) (w 0x129425d444981e2 0x74399c0d50ddf 0x109c31a85bf03da 0x26162dd86629303)) (q (w 0x1c6c1fa49878c92 0xb7412849898d4e 0x2074013498b83ea 0x7a44c1824c804f) (w 0x9e013882712d6 0x25ae21a864109a5 0xd8a4c1c3831055 0x262c013498d8cb2)))))) (q (q (q (q (q (w 0x3c4028801f0892 0x9c2628792804f 0xfd2013c0f100a2 0x127c07b44498d26) (w 0xc6c4c486fa893f 0x26c01180250d27 0x1c04e802706f6 0x9e1bd8692800f)) (q (w 0x18024c4c2270499 0x7bc192498f8b66 0x27401387dc9323 0x14c01180250136) (w 0x8ac2c54027800e 0x110c04a84370bba 0x128c24b81a708be 0x1084311862d0942))) (q (q (w 0x13f425f84b90fde 0x1a9c367815109ea 0x1fd41c183f50e36 0x18e40898955003a) (w 0x1f9c49187eb01ce 0x47400380270f16 0x14c04d809d01e2 0x1440108023012e)) (q (w 0x15642b94027803e 0x1b4447289208bbb 0xe2418d86fd0d52 0x9c3f187dd0fea) (w 0x14c04d80f1000e 0x1440108023004a 0x1e0788051098a 0x252013c1ed0499)))) (q (q (q (w 0xc2c00e46cf8566 0x7e412848e5861a 0xdf4408492185ba 0xb54127492386f2) (w 0x7404a821d1327 0x45c08c80d1033e 0x4924cac7930f82 0xc5c1b382ef093e)) (q (w 0x8c00180010636 0xc5e003807d004a 0x25224fc0e1022d 0x87c1a049978446) (w 0x266e1e1833e9333 0x267612781c704a1 0x267e1e883d30129 0x1ff24d0c9250edd))) (q (q (w 0xfd24d1c37906ce 0x267416e87bf06f2 0x3844a28787003a 0xc5c37d86a70e36) (w 0x1c04e809b003e 0x1444b180f1022e 0x7c4b186af132a 0x3c40288007012e)) (q (w 0x44c0d788aa862f 0x3e426c87d701c2 0x49436486970d86 0x4349837d06ce) (w 0x9401180510006 0x3c404e809b00fa 0xb4c4ce4125800e 0x46400e81a5012a))))) (q (q (q (q (w 0x1f343e386c9928a 0x1bee24f87c90f0e 0x1bea4cac4a112d5 0x3c404b8051003e) (w 0xc5e18b80070df7 0xc5a4d2c48d0aa5 0xc5e02880f1098a 0x9724d3c62d0971)) (q (w 0x97613c827b0b42 0x1444d4c0e10225 0x4943f181ad01e2 0x14c18b80070f7a) (w 0xe042dd8668800f 0xc5c0038554824b 0x1e028805301e2 0x1b4218bc4490295))) (q (q (w 0x52c188844991a2 0x88c1ea833a8623 0xcfa4d5c0950aab 0x112418d49ad87b2) (w 0x252224c37b0296 0x260c18b49af859a 0x60436743178892 0x72367c35d06c2)) (q (w 0x5f4061809512ee 0x46408b86cf0187 0xdf43eb497791ca 0xc5e18b87c10d26) (w 0x25024c1c17d0d9d 0x213c417884712a2 0x25dc1c789789283 0x9e4129836292ef)))) (q (q (q (w 0x20c43fd83f904f3 0xf5c13c87fe9363 0x26c42aa8095034a 0x5f44d542798d9e) (w 0x9e64bb82790ff6 0x1ffa4b6c96d12f1 0x19c24bbc7fb1336 0x25b44bb45158a2a)) (q (w 0x1abc4b182790c3e 0x1b9c4a0825d0232 0xbb417886c30d2e 0x1bcc4b9831901ee) (w 0x1b4c35486ab0dfa 0xc000814b0da2 0xc5c03f807d000a 0x26c04e80f1000e))) (q (q (w 0x840118025012e 0xd62000c01f00a2 0x69404a825f078a 0x45c47280c310da) (w 0x254a002c81112c6 0xb64201807d878a 0x225c002881112f2 0xdbc1c4838510b2)) (q (w 0x1c18b800106ca 0x25c04d809d01e2 0x1440108023004a 0xdbc1884001803e) (w 0xf0c19d400585e2 0x25cc18c879705da 0x52c36886a90dfa 0x16002879b009a)))))))) (q (q (q (q (q (q (q (w 0x1e7400283890f6d 0x3c400383170002 0x8c012809b013a 0x207436440018042) (w 0x3c440c87931042 0x400f8051012e 0x26c04e8007062e 0x1bec0108023004a)) (q (w 0x940118021062e 0x6003809d0136 0xd82002c4a10971 0x3c424f407f84c2) (w 0x2472000c00100a2 0x18f433f409d860e 0xe1c43640c38a4a 0xf7404a40f78ffe))) (q (q (w 0x221400e425d87b6 0x3c4262800084f3 0x18fc19f400180a2 0xc5e0fe83228623) (w 0xdbe45583811015 0xd6a34bc6ad0da9 0x1ca422946c987aa 0x1b9e2ae85748da7)) (q (w 0x25c2379c12f12a9 0x1bee31a842703f2 0x1b22442c4270ae5 0xf5c1ae46c984be) (w 0x24763648095025a 0xc644a0c60d0cc9 0x1aa435686fd0eee 0x52c27e86d10daa)))) (q (q (q (w 0x52e22483890dd2 0x1fd40a5849f0f79 0x8c01080510fba 0x1c078809b004a) (w 0x3c426280530002 0xeec198400180a2 0xadc157824e800f 0x6b40d788668043)) (q (w 0x178c16a86048047 0x185c038891c804b 0x183433840538c3a 0xabe329834c8297) (w 0x11260c484f10a65 0x10d44b5862d0b1d 0x1aa63b48774893f 0x198a356c8ed0cc5))) (q (q (w 0x19243ec46d18c92 0x1a5236ac6870fae 0xd9c18946e98eda 0x10d426a476985e2) (w 0x258e24d809492a7 0x25b617582d70129 0x231428484210969 0x162a462c6170c52)) (q (w 0x11024b8c5df044e 0x1f4a4bbc05d0852 0x71c3de85bf0b36 0x742b0858f0442) (w 0x19044b580ff12ee 0x12843e48787086a 0x25e607284ba8b7f 0x26044d5c635084e))))) (q (q (q (q (w 0x16642ca87bd0fa6 0x1f3c25085bf0faa 0x16fe3e4878709b2 0x170c4c0c55b0ae5) (w 0x109c25a88e91363 0x1f243e684a10c6a 0x236c3b749b38fa2 0x1dec3be86f8936b)) (q (w 0x26e60f68574936f 0x26ce2ca89b30fa5 0x10dc4ddc4270879 0x16543e984971366) (w 0x1f343e487870faa 0x128c25a49b38fa2 0x17242e188e908be 0x156431a84270ae6))) (q (q (w 0x8842ec858a937b 0x1294251801d08be 0x1b424dfc6230c5a 0xbbc1c388ff11da) (w 0x1f5c3df88c30f82 0x16cc2d485c503a6 0x1c3a461c7c90f0e 0xabc36889c19226)) (q (w 0x16ec1c083b505ee 0x1f5c3e387bf0f8a 0x1a3416e825304d2 0x230c2fe86010b62) (w 0x18ec32187d90f86 0x8842c5861f0c4a 0x17643e48787003a 0x44c07d80949187)))) (q (q (q (w 0x18042a482e905aa 0xed41f745498bfa 0xb9c3e383811387 0x1a9c38d824f057a) (w 0x171433087bf0ee2 0x1f5c32485490b66 0x12e43ec87c309ea 0x185431d86430b0e)) (q (w 0x3542ec87cd0f0e 0x2540d3811a8a93 0x253419a458785d2 0x198a353c7050ef6) (w 0x1f5c3b787bf0702 0x180435885b30b8a 0x1f643e383b50d4e 0x1814343868d0daa))) (q (q (w 0x89c11287c30b0e 0x3542a4858b0422 0x1f343c385d91186 0x244c36845498fa6) (w 0x1f1c1da837d0d4e 0x1a3436a85b30fb2 0x18043eb87c10d0e 0x12e42c386390c0a)) (q (w 0x16143e1801d01aa 0x8441138221044a 0x161e3e687c90f0e 0xdf412581d50625) (w 0x162c3e085f505de 0xc52353c6150c72 0x39c3e082ef06fa 0x1a9e35384b90192)))))) (q (q (q (q (q (w 0xbbc25c80e70f81 0x131c2c583310c2a 0x1dec33786710ba2 0xb743df46b18e0a) (w 0x25cc0ea81e30496 0x1b5606480e70f82 0x154c382c19107e1 0x1f5c3e086a706fa)) (q (w 0x1c6436a84b90c72 0x19243eb46a78df2 0x1a340dd85528dab 0x1a9c3be86b08ee3) (w 0x161c3e986d5076a 0x152447487710f8e 0x10a43c38421137e 0x26f40338443088a))) (q (q (w 0x1f4424b87cd0f92 0x1a1c290867a8d4f 0x1ac631d85df118a 0xba436ac1010129) (w 0x162c12783410bc2 0x1a9c3e18643013a 0x117c2c386b10fb2 0x110c4de854911d2)) (q (w 0x11142108429137e 0x1f343e8849700ce 0x12e204ec7870f92 0x1584474801d01aa) (w 0x26fc04e86190abe 0x19c22284210852 0x26f43e9859b0f7a 0x1f343e48787092e)))) (q (q (q (w 0x133204ec9b30fa2 0x1ef22a4c51f094e 0x108c3e9859b00ce 0x17642af85888b0f) (w 0x15242c3845f0d4f 0x190424b843d0886 0x26cc04e87cf086a 0x16fc3e887cd0f92)) (q (w 0x7fc2188578813b 0x15644ab45878c6a 0x1a443b586c08b7f 0xc7a067c009019e) (w 0x102a358c38d05fe 0x4ea360c1b705ca 0xe1c189477189d6 0x1e1e30486628ef7))) (q (q (w 0x1f2633889a10cc9 0x1f3602280470665 0xc7618e861d064d 0x163a193c217065d) (w 0x230e2ac8641086a 0x243a462c1050681 0xbc448148e9834e 0x61409f490f86da)) (q (w 0xac40e7826e9227 0x253603a829684df 0x1cfc229869f0e59 0x1cb61b483ee8d3f) (w 0x25aa39fc21f0679 0x41419f4957820a 0x244e062891292e7 0x114a4d9c10509a5))))) (q (q (q (q (w 0x4241a0472b8e56 0x26fe113833c937b 0x1b924e2c0ff018d 0x62409f46ab8d56) (w 0x27260768320938f 0x21a4e5c0e70641 0x1c6c1f846b78d6e 0xb7c1678094939b)) (q (w 0x1b2e36586e4939f 0x135e078851309ad 0x1dea372c37111d5 0x19c22048eb85de) (w 0x12dc30d84be93a3 0x12fe1cd831c896f 0xc8c4e9c6310975 0xe9c1a249d58c72))) (q (q (w 0x275e1b588ce868b 0xc8a4bfc37112fd 0xcec19f82430c2a 0xcfc15a89068487) (w 0x142c25b49078682 0x276e177833293b3 0x277617883670629 0xc924efc5b30cd1)) (q (w 0x18124f0c2ff0726 0x23741f849e38b4a 0x1cbe397845293cb 0x279e437837d1171) (w 0x193c4f4c4fd0cc9 0x1354253853293d7 0x177c2c449ed89a6 0x19c22249ef8c76)))) (q (q (q (w 0x1ace3b386b293e3 0x224f9c067049d 0x5a24fac76b0d22 0x19c24fbc0710356) (w 0x177c2c549f98c92 0x27f630a861913f7 0x186411285e10b15 0x9840e949ff8c2a)) (q (w 0x7a4130828e9403 0x28162d6826a9407 0x281e078851309a1 0x1992504c06704a1) (w 0x252505c6fd0d52 0x15644f74a0d8f36 0x28465058314941f 0x17fa509c0f10225))) (q (q (w 0x17a42c54a158bc6 0x18642bb4a17844a 0x120430245778afa 0x18408d457d890e) (w 0x286e3ba89de9433 0x1a0250ec4970bf9 0x2da30fc6830c3e 0x19c3a9468180c2)) (q (w 0x1d4e08281188d07 0x287e1ef83e10129 0x10f2172c2e50659 0x240a196c415082e) (w 0x7743f84a2185de 0xf2c04a4a2383c6 0x174448f4a25879a 0x11b4234843c923f))))))) (q (q (q (q (q (q (w 0x28a60338118944f 0x28ae27384e50999 0x28b61d385d10cdd 0x181c23985a508bd) (w 0x19245054a2f8c0a 0x28c607e81109417 0x265a519c1050229 0x265e19f833d0202)) (q (w 0x133251ac0ff09a1 0x17143014a37886a 0x177c3024a398bb6 0x28f61e484089477) (w 0xcb45174a3f871e 0x28be2e68602865b 0x284632482ef1421 0x2402520c07102bd))) (q (q (w 0x13ac1ae49018936 0x1cc4724a4389d2 0x23962758a4302be 0xc9a354c6a912fd) (w 0x18ac1ac4a4385de 0xd7e12f835986be 0x19924a9c64112a5 0x188c26a4a458c92)) (q (w 0x1dac36c44cf899e 0x17fa26ac0870d6a 0x93a36cc6890bbe 0x281433e4a478422) (w 0xd641ae86250616 0xb5c344896d025a 0x281632c83c90722 0x19b428c8517126d)))) (q (q (q (w 0x146648981128a2f 0x28f2524c62506b5 0x19f2502c391140a 0x196c2d285a91492) (w 0x29262e58576947b 0x292e23484730c05 0x1bf2526c5db0cf9 0x98c1ad46a98d52)) (q (w 0x293e18286fd8cb6 0x2832528c0670235 0x166c4344a0d909e 0x2956315833e94a7) (w 0x295e23984750529 0x42e322810b067d 0x1ea52cc5130999 0x46c23a8035806a))) (q (q (w 0x162a03dc0610d02 0x153223ac4d10c5a 0x1db43ab4681892e 0x1ca622985d70e52) (w 0x24023abc4990a99 0x12ac063490180c6 0x196c1ad44ab81f6 0x2976130835a94b7)) (q (w 0x297e17182d10129 0x187a486c77d1219 0x125c2a545f78bee 0x1dac3aa85c094c3) (w 0x1b6a229c4530e4e 0x240f386910ed6 0x17062e6829483cf 0x1c3a348c0b31285))))) (q (q (q (q (w 0x1c3e37c86db8efa 0xd3c38ac7230e29 0x1c9e4bf811d0ef2 0x94e12985b30521) (w 0xaea34ac6950011 0x1a2451f4755844a 0x2437486c29287 0x10d44e846e981f2)) (q (w 0x190421a858893a3 0xf3c344840a947f 0x1126242844894c7 0x10da243c4870bd5) (w 0x12142984437882e 0x14d624285348a63 0x8d2242c4850a65 0x1341184235809a))) (q (q (w 0x8ce02682328463 0x432299c2b111f5 0x18e4493410d8096 0x16fe31a85be8bd7) (w 0x3e247ac63711e9 0x11e424540f9808a 0x156021805488f3 0x146a20fc40f083d)) (q (w 0x11f428e448b88fa 0x147623f85d68a37 0x1a10dc0470435 0xc142aa400785ee) (w 0x175e18286c88aab 0x250a364c1bb12b9 0x190424f48fb85c2 0x22fe20d88be893f)))) (q (q (q (w 0x14a049c0931305 0x11fc3944053872e 0x2476182891c8e53 0x2812196c57d0659) (w 0x1164472457d91f6 0x1a7634e800891cb 0x21a004c6a10011 0x1ad404346a18d72)) (q (w 0x21e35d80868d6b 0x138a051c6bf0145 0x1d9430944e38e7a 0x138e3be84e28c27) (w 0x28a35cc74d0e69 0x1dcc38840a38e9a 0x1afe39186f48d77 0x1a5235ac76b0d69))) (q (q (w 0x1db436946958eda 0x1b163b386c48da7 0x1ce236fc7670dbd 0x1d6c3ac46f58ece) (w 0x1a763ad869c8e23 0x21a004c7450011 0x1c5c36640878e8a 0x1b8e38b86e28d9b)) (q (w 0x7220dc41b0039 0x106400e4415882a 0x105e20b801c8833 0x7222cc4590039) (w 0x200c00e471790e2 0x1cd63f3801c8e47 0x7239cc8890039 0x220400e473d90fa)))))) (q (q (q (q (q (w 0x1d3643a801c8e8b 0x723acc81d0039 0x20d400e475b90be 0x7643c801c8ecb) (w 0x117a00cc01908bd 0x6c22f40118022 0x117e3cf845e8037 0x14ca21bc483086d)) (q (w 0x13c20b4533809a 0x1c5e3d08716882f 0x1c8a22fc7a308bd 0x1e2c39a47238f1e) (w 0x1ce63dd87388e6b 0x1d1239ec7af0e79 0x1e9c3a647458f66 0x1d663c987588e9b))) (q (q (w 0x1d923adc79d0eb5 0x1edc13c47658f2e 0x763d5801c84f3 0x2472049c08d0125) (w 0x1a242be4767872e 0x1dae1cb88e48afb 0x8323b6c3d111a5 0x17142e5801b0022)) (q (w 0x1da106c295051e 0x4e422c40398072 0x1634310859080ef 0x1dce17783308b1b) (w 0x1df630e86310979 0x1e2e30b86290975 0x1caa3c7c30b06c1 0x198c27c84ff0c96)))) (q (q (q (w 0x4b41ac47938cd2 0x31a3cfc07d012a 0xc3425280fb0266 0x1e86186895481f7) (w 0xe3c16782df0f3d 0x4dc2818762859f 0x12f23b1c4a30cba 0x1a62237c47308de)) (q (w 0x27123cfc2f305ea 0x18d445e47a381aa 0x18c24d80b68f5f 0xc3418584588fcf) (w 0xc141ec898c9007 0x18d42ad8632903b 0x217e26c88a4906b 0x19742794871915a))) (q (q (w 0xc54465870690eb 0xd7243cc2ef0ee6 0x1bf400c487d8c2e 0x296c00d46fd861a) (w 0xb64201488184c2 0x155403080949113 0x35407e80fb0222 0x154c33b854c91a7)) (q (w 0x23ee30c89a691cb 0x84419980f10229 0x12743438552923b 0x185c31484b89287) (w 0xe5c038828e92bb 0x614062810c9307 0x229c2cd87ee830b 0x18ec2f28588931b))))) (q (q (q (q (w 0x95612a869a934f 0x1a6e00d80191095 0x1332396c2c30e59 0x10d42c489c58c5a) (w 0x6400d8722940b 0x24375825a94b7 0x35c19040098b46 0x7bc18f425b8606)) (q (w 0x1d7428e46eb8602 0x1c6c465890294cb 0x29a648c866e94cf 0x6c00c80110eb5) (w 0x64008875894d7 0x4452d4a6d8036 0xb14034827a94b7 0x1a6e008869a858b))) (q (q (w 0x8ca537c1cd0c65 0x643b24a71856a 0x20e641c801b0022 0x1a82410c82114d9) (w 0xfc2536c3b70772 0x25841f74a7392c2 0x27741d78a7294eb 0x218e4318a6a93bb)) (q (w 0x13ca535c9610625 0x15ca279c11d0a26 0x245c1f844238846 0x6c00c873494e7) (w 0xebc3384a778022 0x27761b389dc94f3 0x162a53dc2010639 0x1fac53b4a7d8ba2)))) (q (q (q (w 0x11fc23e866c94ef 0x5c40b9867094ff 0xb041d583ee82e7 0x106420d86329503) (w 0x2a1617e83209507 0xfc2396c3af0e59 0x3a44254a878332 0xc7a545c0d71513)) (q (w 0xe9c33e4a8d85fa 0x4400c8278951f 0x24da44bc8970036 0x2a46447887b0f5a) (w 0x1e52549c5590ae9 0xc0c3b24a958f9a 0xc461e78310952f 0x22ca280c69f0a01))) (q (q (w 0x206234fc8a70d0e 0x2a2254cc36b06e2 0xc7c18e83030602 0x1584116858a863f) (w 0xedc1f74a898c86 0xa843944a9b8582 0x5b60b6834e953b 0x122c28e87110e85)) (q (w 0xeb40b683f08e23 0x1d0e28989f882db 0x2a4a35ec2df0d79 0x2a7e31b85cb0406) (w 0xc92550c5d10cd9 0x25aa551c39f01ae 0x1cba552c1090952 0xd3c2d081270d9a))))))))) (q (q (q (q (q (q (q (q (w 0x157447a4127869a 0x2aa615b8230954f 0x2aae17083990819 0x198c556c8ed0625) (w 0x2a2c1818320955f 0xc7c10081ef1096 0xe0c40b87fd0f8a 0xc7e1b2837d0702)) (q (w 0x12ea3e2c92d0cd1 0x2932496c6190c5a 0x196c34383d90c7e 0x109c49685789517) (w 0x12545174ab18c6a 0xc2420a449585c6 0x4144944a2f860e 0xbf41a04ab38c8a))) (q (q (w 0xcfc11786d4956b 0x19ba36aca25067a 0xed41988ab78c1a 0x1e2c236895c9573) (w 0x140c290854e9577 0x269628489a4957b 0x266a55fc4970889 0xed4198499b860a)) (q (w 0xba42ab4ac185de 0x9ae0e7826a8aaf 0x2b0e186812f06b9 0x9aa52ec30b14b9) (w 0x123c23b426b8562 0xc7e1b5831e958b 0x2b1e1be836b102d 0x1a740bc86c701f1)))) (q (q (q (w 0xfc234ec333065e 0x1052363c3b3032a 0x18c425c4ac98862 0x2b362ac858e9597) (w 0x275418183011591 0x81422d4ac98646 0x7ac4254acf83e2 0xbbc4774ad183f6)) (q (w 0x2b4e0cc853e91df 0x45a4bcc42912f1 0x2b5607284bb0066 0x12d256bc55f0c65) (w 0x39c25c4ad98942 0x3040864adb8942 0x63c0854add8236 0x133c26989ed0c62))) (q (q (w 0x27b61c083ee8217 0x2b7e36883b511cd 0xd0415a818f07c5 0xfc1264ae189a2) (w 0xec1264ae38066 0x32418d4ae5805e 0x16fc25b81d515cf 0x16d43954ae9884e)) (q (w 0xb240cd83f495d7 0xec40cd893695db 0x2bbe1f783f50d8e 0x8e619782390625) (w 0x13dc578c64d0cc9 0x1744534895895e7 0x29a62c785890422 0x1c0c386823907dd))))) (q (q (q (q (w 0x114a11cc2ef0e42 0x240c23285d309be 0x199433789f911de 0x1de43c288cb0cc6) (w 0xdf44ac82390e0e 0x85c1da864905de 0x23be07689308ba7 0x212e18083031095)) (q (w 0x24c63fe85bb10a9 0xb2a523ca470665 0x192c32689370b7a 0x1ad437b86650cd2) (w 0x192c2db866295eb 0x13ec39782cb15ef 0x1ad437b8af509ee 0xb2e1d883b30d4a))) (q (q (w 0xc4a35ac2dd0bfd 0x140c34d46f785de 0x19f234dc84f0a12 0x177c31d867b031e) (w 0x221631a888495eb 0x103257cc4351565 0x2bd44b14afb835a 0x2aa451f49639476)) (q (w 0x181257ec5591186 0x25257fc68d092e 0x157c2c54b018342 0x135c3394b038bb2) (w 0x18b442d83b51572 0x16342c785d10bbe 0x157c51f44d78c82 0x6c45804ab98bb2)))) (q (q (q (w 0x2c1606583149603 0x76c0f2879f0d2a 0x1c0c2b48312960f 0x198a584c60f0ef2) (w 0x18241bd8b090ace 0x136434188508acf 0x159e2b388588d07 0x155a36fc6df0d41)) (q (w 0x190c1a0824f0202 0x1f8442b822700ce 0xbbc417859b0b2a 0x213c3cd831305da) (w 0x5fc2ab4b0986f6 0x89c127811b022e 0x46c0bf81169617 0x13940c6853082ff))) (q (q (w 0x23ec21a86850d36 0x162c2c88b030c4e 0xed442d85df0c76 0x24740788331074e) (w 0x19c585882f0226 0x24522c8c79b109e 0x136442884350c82 0x2c360d3818310a6)) (q (w 0x214c0df849b0d05 0x263c2b64b0f87ce 0x2afc474841d0bc2 0x1e6c2ab8b0f092e) (w 0x19c2ca8857109e 0x215c586859b0fc2 0x40408c4b0f8b2a 0x21641da89f89623)))))) (q (q (q (q (q (w 0x1a04289852910b6 0x127a589cabf0962 0x214c26c88510206 0x3944b382211626) (w 0x20bc177859101aa 0x249446d879b1622 0x135a589c0670df2 0x2acc506882f044a)) (q (w 0x214434184350936 0x1be449288db09b2 0xedc04b851689af 0x19242dc85b50cde) (w 0x178442c885b012a 0x181c30086870ba2 0x10d42b688510b66 0x125c55f8443083a))) (q (q (w 0x2c4c2ab84d710a6 0x21244268067161e 0x2494427879b0f32 0x1f8437f87610df2) (w 0x5042ca88570b36 0x2c4a28bcb090ace 0x1a1c4664567961a 0x159c26b809510a6)) (q (w 0x25641da885b0bbe 0xb741258211044a 0x213c3cd86f911b6 0x135e0338989105e) (w 0x23a43c989b50b21 0xb74125822510b2 0x1e6c424884d0ad6 0x32403381d5109e)))) (q (q (q (w 0x135c18a80cb0d32 0x20bc17781e30ffa 0x165442b80671312 0xdec0ea81e10fc2) (w 0x76c0f287991092 0x63419544d78a2e 0xb7448a89290496 0x214424d84350c82)) (q (w 0x135c42984d90d06 0x1ff42ca885700ce 0x7540f081e30fc2 0xcae427879b0a2e) (w 0x19f226bc59b0fc1 0x107a28bc5e907a2 0x214220fc9f50e4a 0x190c36a456789b2))) (q (q (w 0x13e427f8aea8b23 0xbcc4a086990cc6 0xc4c06580cd0c1a 0x2bc22f4c3890636) (w 0x1a6c2a944f989f2 0x2bfc2e285e111f2 0x215c24b868d0dc2 0x211c427879b0b2a)) (q (w 0x23e423985528d07 0x1a0c2ec85e10b9e 0x1a3417386e115fe 0x1e6c2ca8857092e) (w 0xcac4238565109e 0x18ec28b468389ae 0x192436c885a8a2f 0x1a6e33486650b66))))) (q (q (q (q (w 0x23040ea86f7105d 0x1c0c173806704a2 0x215c173869b0ef2 0x135c19588470b2a) (w 0x1a0c42984fd0712 0x1a0e07e89448657 0x198a195c32b10b1 0x2422325c64b0b6a)) (q (w 0xd3a34dc639073e 0x7cc10c46d586e6 0xad40e942198c6e 0x197444b41d38566) (w 0xcee1a1833a8db3 0x7fc0f684170b1d 0xc244de43438ab2 0x1c9632489e88dc3))) (q (q (w 0x1e6e1c4837b10d9 0x1f22427c307082d 0xbc08c47c98a26 0x8b41a048cd822a) (w 0x195c33f49bd860e 0x38425b49e98a42 0x2836032825093eb 0x19f2575c39f0639)) (q (w 0x1052578c3d10bc6 0x2bfe25c84b501b6 0x1a942da85b90e5d 0x2c361c089869613) (w 0xd22587c3950641 0x7ec39c43498602 0x7fc1284b1383d6 0x17543374b1580be)))) (q (q (q (w 0x247c26645d5876e 0x1cfa48fc435147e 0xc4127473f860e 0xf7c19e4b178492) (w 0x1341a04b198446 0x7ec20c4b1b8096 0x18c41914b1d83d6 0xc6258fc4a5163a)) (q (w 0x2c0218cc38703c6 0x2c86206840507a2 0x2c8e32c83d90cf9 0xcf2592c6490cd9) (w 0x59a593c3410316 0x19a2594c397025e 0x8842c54b2b91c2 0x18c42664b2d8ac2))) (q (q (w 0xf4060841a965f 0x106a598c4b50972 0xf5419e4b338ac2 0x260259ac3050446) (w 0x18542ba4981884e 0x55c09d4b378c42 0xa141ae80b708ee 0xfc018828104fa)) (q (w 0x1ce213ec06f001a 0xa0644d801b0032 0x2562142c8ed0cd1 0x109c25d447793ca) (w 0x2ce6131836093cb 0x2b5459dc17f0219 0x38c0fd8322967b 0x9441558234967f))))))) (q (q (q (q (q (q (w 0x2d0e27285349683 0xa025a2c25f06b5 0x1ce2140c89b0022 0x5a40b18073025e) (w 0x13c21b489b872e 0xe62388038886f 0x1b62425c2ff1095 0x35407d46d98cb6)) (q (w 0x201e4038a5a81f7 0x1b824d3c55f134d 0x22404946e18c8a 0x1e8e25487a28127) (w 0x108a35ec39d0d79 0x15642114a5b8b92 0x2a8e1818aa28847 0x2c624d9c6451365))) (q (q (w 0x1a245784b198c7e 0x260631a898095e3 0x241a4f5c37713d5 0xc2c44049079636) (w 0x2b2631a8ac89103 0x2bfa20fc40f083d 0x18b45984aff8c72 0x247e320891e9663)) (q (w 0x2cc2165c3e90595 0x4c46943e98c32 0x2cc6030811091a7 0x2d1e44284271259) (w 0x2d2631a892d0ae5 0xd8a43ac13110e9 0x16c25a5c65b0b52 0x2d3613185c50bb2)))) (q (q (q (w 0x225a5a7c13102cd 0x29f25a8c5cd0b8a 0x7a45004a7d8422 0x672500c30b0ac2) (w 0x170c44b419d89aa 0x145c11844d58b92 0x1624313856112de 0x1a6228bc63b0b1a)) (q (w 0x2c3a5a9c1df03ae 0x116432f4b0f81be 0x19a232fca8308b6 0xed441f4b5589f6) (w 0x12a451a4b579166 0xa3a5acc525146b 0x141c41c4b5b84be 0x2ae442048398a1e))) (q (q (w 0x2d7e2e1857496bb 0xd623c7c65b0f1d 0x170c4c04b6184ce 0x293632a8a4c9303) (w 0x18e45b1c2ff0641 0x19c4154866c96cb 0x2a5e1808a968553 0x1b4218cc2f10631)) (q (w 0x1dd44c34b678eea 0x2ab43684b6991a2 0x181423585fe955b 0x2db61e2835896d7) (w 0x4c432e880300fd 0x3343cf407f872e 0x24d622b89348f3f 0x232c47089410629))))) (q (q (q (q (w 0x2dc61dd832e96df 0x2dce210850f0969 0x83234dc1ef0d35 0x252106c2950b9a) (w 0x158c3c781d3030e 0x280c4c180750036 0x1fc1cb830b03d2 0x2dd61308015001e)) (q (w 0x74c15c828d0b61 0x196c0c3876707ca 0x1f412e85630f1e 0xc2c03a80710036) (w 0x54007807f072e 0x143c00d41d384c2 0x1fc1cb81650f1e 0xa361308015001e))) (q (q (w 0x8323b3c6490a29 0x1fc52f8b7596ea 0x61c0e98015001e 0x9841cb835b06c2) (w 0x1a445ba4b778616 0x9840e9830b0d36 0xe5c00a800f00fe 0xa341a98b7696eb)) (q (w 0xc2c34d81d316ea 0xd4e2cd88ae851b 0x5450182db135d 0xc2c34d820c935f) (w 0x9841ac812d135e 0x1fc146888100ea 0x297c1cb8015001e 0xe5c1468359025a)))) (q (q (q (w 0x2802146c261002a 0x74c440469b8442 0x3c03f839700ea 0xdf441841d3802a) (w 0x26be2cd88b09103 0x281c3384a018fea 0x190c116833c940f 0x22bc0f0882896eb)) (q (w 0x1fc2e2801a96ef 0xa525bcc015001e 0x1e3c0968b7914be 0x1fc13081d30036) (w 0x3e1cb8015001e 0x235a03fca5f0b81 0x166c3ee41d392c2 0x238c4c345c1904e))) (q (q (w 0x2523c7c38113da 0x1b425bccb27166a 0x92a5bdc9c311c6 0x19ac1f24b7d80ce) (w 0x1abe03386ae87cb 0x2dfe17783b5065d 0x24da564c0e71591 0x1abc3f54b81858e)) (q (w 0x1fae05d83328d5f 0x2dea5c1c37d0da1 0x22425c2c2c30702 0x9c42e748918b36) (w 0x2dc617b8b70970f 0x1a925c4c1f50639 0x27142c94b8b8336 0x18dc10189e08b27)))))) (q (q (q (q (q (w 0x2a1e1bd8a86938b 0xd025c6c64512e5 0xbf41914b8f81fa 0x10f421388909723) (w 0x120635784810906 0x8c2241c6391391 0x37c25f41cf839e 0x1abe071831c897f)) (q (w 0x81c448c4a50831 0x39c25d49c983e6 0x1e7e3cf831a9727 0x100a5cac0e71509) (w 0x18e44844b97835a 0x2e6627f86689213 0x22225cdc1fb0d5d 0xe1446b4b9d835a))) (q (q (w 0x19141828972973f 0x2e861d483ee92e7 0xd9c1f84ba386d2 0x2e9e1828340974b) (w 0x225a5d2c3af1749 0x2ea63eb850f0a0e 0xfd25d5c427096d 0x125c21e4a6b94d6)) (q (w 0x157c32d8b4c975b 0x282e5058312969b 0x12e2277c4ef0c65 0x12da5d7c4b5007a) (w 0x7dc1258033005e 0x1f5c1be87c69763 0x10bc25b47d78f36 0x11125d9c0eb085f)))) (q (q (q (w 0x16602c84250922 0x5a207bc92301ed 0x1d41478a570076 0x5a4275813e884b) (w 0xe1c45c449182be 0x22044214a579026 0x22d41be886a9103 0x15642e58884976b)) (q (w 0x2562408094976f 0x1f23b6c4810ed9 0x1204367407d8902 0x23e624088f88d9f) (w 0x14a474c48111d1 0x12044b640538902 0x241e240890692db 0x265a52fc48114bd))) (q (q (w 0x12042be49978902 0x267e240899e8afb 0x287a12ec48104b9 0x12043484a1f8902) (w 0x28962408a248d23 0xb3a00dc4810035 0x12044e742cf8902 0x234e24088d2939f)) (q (w 0x6237ec4810df9 0x120400840198902 0x155e24085568023 0x2c022c8c4810b21) (w 0x12045854b018902 0x42e240810a9617 0xa324b1c48112c5 0x1204590428d8902))))) (q (q (q (q (w 0x836240820c9643 0x3a172c48105c9 0x120403f400f8902 0x12062408b7880ff) (w 0x23ca5bcc4a10f5d 0x2962479c1f90ab2 0x12b42bd4a59886a 0x13419d44ad8c5a)) (q (w 0x178c04a457b8096 0x12c02784d29773 0x7542d98aae9777 0x3ac25b4aaf910a) (w 0x10a425b4bbd8852 0x2f062ef85fc977f 0x2eca4d6c3051359 0x177c28b4bb38a1e))) (q (q (w 0x18ca28bc689086a 0x443a24bc38aba 0x25ba5e2c0190036 0x10524b7c6890bbe) (w 0x117c5e3c0190036 0x822216c431085a 0x6c00e4bc98022 0x1d325e5c0190022)) (q (w 0x2f3600880190036 0x2dca427c309109d 0x10b42bc4b738942 0x2f461118094979f) (w 0x213a5e9c6551069 0x18bc113858f162e 0x1ab62dd86ac962f 0x2f56436836710b1)))) (q (q (q (w 0x2f5454c837d108d 0x3443ad4a99861e 0x2a762cf8a9c97ab 0x17442c283450ce5) (w 0x1a4401d8246868b 0x91e02d88cd022e 0x2c5c57286910221 0x16c113833b0682)) (q (w 0x2f5e298868495cb 0x2525ecc1ab0235 0x18c5ec4bdb80c6 0x8bc080809497b3) (w 0x2c6c50f833d067e 0x15e02b811a97bb 0x6fa41ac8350859 0x87c0134bdf8116))) (q (q (w 0x2c6c50f8996804f 0x2f8e116858e97c3 0x24025f2c6570859 0x1542171c2e30356) (w 0x2302480c4970372 0x141c2164be78aae 0x1dae3b5887497d3 0x4400c801b0e79)) (q (w 0x2fae0d5809490eb 0x46c08180610129 0x3fc08b4bed822a 0x2fc6081809497df) (w 0x2525f9c1051335 0x1a125fac1b7034a 0x28ea5fbc6570a56 0x89c19d4bf98936)))))))) (q (q (q (q (q (q (q (w 0x2b34427834097f7 0x1bc2566c22715ca 0x44a378cbf5045e 0x1640084bfd8356) (w 0x8b42978419012a 0x269c253804d045e 0x255c55288c312a6 0x6a02cc105086a)) (q (w 0x31a297c6550cae 0x26643a24aa5825e 0x251408b80e5109e 0x26660828ab300ce) (w 0x2a0a5ffc067022d 0x2f8a600c0db01de 0x25843964be38ac2 0x1bca601c1dd0ed2))) (q (q (w 0x9e2379c30501fa 0x1da2602c0d101ba 0x1ca43364c0792c2 0x2a644154c098552) (w 0xda43fc4c0b958e 0x1fd21b4c9a3102e 0x1fe24d1c7dd06fa 0x248e491882b0702)) (q (w 0xc4a4dec6431379 0x2c3a6479f8f3e 0x303e2e588a6981b 0x1a825a9cb530f3d) (w 0x29b2608c193032e 0xb0c1fa4a6d8592 0x30560cb86a49827 0x2bdc609872f0326)))) (q (q (q (w 0x162a60bc38309f2 0xb0c1f74c198572 0x61c0af4c1b86f2 0x290404a44918922) (w 0x2f6a520c013025e 0xdec6094bdb8092 0x208c3e788090332 0xebc04f83ee983b)) (q (w 0x2e94540816d033a 0xd9e32982f106ce 0x57a04dc09b0339 0x29c419f4c1f833e) (w 0xd9a610c305174e 0x1dbc3bc86db0e42 0x272e31c89ca86cf 0x72538ca711569))) (q (q (w 0x29e255ac20703e6 0x2f4419d4c238ca6 0x67c5f54bd18af6 0x2ff60308bfc97d7) (w 0x2ff4088819f0129 0x22d2612c05b01ba 0x34400e4c278c92 0x30ae1eb89489853)) (q (w 0x672614c0dd1851 0xfc41f7809f057e 0x7ac0fd801c985b 0x208c1bd87ce985f) (w 0x6045ef83e29863 0x301e6038ba497bf 0x1b3a619c3791825 0x213c4d946d98db2))))) (q (q (q (q (w 0x14ec1f84c358c62 0x30e60c88112986f 0x279261dc4290081 0x16543f84c3d8c6a) (w 0x12140c18112987f 0x12e425d84e50876 0x191449484a109a2 0x16643f14c41820a)) (q (w 0x45405689069887 0x191408280ad822e 0x228c39287ce988b 0x1de43908c12988f) (w 0x312e26c87ec9893 0xc146228c4d8b32 0x2d42598444989f 0x2f6c32e81190c66))) (q (q (w 0x8a41eb8485012a 0xcfc61084d103a2 0x4142508ba71636 0x15fc62683050c8a) (w 0x187462241d1989e 0x136441142299882 0x30861148c4c8967 0x128461a8ae1067d)) (q (w 0x208a570c645020a 0x1364626c85113ba 0x394570809d0332 0x308406480e701c2) (w 0xfd20e8cc4303a2 0x2a6c60883f114da 0x2d4c17a8b0494db 0x29b61bd8a6d15c3)))) (q (q (q (w 0x744582c5990fdd 0x2d4e0968c1e83a3 0x166c45786351881 0xc146224c1f9142) (w 0x12dc2838bcc9843 0x2d1c2138a5b0b86 0x308444f85590c6a 0x74460f809d0b36)) (q (w 0x224c5364c2189b2 0x1c0c39087b110fe 0x310e3bc87249883 0x1de45db87211839) (w 0x166c6228c47113e 0xc141bd84d9183e 0x2be42594c1d8282 0x308460e8c4f9052))) (q (q (w 0x31244044c1d83a2 0x66426c8c21988e 0x2c3c1b28393013a 0x307462286390642) (w 0x2be460f4c1d860a 0x2022623c1d10982 0x166c601889f176e 0x13644288c1f1046)) (q (w 0x307660e81d1188e 0x7cc25d84a50e99 0x166c44f8427040e 0xc8c60fc63909b2) (w 0x307417e8c450c72 0x74457c87f2983b 0x307660e8c4b183a 0x310645a8c411885)))))) (q (q (q (q (q (w 0x2dd41a283a714e5 0x105c26885131512 0x191408289290942 0x227a1a2c0d501ca) (w 0x31041a28c21176e 0x30860cc80e10fae 0x30844148af91045 0x13642cd80e1013a)) (q (w 0xd144144c41860a 0x6646268c351842 0x166c07080e5013a 0x7446208c0b09b2) (w 0x30740738c1d0192 0x2dbc1d389cc868b 0x66427e830716ea 0x39406a87bd0e6a))) (q (q (w 0x1f743fa89a301c2 0xd143f98c1d0192 0xd1660e80e703a2 0x2736390870314d9) (w 0x29b61bd87250ef2 0x21ac26c8af910c9 0x12ea1a2c34503a2 0x128c3818b6f95ce)) (q (w 0x170c5c18bcb0ef2 0x221452d81d50b66 0x156431a85bf084e 0x2094455837d131a) (w 0xd1443381d11152 0x109c377801c83a3 0xc8c4c681f3040e 0x74417e80e70c72)))) (q (q (q (w 0x41408541d1868a 0xd1624d84428217 0x2494465814b0625 0x2dd61f887190e36) (w 0xf8a605c0a500f1 0x234047857b174e 0x241a026c04b009a 0x28bc07e8119016a)) (q (w 0x110c220842b12ce 0xcea047c067004e 0x110205acba717be 0x2e9e033857b884e) (w 0x2fec4bd8247082d 0x190c082810b0dc2 0x2cc08d46e1844e 0x214406483050902))) (q (q (w 0x75415e8c070d26 0x6640338989049e 0x190c61887cf1046 0x158460c4693844e) (w 0x190c1a1898897bf 0x3943ad4343844e 0x25ec08b89451833 0x4045f34c1d80ce)) (q (w 0x251407284169843 0x42c4bd80671863 0x42e32281050452 0x28bc25d4c4183a2) (w 0x16c483861d0c62 0x38408b811517fa 0x15ec2ca889e945f 0x10dc26c88a100ce))))) (q (q (q (q (w 0x2142620c1d11882 0x7540c88b35180e 0x2f644c4811b012a 0x40426c882300ce) (w 0x262632180e1145e 0x1b844c484d90d25 0x7446208643009a 0x1a4e26c8864809b)) (q (w 0x1a4c32281051839 0x72026c04d03a2 0x25ec370c0d501ca 0x8a632281050452) (w 0x15ec4c4c595114d 0x22a4114843700ce 0x72114c04d03a2 0x190c4de83410612))) (q (q (w 0x2545ef873e8af7 0x15ec07e8101003a 0x190c3d5805b00c2 0x2d408c457b844e) (w 0x1eac0708b0a816b 0x1cfc61080b48e7f 0x8a432182270af6 0x1360e8804d0f56)) (q (w 0x2d606980fd022d 0x7ac58e84150975 0x45c1918b3f0096 0x2d4114c0e70c72) (w 0x13417e81d1016b 0x2d2026c1d100ce 0x30e205ac2fd00ce 0x166445b41d181e2)))) (q (q (q (w 0x33a2bdc04d0fee 0x21c239fc2f305ea 0x15ee2bd804d15f2 0x15ec456810b10bd) (w 0x12a4552404d809a 0xed41d7882e8217 0x81c0f987348af7 0x28be0e38aa890bf)) (q (w 0x27b2552c58f0b12 0x299c60d4aa98586 0x3fc0854a6786f2 0x3745ea410b861a) (w 0x8e61be823881bb 0x2e2a58ec8e71489 0xe0c58e4b35832a 0xb0c1bf83ee963b))) (q (q (w 0x346068810a9717 0x164a597c625165d 0x52c33785130ba2 0xcd419882110c1a) (w 0xa9c197414b8c82 0x7cc10387448b27 0x52e078814a97ab 0x249446d843512a6)) (q (w 0x74e0e983f092a7 0xa8455bcab7065d 0x2ce400c4bdf853a 0x2c3a603c30d025e) (w 0x1e144fc4b0f85fe 0x237a60dc3b50472 0x246433848df861a 0x29ea48cc65316e2))))))) (q (q (q (q (q (q (w 0x61c09d4c1d81c6 0x8442e884748277 0x1dcc4ac866f01e2 0x20fa23ac7070efe) (w 0x384610cc3d0b36 0x20dc4218a6d0f86 0x272536c7951066 0x310661e8c3981c2)) (q (w 0x6643cd80c903a5 0x74e1da8c41187a 0x8e43bc85391489 0x1e6e1da837d1836) (w 0x128453681d3135e 0x23443ba872483a7 0x32407088d70f7a 0x29a407f8b3294db))) (q (q (w 0x2eec21a896b12ee 0x1fc42ca87f30c82 0xed43248a6d187a 0x74c3ef89a30fea) (w 0x74e026830f0942 0x228a536c4d91075 0x29b43cd8b3389b2 0x74e02681d31896)) (q (w 0x128440a80e71841 0x29b62508c3c8f37 0x30863e085c101c2 0x39c250863913c9) (w 0x25ac21a814a9883 0x21d455c88ae8297 0x16642838c410b36 0x18e425c84bb08da)))) (q (q (q (w 0x308404e80e70942 0x66427e8b1c9843 0x225c2728a36963b 0x12e425d893508da) (w 0x22d407386390c82 0x30840a08b1d1056 0x12843cd83b50b32 0x1fca3cdc1d3009a)) (q (w 0x73431986410b2a 0x196c484803f0e6a 0x128406882ff072a 0x52c3f94a378c72) (w 0x1dbc2ca88db124a 0x28dc3f0836b148a 0x13d453b8c3d0fe2 0x12e425d850f0a0e))) (q (q (w 0x2c7407386390f7a 0x1f7c3fa87dd076a 0x74c02684a10f36 0x28de60f85be8f37) (w 0x228451b859b113d 0x12cc26c859901ce 0x6641c183f0946f 0x1e6c51b8c4a983f)) (q (w 0x4ec1b041d383a6 0x98c008413b86b6 0x129420c835b1766 0xe5c31886290946) (w 0xa343ad479b851a 0x71c4614a3781a2 0x166c4348afd0b7e 0x1a4c3f1859910d6))))) (q (q (q (q (w 0x16020e9c04d03a6 0x281c3b9414b8296 0x21a2503c8db124a 0x35460c4afd884e) (w 0x3843eb8a109767 0x13f43e34a118192 0x284643680e11422 0x1ca260cc3791205)) (q (w 0x2b84468871d1536 0x119426f872b0a02 0x2e0c522866f0b3e 0x306c11c87790f0a) (w 0x22ac32485d306fa 0xed43d48877111a 0x219c3f7804d107a 0x2a7c4c645d383a6))) (q (q (w 0x1fbc2cc88a91016 0x306e2d98b46953f 0x1e3c5bd8c21914e 0xed454f82c30702) (w 0x209445580e70fde 0x74c41e88670ba6 0x7b43b241d3809a 0x7ac0fd87648ba7)) (q (w 0x2a7e1668b5a8f1f 0x2d6e06980ff17fd 0x1d6a2e9c1ff0ba5 0x2ffe1a489271736) (w 0x6fa620c1d50ded 0x1b0c05980f902d6 0x32408986950496 0x2ec0ea80290386)))) (q (q (q (w 0x2b0437b88d701e2 0x1c6c10888db1196 0xdec54384770e32 0x2ce1da81410332) (w 0x27223bc05b022d 0x311e18e8c4381be 0x1cc0fb8969052d 0x312648f886a92d3)) (q (w 0x24943908c3713f1 0x27e261bc76f0ef2 0x199429c853d14e6 0x2c1c3cf4a73986e) (w 0x2942583c6b70d42 0x19c1144c4d81ce 0x20e42ca8b5c8453 0x14e45ba4839907e))) (q (q (w 0x1b44522856b0a7a 0x247c4204b5d986e 0x2c343b78595124a 0x42c3b2800f0ff6) (w 0x10a42108b5d0af6 0x20fc41c88fb13ea 0x192425080e1187a 0x14fc3208a588af7)) (q (w 0x2c1c2ca80a11082 0x66441b88330f2a 0x22fc2e985789067 0x30f421389ab01aa) (w 0xfd4419883f0c6a 0xedc39087030e96 0x2c743bc87770772 0x1f0c27e81990e4a)))))) (q (q (q (q (q (w 0x1e5c42188810af6 0x1cc61d43b78942 0x174e02d857b83ee 0x384146810b04f2) (w 0xdf43eb80f71532 0x165455c88b48f2f 0x12ec5d484271162 0x27407084a10972)) (q (w 0x27fc1a28bf08f87 0x165445a843512d6 0x1edc3e186351162 0x29ca3dbc0670942) (w 0x1ede1da87b70c92 0x2c7444187b50165 0xed426080670f6e 0x1340e983b70f2e))) (q (q (w 0xa342e987588167 0x38456389230216 0x20ac1da8b1d0f82 0x205432483b514e6) (w 0x1340e980b31056 0x42e1be8b328167 0x1b4444f80e11835 0x2c7461b8b5d013a)) (q (w 0xed408584d91146 0x13405984b31176 0x18945dd84148167 0xc842f5834903f6) (w 0x18e425084bb063a 0x2cbc4bc84168217 0x13945ad82290602 0x11b4085815b0a22)))) (q (q (q (w 0x128425d84b9189a 0xc7a085c63901ce 0x2c7a18fc36516c6 0x7ec13c43b78c72) (w 0xc7c18e85eb0692 0x12e2259c63906ca 0x12c27a85d3876e 0x30dc03384c5148a)) (q (w 0x2ccc1da863901ce 0x42c07384b31176 0x2ce0e9804d0166 0x52e46d89250295) (w 0x12ce17783130df2 0x12ca3cbc55d1371 0x12ce3ff80f703c6 0x13943b789530b01))) (q (q (w 0x1f1c3eb85110e4a 0x1dba3dbc86d10ca 0x28dc423897f0296 0x13d443484b30f6e) (w 0x12e44bc84270842 0x21942508a110976 0x10d4534414b90da 0x18d4434859510d6)) (q (w 0x19240a586190c2a 0x282a0a5c86510da 0x21b43ff80f703c6 0xd8c13084148967) (w 0x13ac27488030f46 0x21a42598a370a22 0x25e4213842109ea 0x12843ce84bb0972))))) (q (q (q (q (w 0x19c2bd8a368967 0x1ede5b488fe8af7 0x1f0e43687ff01ee 0x1dbc49285951891) (w 0x15ec3e387d70e4a 0x186431a88690f86 0xe9c1dd88470966 0xbbc43284a10296)) (q (w 0x1364508886d0c92 0x2cc41881d31032 0x42c349414b809a 0x2ce0e980b30296) (w 0x52e18180d30645 0x88412544b3803a 0x16c59e457b83d2 0xedc1818301003a))) (q (q (w 0xdba349c7ab01ce 0x2dfa3e1c3651712 0xed446d89251296 0x1f0c06f87d09067) (w 0x19ba3e1c8ab0706 0x1924419483994fa 0x3242ca8c209067 0x1be43b788d71706)) (q (w 0x2272419c37d1066 0x27e40788995098e 0xed446d89250ee6 0x202c31a88f29103) (w 0x2e0c2b58277114e 0x1c643b786f71386 0x20cc45488810df2 0x13441e81d306fa)))) (q (q (w 0x20ce05988ab10ce 0x238452284f50971 0x16ec56f48818efe 0x7d40c8880b1107) (w 0x109c191811b114e 0x20f434984bb00ce 0x1eac07383b70c72 0x20cc412810b0f86)) (w 0x74c05988671156 0x39445f40b3809a 0x3a7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,134155184300180),(3,1396185707433091094),(4,2251510887994791519974630409420804),(7,918837139931947165),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,131403384955016),(17,88521222914112),(18,1153061706299465897),(19,1031424931324518536),(26,918828892453773453),(28,108312365498509),(38,139653010686135),(41,74053606357933454424907910),(42,145136608681988),(43,87970863521925),(44,1148544913942175927),(59,8080516166485946712196),(61,547232368000786668223638765713),(62,869299743993495686),(63,61964385010237664622903430),(67,14942214005766452543494),(71,9076829517443700695174),(73,9224218816401005355167),(74,95668115996806),(77,237708063293524588113074135046),(78,1277980),(81,129660245848911147956273160),(86,1107986125593690260),(89,139653010686079),(90,12282405033),(97,9445881521098324631742),(103,19948530528350729278636036),(104,118210050629779),(110,864780199434297408),(123,105564659490869),(124,1252047977422446610),(125,12550660243),(133,123159732199593),(134,963870386419851410),(146,14020088501504192290861),(147,234973840395912376422046390803157348393671558875545618),(157,619035913036677177452637946002),(165,134152566636691),(182,792376530320781445275872280607),(185,1720444884831445023),(191,10671521928),(194,117659959255191),(206,237708063293524588113074192390),(231,819750801170038951),(232,81372987531287),(233,1031449122392154246),(243,2028404381750012634529708617285636),(262,539798683283568282616250826892),(268,125906699329699),(269,10847144907794660253730),(276,99517749076114),(280,819750800968704162),(281,1035923583082487970),(282,1035927981531652258),(284,130870831952070099880812585),(289,470472529963214962081739735177),(291,7047417435763606864005),(297,6936768500367971164203),(298,106179065807071620372715647736749119029252),(301,1098981675319402643),(302,1148522920890466438),(309,128654404575399),(311,128655344099495),(314,517282373208643998530327267998798855946285),(316,89070240825468),(318,22838394147670992534588661047346903572227323732101),(320,1144042962843959422),(322,1391681011582730300),(326,102815948365981),(340,1720444884831944751),(343,94905362591999278646181930),(354,742796666782169733297973993489),(357,4237311745022750506392440503135045280143114246),(359,58337570675921678262050950),(369,11611119761),(370,869292046204256390),(392,1148524020133937302),(395,9003042531802678108308),(396,93091900251240875354857492),(398,103366241058964),(399,9002826340875064844349),(403,11437445230550093021225),(405,837725059920863261),(406,1153043015273152688),(413,104465886920854),(417,8523427186985137225864),(418,13288743048),(420,1098981675319500963),(421,68915413338628502156542084),(425,126459138850857),(428,855787295844155546),(431,7010609527555657932954),(435,63307059402984346203805621696369754118),(436,837768498280669245),(439,1008900880973963325),(475,950359038520098950),(498,7084410011900531949695),(500,1022438072565031046),(502,3547421),(522,887298196832829572),(523,109412279795844),(524,950348591616016516),(525,1022406185653944452),(527,2804215866271046090756),(529,1099008066954502349),(530,507612242114560930430376452229),(534,128658230165701),(535,120960037585029),(539,15436792007),(548,139653010940059),(549,1026909232438181952),(553,269902968788186869195566759980),(556,986377388634980484),(557,1058434982672908420),(559,128657491853447),(567,1099008615300833428),(570,69124845825573525167428533003139604533),(571,92918800089221),(572,184724396580940),(576,609123023362784143795528269958),(577,103366241173661),(578,1144037465621479582),(579,1144045712696983726),(581,12913153249393756520478),(584,472949921383446610264605212812),(586,1153052360249286801),(591,127008022773910),(597,8080475632439965941907),(598,9003074083391234793636),(601,73752739953079104916455520),(603,14765555860),(607,106115020128413),(610,12147933320),(615,122060220711062),(618,130307497607292),(619,102265856499770),(625,124826092304153396034289690),(631,74357940935343790536409266),(633,9224362949183414198299),(636,1711436583984922653),(640,262472305979671133941301526556),(650,14093884496543493054526),(651,1148544913002471592),(652,8043618173639388725384),(653,12913288357382577635358),(654,1648378493627318318),(663,140204578537635),(664,1008928926708973726),(665,126456052408487),(666,1144036915530088606),(676,1108009218089869510),(682,842273747377660054),(683,97318121750662),(691,117660227215418),(699,129757741613220),(701,8523188490707328589960),(702,9408708775135029731462),(704,126456722923584),(707,125909249368197),(710,130857387475110),(712,8523265057399155851398),(713,11437481259347111985199),(735,15504023716),(736,125356406538292),(745,9003001999405427622022),(746,14093884496543895527471),(747,9224218816401341014189),(750,1099008066954502340),(756,63144577091456966753701091441725644806),(757,12617949331),(763,9445881505704087896241),(777,1945622115810689074),(783,1153061708313116862),(805,1711436585059000380),(815,5152341179578190681795455718834308),(832,123709958095008),(833,12282126472),(840,105015240040582),(841,604182446913190211582241874016),(842,14499438098204019703812),(843,3514653),(844,14647012050793696116740),(845,1040434329870999715),(846,51509329287316113879214443337011478532),(847,1157550457016320096),(848,14610172612439680614406),(849,15089733908562725355524),(850,15089787958356128956422),(851,135255702692038),(852,1391681010508718133),(853,3481897),(854,11400650854582911991853),(855,103366241058949),(856,1098984424501321892),(857,3252489),(858,1153052362329661609),(859,14462598659850004201478),(860,3514711),(861,3416379),(862,8707732492637753811089),(863,3547437),(864,1153027620230996113),(866,3252503),(867,11806353092076122857503),(868,15101296833),(869,2531625),(870,3350811),(871,619026846056096037842839535750),(872,1711437685778645052),(873,14499618272979467206722),(874,777463219196379063835288641562),(875,869295345141883016),(876,4138077081123561902506967917707388),(877,3383611),(879,10883930309550351187974),(880,123156175167584),(881,3350823),(882,1387177408666705940),(883,1099008066819752099),(884,212945635287622766310694371332),(885,1098981675319533731),(886,756693254527254568),(887,134153573138579),(888,8523265057398015049862),(889,842273746169528467),(890,3252569),(891,1387141674270367780),(893,15369347241),(894,65893984296366659362726035),(897,3547445),(898,1441240395807178812),(900,3449143),(902,3547447),(903,2580789),(904,2251609940124814520603068091187230),(906,3547451),(907,89070240825423),(912,3547457),(913,774708206148550700),(914,14020097521897922068509),(915,3144083010451462239192467322085426),(916,33551602663466231138893870),(917,14610298737421724516418),(918,11806488200064876781609),(919,15053020595190753755202),(921,16376168595),(922,756693807639068712),(924,1144003375592931454),(926,1026909785281298532),(927,19949231608212170163142660),(929,1720497661725876286),(930,1035916984536039526),(933,3514721),(934,963859390498111574),(936,3449189),(937,118209782218888),(938,71939609518613187676946601),(939,1013431976714305681),(940,810737003167514676),(941,864780198695960640),(944,3481957),(945,123709756498079),(946,819744202422255670),(947,14093884498192760496190),(948,1387144423317872676),(949,36890519250726862565056394988616843398),(950,9408875411621857796230),(952,995382389537726610),(953,1396149973036736534),(957,11363757328498919055396),(958,120959433859220),(963,1711436585126092860),(965,16845930644),(967,6715430087282637553718),(969,980563363679057017564230549533),(971,1099008066819793059),(973,7785381785850579492998),(975,983017480915942727563134345222),(976,842257802781163667),(977,118209446625427),(983,15369732306),(987,38388006913679454955257901),(994,37782916774043986845630496),(996,67402300479527328521109564),(998,170427993702407),(1003,105563585749045),(1011,96767761850508),(1013,11437229051169768382483),(1025,986391134744920196),(1027,1053962173263740972),(1038,1148520721598988442),(1040,1053962173263806516),(1050,75566940555442764048277682),(1052,945860547475350475113950068775),(1061,99517815881786),(1063,109413689352324),(1071,8449424029661579591720),(1073,1053962173263904832),(1080,139653010866302),(1082,1053967671761666148),(1084,2287666511357753344020),(1086,9039760383413524512922),(1088,115763650185046007871414332),(1089,314474552636884616840235819040),(1090,15839568098),(1092,7121298999746791547040),(1096,116009349464196),(1099,128657491853436),(1101,5152276789468475225108085965226110),(1118,134155788320978),(1119,1031449122392031364),(1120,1040432131049070728),(1121,127008962699430),(1122,1108003718115508390),(1123,584365431650461100515561529484),(1124,193133457167108237248782532614),(1125,3416373),(1126,10738647173),(1127,1711436585125773371),(1128,3449141),(1129,842273746974933139),(1130,2150158270771006118228631549427716),(1131,1387141674270367764),(1132,1026915284316102803),(1133,3383607),(1134,2629943),(1135,75566940623001157109244051),(1136,3416445),(1137,3121473),(1138,9408852908468268949664),(1139,1715907196317302816),(1140,123706736386182),(1141,11363757329598632009764),(1142,3121461),(1143,1099002018230870173),(1144,11342758033),(1146,125909249466541),(1147,106114214838436),(1148,1013416030708703366),(1149,15235514516),(1150,11363649245956354228269),(1151,11363757354887399489581),(1152,140752589668497),(1153,11363464594523139973161),(1154,1711489362825150524),(1155,9076622340864248823952),(1156,846776247694688413),(1157,1153027620230996127),(1158,1860053722890649650),(1159,1387141124380270633),(1160,16376365203),(1161,119859250946199),(1162,135254830145734),(1163,3137857),(1164,4685896367176019271718),(1165,135254830145686),(1166,11437733514808555659314),(1167,115460939186890867376906362),(1168,125905692598408),(1170,3383679),(1171,134153036538003),(1172,135254360244374),(1173,3121505),(1174,15235317908),(1175,9003078586990123589780),(1176,8412553061708635938874),(1177,1445689568937787414),(1178,129207650459804),(1179,2150158270771006118235229424582662),(1180,14093884496543291498551),(1181,135806062133429),(1182,1004422574141300882),(1183,15101116552),(1184,1711436584052031539),(1185,1148541614802862225),(1186,10067533960),(1187,1153052360450777257),(1188,855784545857069206),(1190,71334187369106840803901597),(1191,1153052362329825449),(1192,869295345141883030),(1194,801725406134829203),(1195,127008023134391),(1196,1396149973036736550),(1197,140752589652128),(1198,16846127252),(1199,134155654103236),(1200,2629941),(1201,77380661420840771300737158),(1202,134155184332948),(1203,729663413110751364),(1204,584364524439556021484717080620),(1205,127008023134358),(1206,106114751643782),(1207,1148555359436677303),(1208,9408947490108965576873),(1209,118210252202167),(1210,761198506106421292),(1211,1622149),(1212,16376283269),(1213,1107986124989816982),(1214,15369781412),(1215,1711436584052023349),(1216,1925349),(1217,56523776100114064710279313),(1218,14020088513049668321325),(1219,14020097521898190503981),(1220,125359358795872),(1221,99517413531784),(1222,125359359328352),(1223,130855843790957),(1224,73751411787513495148585108),(1225,96218610188424),(1227,74355948493304303560294534),(1228,9076834030389176901734),(1229,1107991623756079254),(1230,96768365977736),(1231,1148524020670529670),(1232,3137917),(1233,810740296265998376),(1234,140752589529248),(1235,140203505017030),(1236,87971467542664),(1237,15369650309),(1238,1148553157460549782),(1239,15301836841),(1240,134156191047876),(1241,118211594469559),(1242,3121463),(1243,3137845),(1245,15369633990),(1246,127005875265686),(1247,9076838520244908998825),(1248,3121467),(1249,11806488200064943972400),(1250,1031427131153162388),(1251,1004422576154566802),(1252,1031440325292630150),(1253,12617949362),(1254,8782597818727640525625098340900870),(1255,869292046472691846),(1256,127008023019689),(1257,134153573392532),(1258,107764287570068),(1259,1711436585125814331),(1260,123708212748436),(1261,1396146124611698710),(1262,4685765761137155244052),(1263,1711498158918041660),(1264,9002853380617992962196),(1265,1153051812507025584),(1266,134155788238996),(1267,1144019866924589109),(1268,9445881518899301408958),(1269,1711436584387567645),(1270,11806479192865823391789),(1271,140203236540614),(1272,13960249513),(1273,11812544678),(1274,14765555869),(1275,8117414164280441471121),(1276,1720444885033271358),(1277,1148553160413692070),(1278,140204176105638),(1279,134705677983913),(1280,15302197372),(1281,56826413396899792099238028),(1282,1108016365720813783),(1283,8377244297794979301006968348926005),(1284,11812544676),(1285,38388006873147058308923428),(1286,96768365985937),(1287,140203236565190),(1289,87970863448087),(1290,1153061708178522287),(1291,9408947490108965511337),(1292,92919471177873),(1293,1891642144012861500),(1294,140753462198497),(1295,1148522920622030982),(1296,11363464595622852927529),(1297,1026913077574344741),(1298,869299743725060230),(1299,14832738502),(1300,11342708886),(1301,1108007019066613958),(1302,1720506462113882234),(1303,1076460377775333541),(1304,824246702672339080),(1305,118209782218900),(1306,135254830145683),(1308,9445881512850846253229),(1309,1153061707843240112),(1310,77380661362296176107815099),(1311,130857387704535),(1312,3813556047655863219273580453986451),(1313,11437445230550093045801),(1314,1711437685778513980),(1315,93698245035230814309597206),(1316,125907236135076),(1317,1153052361323290800),(1318,1153061708850094270),(1319,8670825501939333521581),(1320,11342708884),(1321,125357210992681),(1322,1130538759152394390),(1323,1144008871808311349),(1325,134155788370125),(1326,9224227824150619988131),(1327,97318390186118),(1328,140752589668572),(1329,1148524020133920928),(1330,1819515279467397166),(1331,2398355981899552628777),(1333,19647258416744840498020384),(1334,15369691284),(1335,75566940622992358264578211),(1336,609136019610515430833850171542),(1338,1391648023146627120),(1339,1053962173263708200),(1340,14093884496543291547707),(1341,846776247359012997),(1343,210015244730447),(1344,11806208974139200757801),(1345,619044377583409274917980520580),(1346,1098981675453816980),(1347,11806353092076257058845),(1348,130857387352227),(1349,1148547112696766647),(1350,1098981675453816996),(1351,9445881521099734106175),(1352,564532698138107373520033136656),(1353,1099008066954502308),(1354,170436516528135),(1355,819754649997312054),(1356,105565599014965),(1357,11806488200064943906857),(1358,33551713343930673396203569),(1359,56826413392396192471875724),(1360,1720506457818873950),(1361,9002826354621578190995),(1362,74357461319984127709348005),(1363,125906229502115),(1364,11806479192865823367209),(1365,1153027619627049120),(1366,38388006945204652346851364),(1367,567044848389500953803979399218),(1368,15369273492),(1369,14430027959),(1370,8449617691592382103648),(1371,115463853326540416083222566),(1372,15772475607),(1373,16846004372),(1374,1153061707440677024),(1375,15101100168),(1376,11437553318590417379350),(1377,9224227824150619857043),(1378,1062970472097415308),(1380,125906229428358),(1381,134155184005268),(1382,74357461333486679381688454),(1383,8671001134076987064454),(1384,6863004039872313966650),(1385,106389051217826614904102941),(1386,134154512679045),(1387,75566940623006105717063858),(1388,134155184300228),(1389,134155184300213),(1390,7896026206651404181640),(1391,38388006945207401595723808),(1392,983017480915942727563469889542),(1393,108313238093957),(1394,74357461126313398666051717),(1395,1387190602873348132),(1396,11364234806827852202037),(1397,815246651317002388),(1398,11806353092076122742801),(1399,3568263527607189239452275158109090302256349190),(1400,1148555360443310255),(1401,1711436584387829820),(1402,1153061709118496927),(1403,1711436585058664493),(1404,15503909047),(1405,1153027620096835741),(1406,108314781057088),(1407,8117513247870625562756),(1408,869290396399935622),(1409,135255702692006),(1410,123156577443936),(1411,419244659132234346855631746457575073382406),(1412,20771398466877200190775678618201882630),(1413,8523220013704287420550),(1414,14020097521898190544941),(1415,134152969429149),(1416,100616052662408),(1417,9371761233896812986494),(1418,125905893924997),(1419,9076838516396349849769),(1420,1148518522240229545),(1421,135252212596871),(1422,4686035998006323953693),(1424,77380661164111953040482438),(1425,9445881518900173562039),(1426,1720444885033402462),(1427,1107986125593821343),(1428,66497819940297229112336524),(1429,1878069771338743868),(1430,1108016365720379555),(1432,761196308023378065),(1433,14362312801),(1434,123616244075262640916799494),(1435,135805525598372),(1436,75566534542408513138040986),(1437,7896026201702930727048),(1439,1098977826827477125),(1440,69519950003884165076107400),(1441,1144036915731415198),(1442,75564874335441879278411949),(1443,15839568020),(1444,129757741613204),(1445,8744815141316914987162),(1446,129208119943341),(1447,66499000599488434212601996),(1448,130306759041148),(1449,6936818032266821402764),(1450,14020088505352818630716),(1451,9371972910221762240575),(1452,1148553160010948755),(1453,118209648074899),(1455,1099007517064446116),(1456,8670825501939333456026),(1457,1098981675722252436),(1458,103366643851412),(1459,1891581670873464892),(1461,140753461944496),(1462,7121289991997915218074),(1463,93096291067298094627856420),(1464,1396185707433091110),(1465,134154848673949),(1467,8486529193584326156325),(1468,15369732311),(1469,38388006945207401595723824),(1470,96768366002340),(1472,144294678971646624732516993322805295824902),(1473,14020097521898660306997),(1474,38388006945207401260097577),(1475,1067481769849749549),(1477,11806208975237772812317),(1478,118210252169394),(1479,1107986125593821331),(1480,1098978926540390548),(1481,134154513055925),(1482,134153036554421),(1483,869299194305052829),(1484,14020088505351476314141),(1485,103366241099909),(1486,7121298999746791547037),(1487,11363442076524667445268),(1488,11806208974139200823344),(1489,11806208973589176516653),(1490,11806488200064876847136),(1491,15369552041),(1492,128657692524572),(1493,15369732244),(1494,15101116612),(1495,134155184259205),(1496,8117360121085718478981),(1497,105563989123136),(1498,1035933474257084469),(1499,15504023725),(1500,1148549307223376006),(1502,14765236357),(1503,14765162629),(1504,1153061708178972880),(1505,75566940623002805772632227),(1506,1053968771273293926),(1507,8634058123378244501636),(1508,579421832369809290518511001762),(1509,1053965472738410592),(1510,1053962173935091798),(1511,9003065076192315654308),(1512,7010586999660775391376),(1513,9408947492308190380210),(1514,8486533697737938059366),(1515,5172633493308538213648956292317342),(1516,10537304209),(1517,11678236809),(1518,9408947490106079854736),(1519,115463853326514027334344751),(1520,9408947463717465170064),(1521,1108012515215204515),(1522,1148555909394112709),(1523,8523220013704958509190),(1524,1053968221718749341),(1525,95668317429894),(1526,7932883670949740839046),(1527,118207433302152),(1529,1108003718786670775),(1530,106114550341766),(1531,9408947493956786774206),(1532,1153061707842977937),(1533,1040435979809530006),(1534,761194658755936401),(1535,9002875902464957423680),(1536,619044377583422794514029518982),(1537,4685765761137155350569),(1538,89070979162236),(1539,619035913626977496358974627987),(1540,7748194942241065255946335701008450),(1541,918828891447042180),(1542,963859390498136150),(1543,1067476268599771232),(1544,119686534126683053747314694),(1545,11806208974138261184544),(1546,1012658528587207463445446500358),(1547,4237577169921246848400250581401117624841248774),(1548,11363487112521276825641),(1550,103366241132677),(1551,11806479210458210877469),(1553,1720444882952659003),(1554,6420228132309679784069),(1555,126452361027686),(1556,1008895387510153312),(1557,6899906535218853699734),(1558,53171067135856878937267547814341345286),(1559,8264956589474239889504),(1560,896305396356128904),(1561,11806208970289970487328),(1562,118209782374532),(1564,1220636),(1566,15369650324),(1567,125355600699432),(1568,1387199398966386741),(1569,12147925020),(1570,118209782366356),(1571,103366241058844),(1573,117659019255848),(1574,12148088992),(1575,824257694701199412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469152,get4 s2469152 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469152 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eae06980e30e71 0x109c2df89c90975 0x177429e89de8f87 0x22cc45b8c33084e) (w 0x166c2cc871d0eea 0x20ce1778c1911a2 0x35439c81f10af1 0x26ac21388bf0976)) (q (w 0x204c3dd88710942 0x21c2419c8ad1066 0x13f43ec80e1000a 0x166c45948bb89ea) (w 0x7b439c48339066 0x22fc25d857901aa 0x21c425089ab084e 0x2e0457748f38f76))) (q (q (w 0x1fda491c6c715ee 0xa12479c83311e6 0x216a142c8ff0b76 0x1c1c00788e112fe) (w 0x3c407f87730e72 0x6440708b730226 0x25e454383f10fb2 0x3fc39c400f8942)) (q (w 0x165445b869b12d6 0x25e43fb83a910b6 0xbbc14288130942 0x1bdc2b586689297) (w 0x1c6c4a9c8cb11c2 0xa14409894b001e 0xbbc456887100ce 0x23cc45988330fee)))) (q (q (q (w 0x1c1a007c8ad1176 0x1bc020483392a6 0x3940fb8429012a 0x28d426887390206) (w 0xd6c52e844904be 0xe9c1d4885b06ba 0x22da020c0670f76 0x1dcc078896b0b2a)) (q (w 0x204c419804100df 0x1874177828510e2 0x1fdc30d86170c2a 0x3c31a88b30b36) (w 0x1c6446d806e8083 0x9a4140444987e2 0xd6c06881310e72 0xe9c1d4885b06ba))) (q (q (w 0x12dc21084290892 0x1f6407088710a7a 0x22cc02084f509fa 0x187430b861b0c6a) (w 0x23ca007c8ad001e 0x128403740418c6a 0x3fc214873880df 0x22dc34d89d112d6)) (q (w 0x1bc1d4885b0b2a 0xa1441987f71026 0x128402088b30b36 0x248a037c2ef10e2) (w 0x23fc468871d0eea 0xea442d83971026 0x128445984490762 0x1f64438853d0082))))) (q (q (q (q (w 0x1bc27e84fb09ee 0x1ee44f382ef001e 0x22b445c8899110e 0x2cc437804d108a) (w 0x10625089e4801f 0x1fda026c63910e2 0x22cc438810b0b36 0x3c41680e7009a)) (q (w 0x37c575400f8166 0x1be57b8b80809b 0x1974098880306b9 0x103c2b6887a8167) (w 0xc0c391410b8826 0x35c0748734881f 0x11263de87db051a 0x263a3ddc9a10cc1))) (q (q (w 0x172c30348338ba2 0x3a406b841a90e3 0x35e14689c511ea 0x1b9a074c1c70039) (w 0x20e45b848bb83e6 0x1cd241cc8db124a 0x23ce3ed820103de 0x7d40f581fb0e45)) (q (w 0x190c4df48f391e6 0x217e0fe885e91eb 0x252e3f083950f79 0x2034026c1f50099) (w 0x10dc49f47d38fa6 0x65c16383f292a7 0x7ac13c43f386fe 0x158459f8a82931f)))) (q (q (q (w 0x24fa4cac6190c4e 0x88c47449b980ce 0x2d0457149bf8232 0x277e3208a049393) (w 0x28162ab8a0d0129 0x4ae083812b018d 0x2846603865b0031 0x2b0a51bc5050a1a)) (q (w 0x28dc0b14a598cba 0x11244f04a37825e 0x71410d44498fb6 0x2782539c34d14d3) (w 0x2a8c6064a7d8402 0x202410180d7154e 0x191446240d78f9e 0x10e021809a8407))) (q (q (w 0x2a5a04dc19707e9 0xac40e747cf85fa 0xac63218be2839f 0x2fda462c63f1359) (w 0x18dc45d49ad8c7a 0xfa602583e89177 0x2d6254bc1b71661 0x186c2564aa38c7a)) (q (w 0x28461cb8a10895b 0x1bca553c0650689 0xc2409546f381b2 0x266632289988257) (w 0x2f72563c625162d 0x2c6124ae38c86 0x28de1cb8a3695d7 0x120244dc28d1135)))))) (q (q (q (q (q (w 0x2c57244819636 0x91e005824695cb 0x1f0a520c3971481 0xe1c14247c38c6a) (w 0x24661dd8918850b 0x35a4cac6211329 0x187434940d78c6e 0x9f6044827c8d27)) (q (w 0x1ba491c3811245 0x190423a406f8702 0x2c5e3228bf288eb 0x120258fc63f17c1) (w 0x190c5664481860a 0x2b963218ae4959b 0x9f2349c2fd0d25 0xafc037427d88aa))) (q (q (w 0x2cbe08e814e80df 0xbdc3298a7316e1 0x5cc306833094e7 0x6c541417382de) (w 0x7d44f04b318022 0x2cf6097874493c3 0x29cc28e86e30ebd 0xabc33782a70b46)) (q (w 0x236c36d892516e2 0x7ec4c745a385ee 0x38c10383228dc7 0x143c2838a10931f) (w 0x15e072805694e7 0x12b25a0c9250551 0x1c0c5734acf959e 0x1742158abe95cf)))) (q (q (q (w 0x25cc47a8952957f 0xfc20a497380ce 0x2a4c2b982b116b3 0x2e2c22942b18ab2) (w 0x1cac57088d10e3a 0x13e433784650b3e 0x1de43c28b830cca 0x2a4e324837d139a)) (q (w 0x26a5aec0e5096d 0x10c45ae409b8592 0x10c60728bbe8593 0x26725aec1a71621) (w 0x74c5584b698aae 0x2d7a0e9c42712fa 0xe044414b5f8ab6 0x24943a184749107))) (q (q (w 0x11d632486f91196 0x2c723a1c9a11619 0xe542414b1d876a 0x10525bac2ff16e7) (w 0x2dfe25a8baf01b2 0x5a257fcbaf15fd 0x2dfc25c4b8181d6 0x2e263bf89f896ff)) (q (w 0x15ca5ddc65d0c65 0xe544844bbf8b92 0x16f42db872e9213 0x2bdc23285008b6f) (w 0x16da5eec6d1148a 0xbfc4844be189ee 0x119426f8a9c9213 0x1f6a54ec6d1148a))))) (q (q (q (q (w 0x2bfa3dec7bd073e 0x1d125f1c62d0ac2 0x2fc6407828d1422 0x1884313855d1801) (w 0x18d40fe85791562 0x183c2b64bf3884e 0x53608e814c8c1f 0x262a5fbc2fd1719)) (q (w 0x10d4411498b80ce 0x15ac3684c019052 0x1b44419866e980f 0x20ce32487790f0a) (w 0x259c12780fd137d 0x2d74013804f0aae 0x26fe55f8067127e 0x302255fc28d0e89))) (q (q (w 0x1c436c4b5d8a26 0x1b660b3816300ea 0x19ba59cc65b1671 0x95c15742a7854e) (w 0x192444a425785f6 0x23cc22442fb94fe 0x29fe2de86688893 0x24da2d6c5ad04d5)) (q (w 0x272606c8730f4a 0x13c449e4c1b8706 0x19f42948bb8927b 0x30325dcc6870cfe) (w 0x13c42984c0d9116 0x6459845318312 0xea44214c2188be 0x30de4738662984b)))) (q (q (q (w 0x203a61dc3d90679 0x31260ea81dd1492 0x10fa296c52d0cfd 0xbc4417443f80ca) (w 0x287c5dc4c5185de 0x238c3344bb98c7e 0x22bc31b882898a7 0x129c29584d098ab)) (q (w 0x59c053816298af 0xfc446e8772814f 0x238438c827491bb 0xe0438388db0d76) (w 0x78c37b42758c9e 0x316e0f6824898b3 0x31764bf88ed0dc9 0x307a5dfc42d177d))) (q (q (w 0x317e1d489eb11c6 0x12e2630c51b0a7d 0x2d3a5f4c4bb17d2 0x10dc5534b4f8a0e) (w 0xec415f89ec98c7 0x23be31c88ee857f 0x23c450f4c658942 0x6e45fa800e98cf)) (q (w 0x71c0e5833c98d3 0x2ee43158b188397 0xb9c53181bd11f2 0x1294251813e91f3) (w 0x298e32a8ad6827f 0x4ae046812b0829 0x16fc0f98207082d 0x14be2978a6e95af))))))) (q (q (q (q (q (q (w 0x3b4537c6391509 0x424631809498d7 0x105410589551632 0x14bc01f8b1b0256) (w 0xe7c287863f05fa 0x3b425d8c6b02b2 0x193c49841098c72 0xc8a095c6650cd2)) (q (w 0x18e407682fd0212 0x6c20a878a8213 0x64610801108be 0x141c287810914c6) (w 0x18e407682fd0c7e 0x1d142ca873c8213 0x4245e98be882b3 0x18fc17e80ed0c72))) (q (q (w 0x72c5ec8a1e8213 0x14be31f8b1b0397 0x14bc54180310235 0x3b4191863f1636) (w 0x18a42528c6b02b6 0x42631c82fd0212 0x14be3258af71019 0x18ca498c1f30831)) (q (w 0x12f625e8bd317ca 0x3b431c81cb0645 0x72e31f82fd1636 0x4240e585d30415) (w 0xc841cf863f1636 0xbf431c8323007e 0x129425e41cb81da 0x72c0f9856f16b2)))) (q (q (q (w 0x3b431c83230212 0x72e31f82fd1636 0x27d20f9c2071261 0x45a084c1090396) (w 0xcc4e441cb9676 0x154427a87c8840f 0x25c225ec49d0aa6 0xa1c1ae456f8c7e)) (q (w 0x11742e745d386c6 0x18ec4fd47c988aa 0xd34152866e9263 0x319c19e42a5877a) (w 0x183c18943bd8c7e 0x1de43ba87030ea2 0xc5a307c5bb130e 0xdfc1fa431785fa))) (q (q (w 0x97c5b649718332 0xa524e4c3971602 0xc4a4fdc263059e 0xdb617881e306da) (w 0xefc1a781770ce1 0x18741e28b4482ef 0x18fc61d43bf8c2e 0x1dbc603831294c7)) (q (w 0x7b44484a838df2 0x15642df87af0b0e 0x18cc1808afe9123 0x1caa58cc6410942) (w 0x15ac2da85b90f3e 0x2cee24d86049637 0x25a25a2c8ed11fd 0xc044c8496984e2))))) (q (q (q (q (w 0x7540f189749323 0x2db61c387b692eb 0x12d2591c5df1645 0x4400c84150832) (w 0x256222fc45f0036 0x7b420b4bd38422 0x2f960e98ba70b0e 0x2f1a5f4c93d06b1)) (q (w 0x30825e3c4290842 0x1e2c25d85090c62 0xc4a3c5cbc7096e 0x70c0044c0798a2) (w 0x2dc4157866f0176 0xa9401483bb000e 0xcbc0bc80f88013 0x26d44bf40f98666))) (q (q (w 0x48412a41799486 0x194c1a782af023e 0x10140db807c823f 0x185449d4121881a) (w 0x24ee1e78bf684ab 0x12a625480ff09a5 0x271a269cac711e9 0x14ac00749c789e2)) (q (w 0x152625384cd0a92 0x2acc4bd8c31022d 0x290e0338645020a 0x1d6a563c0670499) (w 0x5a40b18073025e 0xa3406e8397051a 0x16cc44240dd81ee 0x23443ba86d11863)))) (q (q (q (w 0x21bc435855915d2 0x8c285895b0d0e 0x2a62574c86d0a6e 0x166457440dd81ba) (w 0x8c06e859b10d2 0x2762574c50b0a6e 0x38402049d9884e 0x30ee31a84d910ca)) (q (w 0x166c4348ae910ce 0x10d44d3800e95d3 0x12ec2838bc70b02 0x219443484a10972) (w 0x14dc3ce84d91876 0x2ba440c80ed0c72 0x143c21089f48b03 0x1e2c2e38ace8f3b))) (q (q (w 0x12ec25b84a3094a 0x198a2e3c635084e 0x22123c5c66517c2 0x172c4d58427117e) (w 0x22842cd84a1115e 0x2b3e3f987b309b2 0x1dba574cc27116d 0x2d063248a451682)) (q (w 0x2f862e185c90021 0x309e32e865b1789 0xbc41b88aaf12f9 0xd4c52d8c2710ae) (w 0x2abe32386170c4e 0x195c4688b67116d 0x203c0ea8bc50ef6 0x1bec4be85b30b4e)))))) (q (q (q (q (q (w 0x2abc3f98627110a 0x11cc2b94b6785e2 0x189c52d8b669877 0x189c5df4b678c2e) (w 0x197432d8c270c2e 0x2f1a5b3cb6710ae 0x314622b84550f66 0x11cc580835702c9)) (q (w 0xb644a68a9f051e 0x143c0b34c6380ea 0x7dc3a280d9025e 0xa34613807518c6) (w 0x2ed440787d510ae 0xd941c3838906e2 0x318e55787f30f66 0x319e1cb89c902c9))) (q (q (w 0x18a430b8c510969 0x2e060398b8098a3 0x2e043a280d9146d 0x215c0da850b051a) (w 0xdc45da880f0faa 0x22d41b283870712 0xd3c4e08662946f 0x8040f787449383)) (q (w 0x31b61cf832518d7 0x27c11e86df14d1 0xcbc1a6816d053a 0x1c3438a8ba107e2) (w 0x1b7e1d482f70e42 0x23240ce84f900dd 0x8f404f816f0a7a 0x11945d083f1053a)))) (q (q (q (w 0x193c1b586630cca 0xea417b832f0662 0x8f423c80a2833b 0x1b7439880010436) (w 0x24dc62f8143028e 0x168409388d50da6 0x2fc27082a3038a 0x1b6c1a7834d02ea)) (q (w 0xcbc0ce87190e3e 0x11941d482f70662 0x1b7c3bc86630cca 0x1402000c64f06d6) (w 0x13842d0853d0286 0x1c641a7834d07e2 0x438388db0d76 0x1de4332866308ca))) (q (q (w 0xdac1d482f70dbe 0x21fc3d880a38c9e 0x2a7433741479126 0x20a20e2c64913f2) (w 0x2a6c58d87f31316 0x21fc3d8893708a6 0x64c0cb83831126 0x7c4373421b901e)) (q (w 0x18d416489110e8a 0x22bc325821a8547 0x1e1439082a30e06 0x16cc037880f038a) (w 0x199433184f508ca 0x224c43f87b109f2 0x7160c983830c92 0x1a0421e8503178d))))) (q (q (q (q (w 0x122c2608437092e 0x1d7c28e859d08a2 0x144c15086a50e8e 0x1dbc49289f90cde) (w 0x224c3d987b1038a 0x65c0c886491152 0x3c29b83eb0326 0x1fca0cbc66b07ce)) (q (w 0xc141a981c592e6 0xa862e582a28437 0x14ac4d685ed0cfd 0x18f42e285cd178a) (w 0x232458487c48547 0x6641c188af06a6 0x11143ea842709fa 0xecc1d8809705c6))) (q (q (w 0x40c420809517b6 0x1ecc3d88c57020a 0x9c431e889310fe 0xe9c4d685e309ba) (w 0x26b433f85f3116a 0x196431e83a70a56 0xc74071874488a3 0x3460688abe88f3)) (q (w 0x122e0cc837b07e9 0x17ce59f81eb0e89 0x5c07e8a71067d 0x19ac007468185fa) (w 0x1b9e1a987f28dbb 0xbf419180b517aa 0x279238fc0e70c72 0x18dc18b86810c46)))) (q (q (q (w 0x1b9a18bc71f01a6 0x311218bc317016a 0x166c3f9468181ce 0x2f5410c84788dcf) (w 0xc3c4578c55124e 0xd245cd87448e3f 0xd2638f89270dce 0x192442b83c9116d)) (q (w 0x18e41a4471f8c9e 0x31ac37584788693 0x261a23cc5eb0c72 0xeec2cd85a30ede) (w 0x17dc20547318c9e 0x1a342a8849d133e 0x10e41fb86068bef 0x1a2431e89150cfe))) (q (q (w 0x13a42728731116e 0x11b45e385cf115e 0x12e425d8935084e 0x228431c80e70942) (w 0xc5c42087b309b2 0x203c1c6885706ca 0x22d41cd85370732 0x125c4dd45cf8692)) (q (w 0x210439888af0e8f 0xe3442b8365062e 0xd241cc880f116a 0x130421b85cf1152) (w 0x292c01a811a8e63 0x267c33c8bdb0fce 0x14a44b6840b07a2 0x1a340dd86c90bee)))))))) (q (q (q (q (q (q (q (w 0xe6c3d98731116e 0x173c45483490732 0x17de29285f6806b 0x19bc12c81230e21) (w 0x5dc15286d513f2 0x193c36d8925055e 0x5de27a8ada8247 0x1dbc4c3866518aa)) (q (w 0x17dc45b83bb0246 0x22a40dd80351142 0xd9418787b30b9e 0xe64407839b0faa) (w 0x193c18b884105ee 0xd241c68857116a 0x9663298938806b 0xd2632684f70cc1))) (q (q (w 0x13de2cd89b90fe5 0x22d22e7c0e7168d 0xc5c4208857028e 0x22ba2fbc03510d6) (w 0x1f142d985bb0b9e 0xd443584fd0332 0x173c5b987d48b9f 0x11e22e7c5f705fe)) (q (w 0x173c40784798726 0x11e42fb45cf8bee 0x131607f84c488f3 0x17cc26c8b5b1141) (w 0x1fcc31c80e70646 0x173c23c880f0586 0xd443585f705fe 0xe0c24187d488f3)))) (q (q (q (w 0xd4435847906ca 0x10da23cc5f705fe 0x39c033822917de 0x1ecc5f988af09ee) (w 0x11e445485f705fe 0x1fcc5a383528b9f 0x1b262d985f38b9e 0x10dc2f985711759)) (q (w 0x11e44548bd51546 0x21043648b7b116e 0x203c1618383062e 0x21ac1a985f7138a) (w 0xd62e787f3006a 0x173c3f98ab106a5 0x26a201ac0e7006a 0xdc2388079014a))) (q (q (w 0x5a425b8c6d030a 0x142c48484a502c6 0xc5c477863918ca 0x17dc1ca80df05fe) (w 0x22a401a87d5035e 0x2f1201ac8b508f2 0x297c14b85cd0b8a 0x3843d98b4f16a6)) (q (w 0x97405940a5872e 0x1cc038807517e2 0x2ce40783970f66 0x13640fb80d11141) (w 0x203c05980a5159e 0xd2427d8922814b 0xafc17785bb050a 0x18d44978b468167))))) (q (q (q (q (w 0x228425080b3115e 0xc4c468877509b2 0x224c43f87b103aa 0x34601a882905de) (w 0x22bc62c88ed0165 0x38405280d11562 0x20a4449887f0f62 0x2960a38857006a)) (q (w 0x111425b848f0a21 0x92c29982930072 0x1fcc4648067012e 0x224c3d88b4706a6) (w 0xe640782bd0a6e 0x98434b814d06c5 0xc543a287010616 0x20a406480e501aa))) (q (q (w 0x2cbc3d140b3806a 0x1c043a28697061a 0xc4c0fb81e90132 0xd4c0ea87f31192) (w 0x11440598b470072 0xbbc194880f0546 0xe9c27e88570cb2 0x66426c88a10762)) (q (w 0x20a445a81470faa 0xe63d88893006a 0x1de40e987031881 0xb1c14282cb115e) (w 0x66454380391866 0x2943ea848b09fa 0x21fc3d987b1116a 0x20a436382ef1126)))) (q (q (q (w 0x1b7201cc8b7006a 0x1ba2052c3e70a6e 0xcbc19983b30176 0xb74033824b0422) (w 0x31640ed87f3101e 0x75455888af16ee 0x1bdc26c80c90052 0x1c6c46d88cb11ae)) (q (w 0xbbc05280390e32 0xd4414887f0f62 0x18d42138b6e8073 0x166c40788af03ba) (w 0x12844cc87f3159e 0x1c6c46584d91142 0xe442080351052 0x12ec07087d4814b))) (q (q (w 0xb0c31a842712e2 0x2b3c2cd880f115e 0x228425089990fe6 0x29401c884109b2) (w 0xd45da88288073 0x46201cc03907ce 0x1ecc36b80fd17ea 0x3c44a240a580ce)) (q (w 0x29442080b38666 0x20a418986f911b6 0x1d1412881d5006a 0x93c1088b15133a) (w 0xe443582e700ce 0xf0c5fa840a814b 0xbc442088570dae 0x1ecc03380a505de)))))) (q (q (q (q (q (w 0x21ac17380351052 0x7545b740a58072 0x1c0c31a84270942 0x13643bc81d31142) (w 0x22dc32484fd0cca 0x1ecc0528689116a 0xd4414803910d6 0xd46248828814b)) (q (w 0x234450d857281a3 0x324072831b117e 0x128c288414d8c6a 0x12ec25b85c90547) (w 0x22d427e814d168e 0x14dc01a88290f66 0x109c06886350282 0x29645780a50fe6))) (q (q (w 0x18d426c80411141 0x2943ea88af01c2 0x97c0aa82948083 0x57a052cb011392) (w 0x8143a2812f01b2 0xb84052828d052e 0xc5e3d9886b0b96 0x1f43a28c271585)) (q (w 0xc5c038807300ea 0x1f544078857051a 0x1ecc1c4838706e2 0xe443580351052) (w 0x316a18bc8b506ca 0xf0c5cb4349843e 0xc5c02043958722 0xdc1074041915e)))) (q (q (q (w 0x2c4404a428b8516 0x2fd4201828b0fce 0x19c128899d0dae 0xb9c0208565006a) (w 0xa2e3d9803910d6 0x18447883390231 0xf3c51283cb18d2 0xe443587b30516)) (q (w 0xf1c06c8a408517 0x4bc56189c9078a 0x318c1b2886b0f66 0xe243ea837110ae) (w 0xd44148387101e 0x2c042838b80862f 0x17342e28a9f178a 0x1d144b481f700e6))) (q (q (w 0x1f54407828d062e 0xdc41c4838710ae 0xd441487b306ca 0xc5e01c886b116a) (w 0x17342e285071789 0x58a19cc9691702 0x1d1409780d914e6 0x2f1219cc28d0672)) (q (w 0x27242e685c50262 0xb9c3d98339014a 0xeec2d140a590d6 0x282c03389748673) (w 0x22d4177804109fa 0xe44358689116e 0xa2c42080351052 0x2943ea4451862e))))) (q (q (q (q (w 0xce442b8451071e 0xc5c3db880f1506 0x1a2445a88b70c92 0x8dc020803910d6) (w 0x20a4145884105de 0x75450440a5806a 0x1de43818313062f 0x482228c0351052)) (q (w 0x11444f58857071e 0x1ecc27e8285101e 0xe443582e70082 0xd441480a505de) (w 0x203a238c28b1082 0x102c1ce871f130a 0x1040d68afb08a2 0xbbc01c886b05ce))) (q (q (w 0x210401a8829014a 0x22d423887d50516 0x20a41b888b48517 0x215a228c28b006a) (w 0xd9417384510242 0xe443580a50516 0xdc418940398f66 0x2e0459e40a585e2)) (q (w 0x1b9a145c28d02c6 0x1f201cc0410072 0x106206840705be 0xa2a16fc1531391) (w 0x6b4528428b872e 0x11c621b874688a3 0x285223cc2b9090d 0x1a44196448785a2)))) (q (q (q (w 0x125c53085510a06 0x123e01c88a90f66 0x97c37e877106b1 0x152c47481a70a06) (w 0x1ecc24784970aa2 0x2fa2299c0391152 0x168e5e286fd04c6 0x1d8c278835f0129)) (q (w 0xe445487b30b46 0xe424b88a886bf 0x25415c86048b9f 0x2ba425e42b98f66) (w 0x140c5e28a39116e 0x297c15c81b90aa6 0x22d43d983a7031e 0xf9c01a8829176a))) (q (q (w 0x154a15cc0391152 0x168c1af85030372 0x22a429985cf0572 0x2ebc40142b98072) (w 0x13c4276835d0c3a 0x150c61387b30b46 0xd7e15c80391152 0x65e1f8819707dd)) (q (w 0x22dc4fc87850e42 0x144c1af83a70cee 0x20a43ea83e7176a 0xd7e15c88b5006a) (w 0x22d41f38bb5032d 0x114a0cbc0351052 0x1b442cf84ff1636 0x238433784f9148a))))))) (q (q (q (q (q (q (w 0x1c6438d89251196 0x1ec445b8649032e 0xf9c5da889310fe 0x14ce45a80351052) (w 0x9c401c88a90d0e 0x1a1c4544543874e 0x1d5c04a45a38072 0x23a45e281370a06)) (q (w 0xc142eb8a4f06ba 0x22dc29983b51082 0xae41af85430b46 0xe445487b3184e) (w 0x1d1209bc2710faa 0xae631a82c91222 0x1fca164c0e5085d 0x23a404a811300c2))) (q (q (w 0xd7412f80c506a6 0x35407d830d06b6 0x297415c82c90e8a 0x22a43d9850918a2) (w 0x124c47242c98072 0x28721afc25d0372 0x150c1af84790b9a 0x4dc22b82c90a12)) (q (w 0x1f5401c88a90f66 0xae43cb87f2826f 0x2a4c27a85b30c6a 0x2c3452286d1115e) (w 0x1ec40cb871b11c2 0xf9c5da889310fe 0x65e01a8829116a 0xe445481b91285)))) (q (q (q (w 0x176c2e185fe8593 0x1fcc457868705d2 0xe44548a67050a 0xd7e01a8829116a) (w 0x13d42848503178a 0x97442082ef0592 0xe9c0cb88b707b2 0x20a401c88a90f66)) (q (w 0x26044574197806a 0x2f1427a82ef050a 0xe445485090a06 0xb2645a80351052) (w 0x234c10d85870e89 0x29143bc89cd0fe6 0x21fc3d88a8b116e 0x2ed401c88a91126))) (q (q (w 0x22d401a882907ce 0x99c13485af11d2 0xb24420830506b6 0x14242818c27178a) (w 0xe445487b309ea 0x86c4544267832e 0x17e42ba421b8072 0x24f4474854f0a9a)) (q (w 0x1574132c1c904ca 0xae41ad835d1222 0xc1410d8b670c6a 0xf9c5da88b50f66) (w 0x99c0cb80391152 0x20a43ea8137101e 0x9941ae421b806a 0x2444185855d06b6))))) (q (q (q (q (w 0x1ecc5b386350572 0x22a41f38bb5116a 0xd441481970072 0x1f5409b880f04ce) (w 0x1a1c061843684cb 0x1edc45b84f70cb2 0x21041778265115e 0x22d401c88a90436)) (q (w 0xf9c01a8829176a 0x1f5409b880f032e 0x6e44d28c20826f 0xc145dc8a8b13d2) (w 0x86e27a82a0832f 0x1ec44e68779148a 0xf9c5da889310fe 0x22d41a980351052))) (q (q (w 0x22dc31f819684cb 0x22a43d9863504ca 0xf9c09b83a50072 0x22d455787d506a6) (w 0x22da0cbc0351052 0x22a40cb868704ca 0x4dc1d287d50072 0xc140e283e7006a)) (q (w 0x1e4a0cbc0391152 0x1cdc37a86d30b72 0x13dc21b84c109b6 0x224c43f84f90c96) (w 0xf9c5da80391152 0x71645a80351052 0x10dc39d84c109b5 0x32c0ed84f70d46)))) (q (q (q (w 0x1c0c46b86f7019a 0x21fc3d881c50ef2 0xf9c5da80391152 0x20d20e2c0351052) (w 0x2cdc2ba85030c5e 0x18d452482a1095a 0x22bc0fc85cb16ce 0x22d401c88a9038a)) (q (w 0xd441483e7176a 0x30c23841c58fe6 0x2abc13288b70d0e 0xe445481c506a6) (w 0x210401a8829116a 0x4dc1d287d5032e 0x2f12061c3e7006a 0x28e433c85211496))) (q (q (w 0x297c24e89011286 0xe445481b90f66 0x9940c788b704ba 0x1ecc2a181c5091e) (w 0xf9c01a83a50faa 0x12f20cbc1370186 0x23a404a86490a86 0xf641ea83d7116e)) (q (w 0x30c1d381971082 0x1ecc3ea8137074a 0xf9c5da80391152 0x30e01a8829116a) (w 0x30c0d7850b12b5 0x4de01c88a90d0e 0xe445480e113b1 0x78c30741978186)))))) (q (q (q (q (q (w 0x203c0cb88af038b 0x38425b828b083a 0x6bc09b88b70a16 0x2ed401c88a90186) (w 0xd441488b507ce 0x22bc4df88408187 0x300c3db81470fe6 0xf9c5da80391152)) (q (w 0x30c42b82f1116a 0xd7a09bc0351052 0x13d45e285db151e 0x6e44a189a5157a) (w 0x18fc5b386871772 0x22a43d981471082 0xbc41f38bb50072 0x30c42b80351052))) (q (q (w 0x4de09b88b7116a 0x4dc45786ad06d9 0xd441483e7176a 0x22d406188570c9e) (w 0x21045218952826f 0x215c3738067028e 0xe445488b50186 0x4dc10d880e828f)) (q (w 0x171a0cbc147115e 0x1c0c3b481d5166e 0x25fc62e87790192 0xe445487b3032e) (w 0xd441480c310ae 0x4dc40785cb116a 0x20a2061c147115e 0xe44548035146e)))) (q (q (q (w 0x289429a8900826f 0x1ecc47c83cd1332 0x6ec34682e70816 0x30c43580391152) (w 0x51c46b8840828f 0x1c7c33287790e06 0x4dc0dd82e70816 0x1a3401a8829116a)) (q (w 0x140c27a80c310d6 0x5320cbc0391152 0x1fcc2cd88af01a2 0x1ecc06484b1032e) (w 0xd441488b5026e 0x170c5a340d189ea 0x140c5e2859b115e 0x21ac0dd868d134a))) (q (q (w 0x34401c88a90186 0x19944da8772832f 0x21041d3871f01e2 0xb9c0a3840b022a) (w 0x140c06881970fe6 0x22d409b81bb09ea 0x22a434680351052 0x256c061886b0072)) (q (w 0x30c43581bb0d1a 0x24fa01ac0391152 0x56201cc04f0092 0x18f424284e516f2) (w 0x128449484cf12d6 0xe400e84d90f4e 0x54005804b0026 0xd2005c08d009e))))) (q (q (q (q (w 0x15fc21b40139182 0xe62ac8034802b 0xd2024c55f0069 0x162401a404b8bbe) (w 0x2362c78034809f 0xd2061c58b0069 0x15fc11a40d18b1a 0x51e2bf8232826f)) (q (w 0x1db20acc6430069 0x190401a41978afe 0x8ce31d80348437 0xd2113c2270069) (w 0x179c01a42358ac2 0x9962ec803484bb 0xd2133c5e50069 0x10d401a42698bc2))) (q (q (w 0x8b611680348517 0xd2110c2210069 0x89401a42a18b0a 0x8be1178034844b) (w 0xd2115c22b0069 0x230c01a42b992d6 0xd4e24f80348593 0xd21afc5bf0069)) (q (w 0x27bc01a442f93fa 0x10de51d8034886b 0xd2238c7550069 0x269c01a447993fe) (w 0x124e5448034891f 0xd2211c4230069 0x283c01a449d8b22 0x12b657a8034893f)))) (q (q (q (w 0xd225ecb030069 0x2c2c01a44cf9572 0x14ce51f803489ef 0xd22a1c9630069) (w 0x247c01a455992ae 0x158634d80348abf 0xd22c2cb4d0069 0x2b3401a4589976e)) (q (w 0x163657280348b17 0xd22c7c9d10069 0x145c01a459192de 0x168e5e080348a2f) (w 0xd22d7c5dd0069 0x2fec01a45bf8de2 0x173e5f380348b8f 0xd22ebcbf90069))) (q (q (w 0x2b8c01a405980b2 0x17764de80348bb3 0xd22efcaf90069 0xd0c01a45e1954a) (w 0x15ee2bd80348687 0xd22f2c7c30069 0x265401a45e791ea 0x17de59680348be7)) (q (w 0xd2158c2b10069 0x11d401a45f993be 0x183e353803488eb 0xd231dcbe30069) (w 0x15fc10346419072 0x15fe4988034840f 0xd22b7c56f0069 0x134c01a464395ae))))))))) (q (q (q (q (q (q (q (q (w 0x1a5e58c803489a7 0xd234dca170069 0x224401a46a79646 0x1ab61c488d6806b) (w 0x25221fc49b087d 0x97c1ab835504fa 0x273c2128297118e 0x11cc039812d02ae)) (q (w 0x9f6005839708d2 0xd5e61a81051199 0x25208fc373023d 0x2c0cb40958016) (w 0xdce00588be832f 0x1b3a03ec00b00f9 0x2c02946c98016 0x1b3e005896c80a7))) (q (q (w 0x265a36ac00b14bd 0x2c2be46d78016 0x1b76005899e8afb 0x1a42373c00b143d) (w 0x2c51246918016 0xb3e00582ce8dd3 0x116a20cc00b0831 0x2c4b3445b8016)) (q (w 0x116600584588de3 0x105220dc00b0835 0x2c4e744158016 0x1c7e00588028e23) (w 0x155a03bc00b00ed 0x2c24e45578016 0x1cc60058b00893b 0x150a27bc00b09ed)))) (q (q (q (w 0x2c32f45438016 0x1cde0058b208cbf 0x2b22172c00b05c9 0x2c03f473b8016) (w 0x162e005858a80ff 0x173a2dfc00b0b7d 0x2c5f645cf8016 0x1d1e0058bf48e8b)) (q (w 0x23a3aac00b0ed5 0x2c1db408f8016 0x179600585e4876f 0x17ca3abc00b0f35) (w 0x2c57f45f38016 0xac600582b08ec7 0x2da23b5c00b1409 0x2c0e9476d8016))) (q (q (w 0x18ee005863a83a7 0x2cc23b8c00b16fd 0x2c36c47938016 0x48600581208db3) (w 0x2d623cbc00b17c9 0x2c1de479b8016 0x1e8e0058bea877b 0x1a5a3d3c00b178d)) (q (w 0x2c4e446978016 0x7ce00581f28f63 0x27ea01ac00b0069 0x2c63447b38016) (w 0x1f560058c668f87 0x1020a6c00b0299 0x2c16f40418016 0x25404984028017))))) (q (q (q (q (w 0xa3409d409380fa 0x1c9209dc01704c2 0x28b419e42df8712 0x2523f3c22d0926) (w 0x89c56347f38202 0x203e04b80949007 0x1ba2414c1010675 0x20d6203840d05d6)) (q (w 0x20d420283cb0e8d 0x210603e835c9073 0x14b636e852d0129 0x263a42bc04b0cf5) (w 0xa2c254486b85fa 0x22460d286ce90ff 0x36c2f248399072 0xc0c00e46438c86))) (q (q (w 0x29ec40548938602 0x2286455836506ea 0xd941c584830fa1 0xdc446744839156) (w 0x9fc09687d49153 0x5a2167c2cf0e22 0xa340d883911852 0x22be3e8807d00e2)) (q (w 0x22d63e8828d1851 0x260c0fb82010419 0x29041a884eb003a 0x1c445788b502be) (w 0xf1c1e28391051a 0x22be3e8807d0362 0x13e439785b71731 0x27c0b786a5185a)))) (q (q (q (w 0xfbc1f882bf15ee 0x12c33e48b5870e 0x3245d548b78466 0xbbc47e88a7062a) (w 0x13d4455880b070e 0x23061738a08917f 0x240c3f7877b03aa 0x202c1c387071196)) (q (w 0x19a2461c2ef1156 0xe1c1f78277117e 0x1c1c465877b11c2 0x22ac461886705de) (w 0x9de46d87191016 0x1b4426f84650e51 0x27e43378af7148a 0x15fa45fc3870c92))) (q (q (w 0x22b44c688c38072 0x23444928775117e 0x288419382150df2 0x202c1c388770fde) (w 0x256410882ef1156 0x2bc42a1421584ee 0x22d443382e70d12 0x23fc468871d0eea)) (q (w 0x230c2bf88a70c4e 0x223443b87a90466 0x22fa2a1c2ef1156 0x19243ba8781054e) (w 0x75447b800e854f 0x22b415388d10ef6 0xbbc45588770a86 0xb9c4f942a78422)))))) (q (q (q (q (q (w 0x1dd445a88670a87 0x1ea447588d10e3a 0x854108888d10ee 0xbbc13b833112b2) (w 0x23da3bdc8ab1016 0x2ac245ac9590422 0x1c6c46583150192 0x2df2463c8ab070e)) (q (w 0x219c46383ef057a 0x229c3bd81d5116a 0x84410a82a70b2a 0xe1c13b833112b2) (w 0x85617788ab1016 0x3e213bc55d0835 0x1eba001c0550006 0x170c5e584a3120a))) (q (q (w 0x1dd44428a5b0b66 0x22ac1c38a2111a2 0x202c31a85990072 0xfd202ac237131a) (w 0xecc1d8806f182a 0x1a24397850110ce 0x22b42b688b708c6 0xa1432386090c9a)) (q (w 0x1ea457b86630f6e 0x1bfc3b0888d10ee 0x165446887750e3a 0x16ec0f182ef11fe) (w 0x229c4558387074e 0x23aa037c80b042a 0xb9c40588ab062e 0x1fbc10a83b510ce)))) (q (q (q (w 0x13d401a421580aa 0x85446887750cca 0x1bc45583870c92 0x85640580550fde) (w 0x13d40ea814d0975 0x129401a897d084e 0x17dc31a8587003a 0x854456804b0466)) (q (w 0x202c45583870072 0xd602a87ef00de 0x1bc425080d50975 0x2e9c0f681ff002a) (w 0x109c31a806703a6 0x1540ffc7ef03db 0x111201ac06f006a 0x134a02ac46d08d2))) (q (q (w 0x89c17388f10dd2 0x26242cc81fe80df 0xf3c52a859083ff 0x25e442742158c7e) (w 0x18fc19f861d0c62 0x10c2de8c16854f 0x1dd41208c131152 0xeac1d686ab0e3a)) (q (w 0x243c53386ff11a2 0xb0c0ee838705e2 0x20f4153849e8087 0x214c1ec81ff006a) (w 0x84410a88670086 0x1ea42c587ef1186 0x202c455888d10ee 0x10e0ff8035107a))))) (q (q (q (q (w 0x89c1a0862f0add 0x20f431f8043131a 0x173a021c1ff006a 0x126c222421580ce) (w 0x230c215822f012a 0x12c249801d00ba 0x8544c680fd0202 0x20f40ff80430202)) (q (w 0xe46184043806a 0x12ec1ca82a2854f 0x1b3c2138bab14b6 0x29431a80c910a6) (w 0x1bc3f781dd0636 0xa9c33187790e06 0x22ac32483870072 0x1bc4c642a38202))) (q (q (w 0x2c5400e42a38546 0xa9e58282e50692 0x4041518595114e 0x8241af42a381fa) (w 0x3c151830f0b16 0x344058043115a 0x166401a883d002e 0x1fbc03389448683)) (q (w 0x22b400782a30682 0x202c01a8043107a 0x1774466801c8693 0xa8c1a482a70b7e) (w 0x10c41e88ad001e 0x3a2153c80b006a 0xc6a074c1d3119a 0x14406482410d96)))) (q (q (q (w 0x1272028c119022a 0xd04074434985da 0xa9c1e6833b034a 0x3c40588ad0546) (w 0x3a601a883d0086 0x3a43f780671621 0x10c00782a7034a 0xc62074c035107a)) (q (w 0x1ba44298a970192 0x5642e387031336 0x26344c385950ef2 0x3c15180e9114e) (w 0xd441e8043115a 0xd640588ab070e 0x1d1c37482430221 0x2c1417e8951152e))) (q (q (w 0x209417e833f02b2 0xd441280e7006a 0xd407388248087 0x3a4031811081d3) (w 0x10c1e586e90e8e 0xd431c88248087 0x30bc55a898c834b 0xbf40d280e90646)) (q (w 0xd4412804301fa 0x16b422e8bd68087 0x22ec45340e984d6 0x209411b81470b2e) (w 0x30bc5064243806a 0x12c04a82430fde 0x1a142f685f50bc6 0x3a440e85310cfe))))))) (q (q (q (q (q (q (w 0xf645fb80fd0202 0xd44128659118a 0x1e8c08842438c7e 0x249c07e80d30742) (w 0x18dc4358063003a 0x1764117822d131a 0x10c01a882505fa 0x90e3f785990486)) (q (w 0x18dc43581fd0965 0x90c113821f1312 0xc82121c035104a 0x18e407381090742) (w 0x10c17e824314c6 0x10c0078035104a 0x19bc2de87288087 0x1b4457b84f90b32))) (q (q (w 0x1aec4708781054a 0x90e32487070e12 0x90c19385e51319 0x214c3e882f70776) (w 0x120c190838d0736 0x202c43b863901ce 0x1fbc00788ab115a 0xd44128043107a)) (q (w 0x19bc2e880c284d7 0x1b42151c9250b32 0x1dbc35184f90b6e 0xb2444e82a301e6) (w 0x2dc400383270426 0x2ad425f87d10486 0x38c45083bb131a 0xbfc4498853003e)))) (q (q (q (w 0x18bc17686250606 0x223443b87a904d6 0x22ac45686491016 0x10c41e87ef001e) (w 0x2dc2003c035104a 0xbfc42983bb0486 0x202c455887705da 0x22b41358035104a)) (q (w 0x844021883d0fde 0x96c55a4007800e 0x1a00fc39b097e 0x22ac00f87d10716) (w 0xd4412800f1016 0x18dc4c64007931a 0x1e01a8825000e 0x209400781fd1181))) (q (q (w 0x7e4c48007006a 0xbfc42983bb0245 0xe2c01a882505da 0x8a2079c80b1156) (w 0x7c10d80f310fe 0x13040bb86650ede 0x22b43248043107a 0xe2c0038035104a)) (q (w 0x7e0d2880b1156 0xe34136802108e1 0x5c1fc874707fa 0x8a408d8321126a) (w 0x39c1db86930972 0x50401a8825001e 0x1c033801f034a 0x20940fe89888043))))) (q (q (q (q (w 0x52c0e540f3806a 0x10c033802101e6 0x7c07381a5000e 0x114200fc035104a) (w 0x7c3e8800701be 0x1e01a8825001e 0x1f4443380230af9 0xdd41c5836f10a6)) (q (w 0x7e003880b1156 0x263401c86430869 0x209400387ef0b32 0xe341904021806a) (w 0x241425c40f385fe 0x23844558639076e 0xd44128021003e 0x155c52341238e0e))) (q (q (w 0x19c08b817f01e2 0x5de45586630c1a 0x21fc06280e906c5 0x94412783a7185e) (w 0x5fc0c8855707e2 0x196417f81170236 0x8cc000885300ce 0x5dc3bc87210b2a)) (q (w 0x223443b87a910ce 0x1c021883d1156 0xd44128021003e 0x242c04a401f8246) (w 0x93c2eb82250dba 0x1654033868905ce 0x1c010801f018b 0x18e41db84b8803f)))) (q (q (q (w 0x155c2fd84ac81d3 0x15e42ba8251040e 0x18ac180889300b6 0x18dc0fe83230c5e) (w 0x209401080070086 0x16ec00f4007806a 0x202c4558007114e 0x1e01a882501ce)) (q (w 0x1da200fc0391109 0xc245c740218e06 0x20f41198227006b 0x1c743ba819d0b2a) (w 0x29437c88d111b6 0x7441288a7001e 0x7a40fa81f703f2 0x223443b87a903aa))) (q (q (w 0x22ac42983e7000e 0x48e16e8a088087 0x10e0218177800e 0x2ca0d2c0fd1189) (w 0x236c033824f0422 0x20f417786f70df2 0x7a40fb801d034a 0xdf4021800703aa)) (q (w 0x5dc45583e7001e 0x2092007c00705ba 0x3e003800f1316 0x7605386c902c5) (w 0x5a40af84f50e4d 0x10e17883710c9e 0x236c36d89250011 0x25fc62e8a0b0ede)))))) (q (q (q (q (q (w 0x2617883710c9e 0x234414881d50149 0x2542d987130566 0x4740c389c1069e) (w 0x20f400484f502c6 0x1c436e86e9115a 0x9c443b87a90086 0x193c1d38007073a)) (q (w 0x10e17888ab06e2 0x1dd41a682531151 0x7a437c88d10db6 0x10c0648c290dca) (w 0x214c327837105e2 0x2e7441283a7115e 0xb644558023009a 0x3c433839d0282))) (q (q (w 0x165419c4023800e 0x2a0a021c64f1506 0x3c4453833111b6 0x1c0308a971242) (w 0x1f441c4800f10ce 0x1b8417788ab0046 0xf0c03e88ad107a 0x3c43383a70792)) (q (w 0x219c003838f1112 0x1bec453404d801e 0x2ce0038595014f 0x97c059826908e1) (w 0xb64090874707f6 0x3c4338007071e 0x2243b5404d809a 0x1ac430b83bf0126)))) (q (q (q (w 0x13441281f505fe 0x219c003838f05b2 0x1654607404d801e 0x7a41308291000e) (w 0xb641c7804d0ac2 0x136003800f10ce 0x3c433859500dd 0x2ce4c580068127)) (q (w 0x20f417b83770085 0x13442982370126 0x22b401187d11156 0x1c05380b3104a) (w 0x10e32b852c8047 0x2c4149826f0495 0x176c5e580430156 0x121c2ff8b3708ce))) (q (q (w 0x7e42e58a4910e2 0x1a24026800705b2 0x10e011800f10ce 0x13616c83990809) (w 0x219c02180c5114d 0x252007c023001e 0x2e82011c2db059a 0x3bc53e404386d6)) (q (w 0x109c1b940938c72 0x2ae1dd8640814f 0x1e0ff8589000d 0x2632059c4390975) (w 0x117a003c00f000e 0x1d5c3b8400f8946 0x29c44240c5851a 0x16640f687e882ef))))) (q (q (q (q (w 0x7e62ca888e834b 0xa2c04641a5834a 0x4438b41ff8436 0x1a103c01b0032) (w 0x1a2c00341b5836a 0x8a634680068427 0x1a0d9c1b3000d 0x142c00341af835e)) (q (w 0x94634380068487 0x1a129c48d000d 0x1424003425b8a1a 0x9b6292800684d7) (w 0x1a137c521000d 0x14a400342938a46 0xa9629380068547 0x1a153c541000d))) (q (q (w 0x125c00342cd8a8a 0xc6624c800685db 0x1a193c547000d 0x140c00341bb8376) (w 0xd0628280068673 0x1a1b1c51f000d 0x69c00341a98352 0x68e0d18006834f)) (q (w 0x1a0dec1bd000d 0x154c00341b98372 0xe562a5800686df 0x1a1d5c54f000d) (w 0x154400343ad8a9a 0xefe29b8484800f 0x6fa1e5c5370a21 0x14dc34741bf8a6e)))) (q (q (q (w 0xfe604587c287b3 0x2efa1fec37918b1 0x5c40b9445188aa 0x5ce1c381c482e3) (w 0x18120e2c1bb06dd 0x115604a86cf04d2 0xe541b78183037a 0x118e3d384ba88bf)) (q (w 0x11c614584a1091e 0x110c22084670021 0x121617686068907 0x86c243c28b0999) (w 0x1792246c4a1034a 0x9ac1ca448f81ce 0x1eec17d425384a6 0x187c2d988990c92))) (q (q (w 0xcb413286910bfa 0x1c27a8339040e 0x225412982ed072a 0x166424741f983f2) (w 0x26c419c8206892f 0x94c1768427072a 0x12d20fcc1f90c6a 0x296a129c4e509da)) (q (w 0x94c103826b12be 0x7e431a84271362 0xce4367832c8933 0x6ec08a836f031a) (w 0x1b7224fc2ed01ce 0x452259c40b00c6 0x1e9c21e44d38376 0xbb41b1828b099e)))))))) (q (q (q (q (q (q (w 0x181412280d086c7 0x2541498206848b 0x1084122826904ca 0x7e4553843d0886) (w 0x9ac1b7424585da 0x2541298183040e 0x1960fc80650876 0x13b4149876d0ec5)) (q (w 0x19422287a709ca 0xbb431c81f904d2 0x1e9c2224207848a 0x155c16a829300ca) (w 0x18e40fc82070c0a 0xbea032c24505da 0xa8c40288990e86 0xb9c2ab82dd10c2))) (q (q (w 0xbb403282650c0a 0x22542cd85950fd2 0x1960fc8499111e 0x22644c389a105f5) (w 0x201444a85570546 0x81e17382dd01ee 0x21341b2812110c1 0x238445486631706)) (q (w 0x16cc32482fb0efe 0x81c21b86071132 0x694176859b0fd2 0x223c0fc8065103e) (w 0x2202032c8950932 0x18e4073831f076e 0x2a420fcc2fb112a 0x7e43f4859b092e)))) (q (q (q (w 0x111c04280830102 0x13220fcc44f089a 0x4e444587a101e2 0x2ec438b87a703fe) (w 0x15842c284b711f6 0x20dc42680c9044e 0xbbc178831b05ba 0x15ac40287e90c22)) (q (w 0x223c586859b1506 0x29142d984f5003e 0x207c0d2837d1706 0x225423e847b03f2) (w 0x23843c28703124a 0xbec3c186b90efe 0x94444c413990c2 0x19411480650272))) (q (q (w 0x163c02c8a2e80cb 0x136460681ff0a66 0x111c04280830102 0xe4032844f089a) (w 0x16621381a506be 0x13d427e89f50f95 0x2c943bf88e10cc2 0x16cc02c88990c92)) (q (w 0x69401c84270ae6 0x19423e847f0c6a 0x40c5ed4059912a 0xa2c15c82b70882) (w 0x12840d281ff0a66 0x20c04084d9181a 0x113c2268447010a 0x9942fb413980ca))))) (q (q (q (q (w 0x129425184190f4e 0x1e9a0fcc4290c46 0xa2c26782079456 0x166c44742458436) (w 0x88438b405980b2 0x69410d81ff10fe 0x303421480590fd2 0x214041808109b2)) (q (w 0x194227844d088e 0x91431d40598272 0x81c1f440818c32 0x8d4024828b0572) (w 0x1643168621034a 0x289c06087928107 0x12414582b904a6 0x189c31081a5091a))) (q (q (w 0x18b425d84b50c5e 0x12602c80830c32 0x12444584d900c9 0x1c15186ce8093) (w 0x196176843c80b3 0xeb2041c4ed09dd 0x1c403e40858526 0x69641c88348273)) (q (w 0xcfa103c01b1791 0x5c10442538dd2 0x71c0a3400d801a 0x51e02486a0802f) (w 0x21a149c0490e55 0x12435b40878092 0xc7e02486a485f7 0x1b4a223c0490e5d)))) (q (q (q (w 0x124280444d8092 0x114e0248452889f 0xb2a093c049024d 0x12457742cb8092) (w 0x11f602485e888f7 0xd9a23fc0491821 0x12459a43678092 0x125e02489cc891b)) (q (w 0x248a24cc0491859 0x12446444ed8092 0x14060248b0689df 0x16da281c04917b9) (w 0x12408f45058092 0x60248000823f 0x1e2a284c0490dbd 0x1240ce450b8092))) (q (q (w 0x12602480a2833b 0x72a051c699028d 0x1a5a0e5c0051222 0x1284243450d8c76) (w 0x8cc42b44878436 0xce42e182808a23 0x133228fc26b110a 0x128410d828b06c6)) (q (w 0x9ac19c828086c7 0x14862138b791362 0x148e25183390f5d 0x162452d89b1040e) (w 0x18d4213848f06be 0x2d7c5e745258072 0x6a422a45278c6a 0xb2222ac229037a)))))) (q (q (q (q (q (w 0x22cc39c835f038e 0x21fc145859b12ee 0x136445285990436 0x296c00787ae8a53) (w 0x109c31a851f1362 0x14a42cd88b30072 0x147e0738114801f 0x2e32007c599001d)) (q (w 0xd5c294c0630dd2 0x14b608281bb0232 0x2142298c5990a49 0xe0c1b5882301ae) (w 0x180206bc38106fa 0x7243cd453784d2 0x196c2d88585001a 0x9945af89b10b86))) (q (q (w 0x4c400e400d8072 0x167c229401d8cba 0x13f450541c988ca 0x1e1c2b645418712) (w 0x1bfc46887610eea 0x155c30245458dee 0x181c33a86008a8f 0x153618c80068a97)) (q (w 0x23aa2a7c2ed0885 0x6f404a455183c6 0xa2c51545538352 0x50c22745618436) (w 0x119427085a10a7a 0x19941a6834f07e2 0x236c3bc86bb0e32 0xea400085090e0e)))) (q (q (q (w 0x50e17b864f06d6 0x114a1bbc37709f1 0x19942d084650b2a 0x1b6c470834d06ee) (w 0xbdc32787190e36 0x178c04a43778752 0x2a446c849088a7 0x101c1e986dd05ca)) (q (w 0x6b406f84bf0e6e 0x37e1ba88ce8153 0x1442248c2e70659 0x14145aa44bf84de) (w 0x6ce0d980948a7b 0xd0e2c580fd0685 0x51c16083b107dd 0xc6a2b9c6c715da))) (q (q (w 0x1cea016c02d0056 0x89c25e457583fa 0x161e11289928afb 0x2c4c2ab80d302fd) (w 0x34e0338ac7049e 0x46c2c5c3f90129 0x8843d5817f0b23 0x22cc2ca858701a6)) (q (w 0x241a069c0670aea 0x15d63a9810507f2 0x2aaa2d0c2ed0889 0x143c14045ad8452) (w 0x21bc2dbc7d50a0e 0x1ce421282808b7b 0x16f41a8812f0262 0x1cc41e38711071e))))) (q (q (q (q (w 0x21bc03e8071078a 0x17143d94351851a 0xbb420e89f08b7f 0x19a430484fd0ada) (w 0x23443b087750cc6 0xe242cd87f70dfe 0x211403384f68adb 0xc4c18d82ef0192)) (q (w 0x16542cd87f70ada 0x165410a456d8712 0x216c177884501f6 0x171e1c480a50626) (w 0x35407d85870b21 0x1214114886e8b23 0x164442d89eb0092 0x1ee40338013108a))) (q (q (w 0x1dd42ca82dd110e 0x204c2d985c711a2 0x15ea2c8c56d0b76 0xa2c45245c780ce) (w 0x10a42d0844109b2 0xb742e3405f80be 0xa8615086008b8f 0x175e0f185bb0ad9)) (q (w 0x7843fb81d50245 0x1ce22b6c8b90ada 0x16542c8805f0b8e 0x15b42b5800f0fee) (w 0x17e45c85d71026 0x15b617681af06dd 0x98c39c8a590501 0x253414b829100e6)))) (q (q (q (w 0x9f439c4291851a 0x4c4140828d025e 0xd6414185b684fb 0xf9c1a8827d071e) (w 0x1f417082908507 0xa0e1c782830d7a 0x9f41f3815d0b79 0x1d5409c815e8523)) (q (w 0xa0427384e50522 0x9f43d8828308e6 0x1fc1404139871e 0x1cc40aa813104be) (w 0xe3c44d87b102fa 0x2dc04a407f8272 0xbc14b825f08d6 0x4b439c803b084a))) (q (w 0xa3403a8165025e 0x1cc38f8840805f 0x197409887d500e2 0x1fc005802f0502) (w 0x2e1c78139059e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,767560607052231791949409345542),(1,6288235351586137685128165231558665),(2,134155184300180),(3,1153043564357484640),(4,2576175532481312576006844515188742),(5,76775423491052992694820990),(6,73753145997634154232348774),(7,17046683689),(8,128657491853445),(9,824255500174557286),(10,14362927207),(11,783718705347731559),(12,128657491853459),(13,128657491853475),(14,66499000599488435621961876),(15,15839567974),(16,1950094376739184676),(17,97318390276254),(18,1153061706299465897),(19,1031424931324518536),(22,1387146622408237061),(26,135252212498579),(28,15369789542),(32,9445602263834016719008),(33,11806479192865622122544),(36,37782695296021511952326662),(37,17114718310),(38,9445602264933125693609),(39,1108016365385072742),(40,396186149503405242578198904868),(41,9039746869864923635853),(42,14832738440),(43,10738606213),(44,77380661231668696297242720),(47,1143983581363085341),(50,13289160800),(55,106115154387046),(59,986391133604241540),(61,547232368000786668223638765713),(62,106115691405456),(64,1022435326135017574),(65,9076897086833958805682),(66,8117553795110544859232),(67,1823983139865886726),(70,1108009766435995750),(71,1108011415703576745),(73,102816485318789),(74,11678236816),(77,11806208974137992650769),(78,1277980),(81,163421989087109479419942584324),(82,1387177408666705956),(83,15369789572),(84,5192928276870756180496006402900125),(85,1022612829726130752307369304119),(86,1107986125593690260),(89,1098993771826700436),(90,12282405033),(97,1108016365384810598),(98,9003002004354438111389),(103,19948530528350729278636036),(104,130855172620390),(105,139650124816510),(107,8449572624804480557117),(110,66498004349191165414187061),(111,1711436585125765165),(116,120958427144340),(121,1098984424501321876),(123,105564659490869),(124,93702007797178551429808146),(125,12550660243),(132,140200014946461),(133,1603406818917769252),(134,963870386419851410),(143,3501389870579092290673567386909221339546042372),(144,1153027620096925872),(145,11611218084),(146,14020088501504192290861),(147,28683330126454147471867255597749883952221590355986),(149,114856365416451480232886332),(155,819750800901554279),(157,75565907353110007013286051),(159,116010960273563),(161,309517956813362631720034557958),(163,1783450743219552262),(165,134152566636691),(166,567035780855558017233789034532),(172,16577388646),(182,792376530320781445275872280607),(184,14094708658021261910047),(185,4686036000205548462125),(187,15839568004),(188,309516143055680310604768649257),(191,10671521928),(194,117659959255191),(203,1148524020670734439),(206,7708108024709140407901392850051078),(209,88521357631584),(210,140750441906359),(211,10805829728),(212,106113677910112),(215,10805813344),(217,783714856452989024),(218,106113677893728),(220,10805715040),(221,12953329760),(222,106113677795424),(223,7084274890716363227233),(226,1153042464846127200),(228,33551713334925124348428332),(229,1098999267572482184),(231,100067035119783),(232,81372987531287),(233,1876132),(243,2028404381750012634529708617285636),(246,15369314407),(249,1031440325292630162),(252,116011698561126),(255,124259243704422),(257,118209782366374),(259,70730204146705235658997925),(262,539798683283568282616250826892),(265,141304358510688),(266,100616656633958),(268,125906699329699),(269,16577650790),(272,92919941062758),(274,96218610196582),(275,100616656707686),(276,17248559200),(277,96218475946086),(278,100616522457190),(279,100617059360870),(280,819750800968704162),(281,17114783846),(282,15235047526),(284,130870831952070099880812585),(289,14832345184),(290,121510464888934),(291,860280448701612165),(296,17249067104),(297,9076667379610442449040),(298,16577429685),(299,94905362591999278646140963),(300,1720444882952609847),(301,121509793472608),(302,131407411535974),(306,16040943718),(307,140203773485158),(308,16040452198),(309,14832738400),(310,140202699579488),(311,140202699612256),(314,93998594453823910320685101),(315,125909316288644),(316,89070240825468),(320,1144042962843959422),(322,4612140932570844381229),(325,14430036070),(326,102815948365981),(329,1783483732595408962),(336,8707800060926620917862),(337,140202699120736),(338,122609976205408),(339,122610379268192),(340,1720444884831944751),(343,94905362591999278646181930),(344,73753182891128349166551142),(348,118211594076262),(351,11806479192865353621549),(354,742796666782169733297973993489),(356,125908511146086),(357,517249968874817763061610332816706338160646),(358,122610378874976),(367,14020097521897922011165),(369,11611119761),(370,106114751733918),(374,1712224),(381,1765436344710070278),(392,1148524020133937302),(395,11812544549),(396,14026940512),(398,103366241058964),(399,1841997538375368710),(403,141302076940384),(405,837725059920863261),(406,1153043015273152688),(412,14832853088),(413,104465886920854),(416,121510732996704),(417,1031424931324297318),(418,13288743048),(420,869295343060959283),(421,68915413338628502156542084),(425,118208641286246),(427,118209782374560),(428,855787295844155546),(431,15369273446),(433,14429241440),(435,7727912524777882931335927376871430),(436,837768498280669245),(438,1387164214527172653),(439,1153042464845856864),(441,125909316698244),(443,436943330524956808793286353093967424618525),(458,1153043565163184224),(469,1153043565162791008),(470,999920077515260000),(475,116010624819348),(478,1148518522240180390),(479,1144036915529629793),(485,995415378107793505),(492,141304291393633),(498,7084410011900531949695),(500,124809335029911),(502,3547421),(505,11806208975237772714001),(508,17046970513),(510,11363649248705267540013),(519,6678527593585029709868),(522,108312768168068),(523,109412279795844),(524,116009349562500),(525,124805442584708),(527,2804215866271046090756),(529,1099008066820087910),(534,128658230165701),(535,140204175573094),(536,1802373),(538,140202900766822),(539,1153061706299474022),(543,108864805871761),(547,1837526928123854914),(548,604171263131810597752248008732),(549,1026909232438181952),(550,1769972933713297474),(551,32040076413534073833144348),(552,1099006967308632269),(553,140203772854416),(554,936854836170506336),(556,120407396073604),(557,129203489095812),(559,9445723872019474071648),(561,1099006966570303636),(567,1099008615300833428),(568,9408938475762146771046),(570,765111928727205296960700866613),(571,92918800089221),(572,134701919838310),(573,435579043897361967101744708191226041860102),(574,7708078258234492957876059268947974),(575,14610114065644726231046),(576,9076640358012074377360),(577,1053962172860792965),(578,140753327489120),(579,14899929190),(581,11806353092075653038109),(582,15089873537195483340806),(583,15369412710),(584,9445728381117666959529),(585,130854165962854),(586,1153052360249286801),(587,1072094459851175063384188231686),(588,6490608777303409563919483784101894),(590,869295345343004774),(591,1153044113106837600),(596,135254360244371),(597,8080475632439965941907),(598,1153061709117907046),(601,9445881489758954455177),(603,14765555860),(606,135255702159462),(607,9445881521097921052768),(610,118209647894664),(615,15772344422),(617,106112939622496),(618,130307497607292),(619,102265856499770),(625,124826092304153396034289690),(630,4237577169921632248848063414657918930960883718),(631,14811038588914364519153670),(633,9224362949183414198299),(635,824251650474573926),(636,1711436583984922653),(640,51177326524515450954035860108170362886),(641,7707630123940087290869348183679004),(642,15053106174029839482925),(644,1072092950022066122254306435078),(645,1010273924621969205001953181741),(646,9224471036124563152998),(648,1153061709118423142),(650,14093884496543493054526),(651,1148536115432849510),(652,8043618173639388725384),(653,12913288357382577635358),(654,1648378493627318318),(655,12148015254),(656,9372044993662041440352),(657,15369724000),(658,125905356505184),(659,125909249769636),(660,968380035039117449),(662,118210453495904),(663,14020552411300689174588),(664,125905356455977),(665,130857052069990),(666,1144036915530088606),(667,1062963873081319526),(670,8276163990502249358653165312376877),(672,38388006895661207953637405),(673,12953395366),(674,309517654545023244365528997924),(675,1153052360450580638),(676,1108005919286411456),(677,1148547661311762608),(678,1153043561136136288),(679,13288669280),(680,11363757354887533731885),(681,106114550341728),(682,842273747377660054),(683,11879653534),(684,118211594346598),(687,115460754669907780031168614),(688,121510733471846),(691,117660227215418),(694,140752253591648),(695,1148542162075721830),(697,980545228758551465318555131910),(698,9372053993162567729288),(699,129757741613220),(701,6494033129600969670758),(702,1108014713231712358),(703,140202900504678),(704,864777446627999785),(706,129205167038566),(707,96218609942630),(708,15369347174),(709,139649654988958),(710,824251650608767078),(711,118210654707814),(713,11437481259347111985199),(720,13154451552),(721,1153061708178784358),(726,869294245495963744),(727,1099008066820014182),(735,71031513192351461794881676),(736,125356406538292),(743,824251651145662566),(745,75564874330933331513000077),(746,14093884496543895527471),(751,14429904998),(752,74357276726433804014887014),(754,125906229297254),(755,855784546461098086),(757,12617949331),(761,8375637058864567959654),(763,1108016361559580774),(764,130856783634534),(775,135255702421606),(777,1945622115810689074),(783,1153061708313116862),(797,1099003118413586534),(805,1711436585059000380),(815,628947897897728354711359340676),(832,118209782390962),(833,12282126472),(840,12819243169),(842,14499438098204019703812),(845,9408947487356763840614),(846,51509329287316113879214443337011478532),(847,1157550457016320096),(851,9445881518896750977126),(852,1391681010508718133),(853,3481897),(854,11363757329598631878676),(855,103366241058949),(857,3252489),(858,1153052362329661609),(860,3514711),(861,3416379),(863,3547437),(864,1153027620230996113),(866,3252503),(867,11806353092076122857503),(870,3350811),(871,12953460894),(872,1711437685778645052),(874,11879686302),(875,9076653868811560493200),(876,4462595634781988683334969405374588),(877,3383611),(881,815244452360765564),(883,140200551833744),(884,106115691372688),(885,1098981675319533731),(886,756693254527254568),(887,134153573138579),(888,89070240858244),(889,102816619405459),(890,3252569),(891,1387141674270367780),(894,65893984296366659362726035),(897,3547445),(898,1441240395807178812),(900,3449143),(902,3547447),(903,2580789),(904,106114751766686),(906,3547451),(911,120409074065540),(912,3547457),(913,774708206148550700),(914,14020097521897922068509),(918,11806488200064876781609),(921,16376168595),(922,756693807639068712),(924,1144003375592931454),(926,1026909785281298532),(927,19949231608212170163142660),(930,968369588738982036),(931,12953436321),(933,3514721),(934,963859390498111574),(936,3449189),(937,118209782218888),(940,810737003167514676),(941,864780198695960640),(945,1098999269451800738),(946,819744202422255670),(947,14093884498192760496190),(949,95668854358174),(950,92919672586376),(952,1098999269451645085),(953,1396149973036736534),(958,120959433859220),(967,6715430087282637553718),(969,619044377583661507287331520658),(971,125909249368210),(973,108312969625746),(974,1679517),(975,983017480915942727563134345222),(979,15705260229),(983,15369732306),(990,6973684503756694421532),(994,37782916774043986845630496),(996,130307430506668),(998,170427993702407),(999,99517815881782),(1001,8412530542059553390620),(1003,105563585749045),(1011,945860545704246891047264665702),(1013,11437229051169768382483),(1017,100616992120976),(1025,100616656683110),(1027,1053962173263740972),(1031,11678236689),(1040,1053962173263806516),(1044,104465886920863),(1049,130571663156617975836426300),(1061,99517815881786),(1063,109413689352324),(1071,1031423831544315944),(1073,1053962173263904832),(1082,1053967671761666148),(1084,2287666511357753344020),(1086,9039760383413524512922),(1087,135254359826534),(1088,115763650185046007871414332),(1089,38388006913682203868504096),(1090,15839568098),(1096,12953460897),(1099,128657491853436),(1101,628940037776913478527738871934),(1115,1153061709118160998),(1118,134155788320978),(1119,63478344428853673239700496770534850605),(1120,12953395364),(1121,140203101831270),(1122,140200283398294),(1125,3416373),(1128,3449141),(1129,842273746974933139),(1131,1387141674270367764),(1132,1026915284316102803),(1133,3383607),(1134,19647332235249081842401302),(1135,75566940623001157109244051),(1136,3416445),(1137,3121473),(1139,1715907196317302816),(1141,11363757329598632009764),(1142,3121461),(1144,11342758033),(1145,815242252061605928),(1149,15235514516),(1150,11363649245956354228269),(1153,11363464594523139973161),(1155,9076622340864248823952),(1157,1153027620230996127),(1158,1860053722890649650),(1160,16376365203),(1161,119859250946199),(1162,135254830145734),(1163,3137857),(1164,572008833682432038),(1165,135254830145686),(1166,11437733514808555659314),(1170,3383679),(1171,134153036538003),(1172,135254360244374),(1173,3121505),(1174,15235317908),(1177,1445689568937787414),(1181,1148536115432972469),(1184,1711436584052031539),(1187,1153052360450777257),(1188,855784545857069206),(1189,6973684503757633945628),(1191,1153052362329825449),(1194,801725406134829203),(1196,1396149973036736550),(1198,16846127252),(1200,2629941),(1202,134155184332948),(1208,11806353092075317469213),(1211,1622149),(1212,16376283269),(1213,1107986124989816982),(1214,15369781412),(1219,14020097521898190503981),(1221,12148121769),(1224,9002857884217620324500),(1229,1107991623756079254),(1230,96768365977736),(1232,3137917),(1233,810740296265998376),(1236,87971467542664),(1237,15369650309),(1238,1148548761561784510),(1239,15301836841),(1240,134156191047876),(1241,118211594469559),(1243,3137845),(1245,15369633990),(1249,11806488200064943972400),(1251,122608030015634),(1253,12617949362),(1257,134153573392532),(1258,107764287570068),(1259,1711436585125814331),(1261,1396146124611698710),(1262,4685765761137155244052),(1264,9002853380617993003156),(1265,1153051812507025584),(1267,1144019866924589109),(1269,1711436584387567645),(1270,11806479192865823391789),(1273,11812544678),(1274,14765555869),(1275,8117414164280441471121),(1276,1720444885033271358),(1280,15302197372),(1281,56826413396899792099238028),(1283,8377244297794979301006968348926005),(1284,11812544676),(1285,38388006873147058308923428),(1288,8043699253277296402579),(1289,87970863448087),(1292,92919471177873),(1296,11363464595622852927529),(1297,1026913077574344741),(1300,11342708886),(1301,1108007019066613958),(1304,824246702672339080),(1305,118209782218900),(1306,135254830145683),(1310,77380661362296176107815099),(1313,14429905065),(1314,1711437685778513980),(1315,93698245035230814309597206),(1318,1153061708850094270),(1320,11342708884),(1321,125357210992681),(1323,1144008871808311349),(1325,134155788370125),(1326,9224227824150619988131),(1330,1819515279467397166),(1331,2398355981899552628777),(1333,19647258416744840498020384),(1334,15369691284),(1335,103366375415956),(1338,1391648023146627120),(1339,1053962173263708200),(1340,14093884496543291547707),(1343,14020088496555383291949),(1344,11806208974139200757801),(1345,124524045456307010006327346),(1346,1098981675453816980),(1350,1098981675453816996),(1354,170436516528135),(1356,105565599014965),(1357,11806488200064943906857),(1359,56826413392396192471875724),(1360,1720506457818873950),(1363,13288939665),(1364,11806479192865823367209),(1365,1153027619627049120),(1366,38388006945204652346851364),(1369,14430027959),(1371,115463853326540416083222566),(1373,16846004372),(1376,11437553318590417379350),(1378,1062970472097415308),(1381,134155184005268),(1384,6863004039872313966650),(1385,106389051217826614904102941),(1386,134154512679045),(1388,134155184300228),(1389,134155184300213),(1390,7896026206651404181640),(1391,38388006945207401595723808),(1392,983017480915942727563469889542),(1395,1950140556294660132),(1397,783719254432333957),(1401,1711436584387829820),(1403,1711436585058664493),(1406,108314781057088),(1414,14020097521898190544941),(1415,134152969429149),(1416,100616052662408),(1419,118210453528759),(1422,4686035998006323896349),(1423,1148518522240180368),(1427,1107986125593821343),(1428,66497819940297229112336524),(1429,1878069771338743868),(1433,14362312801),(1436,8670816494189718904986),(1437,140753461706897),(1440,4686035996358868434991),(1441,1144036915731415198),(1442,14056981989648994025517),(1443,15839568020),(1444,129757741613204),(1445,8744815141316914987162),(1448,130306759041148),(1451,9371972910221762240575),(1454,7748432628240355637306558062886978),(1456,8670825501939333456026),(1457,1098981675722252436),(1458,103366643851412),(1461,140753461944496),(1462,4686036000204541804589),(1464,1396185707433091110),(1466,12550840477),(1468,15369732311),(1472,8117414164280642871429),(1473,14020097521898660306997),(1474,38388006945207401260097577),(1475,1067481769849749549),(1476,1873567272363868222),(1477,11806208975237772812317),(1478,118210252169394),(1480,1098978926540390548),(1481,134154513055925),(1482,134153036554421),(1484,14020088505351476314141),(1485,103366241099909),(1487,11363442076524667445268),(1488,11806208974139200823344),(1489,11806208973589176516653),(1490,11806488200064876847136),(1491,15369552041),(1492,128657692524572),(1493,15369732244),(1495,134155184259205),(1497,105563989123136),(1501,74357940935341590908985522),(1502,14765236357),(1505,75566940623002805772632227),(1510,1053962173935091798),(1512,7010586999660775391376),(1513,1396207697866973237),(1516,10537304209),(1517,11678236809),(1519,115463853326514027334344751),(1520,130307497607301),(1531,118210252169397),(1534,761194658755936401),(1535,9002875902464957423680),(1536,896315288739037236),(1537,4685765761137155350569),(1538,89070979162236),(1539,11364032118995359801380),(1540,7748194942241065255946335701008450),(1541,918828891447042180),(1545,11806208974138261184544),(1548,11363487112521276825641),(1549,85770296107069),(1550,103366241132677),(1551,11806479210458210877469),(1553,1720444882952659003),(1554,819723306264944699),(1557,6899906535218853699734),(1561,11806208970289970487328),(1562,118209782374532),(1563,37783433354935644885319712),(1564,1220636),(1565,9003042556544575709380),(1566,15369650324),(1567,125355600699432),(1569,12147925020),(1570,118209782366356),(1571,103366241058844),(1573,117659019255848),(1574,12148088992),(1575,824257694701199412),(1577,1445724207111176252),(1582,563000534916046868),(1583,4612122903329330618397),(1584,58493130969887786238063657035741003806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2469152 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284439c80730b7d 0xa34005845708ba 0x1d1c08d400b871e 0x216c00587d8805f) (w 0x2e1b8838914ae 0x102a03fc229129d 0x1f1a09cc2290376 0xbb42fe427d8b02)) (q (w 0xa46176836e8507 0xb3e11481b50486 0x13ba1a8c31900f9 0xfc414e8425813e) (w 0x1dcc4ac80f507de 0x234438e86f911b6 0x139e07889da88d7 0x88611a822103fd))) (q (q (w 0x15322c0c29d09dd 0x129420c454d8372 0x2e9c00a83428b23 0x2522dbc0671486) (w 0x16fe0dc85bd834e 0x47a2e3c26b0f5d 0x3943a6411f84ae 0x1ec1b7425781aa)) (q (w 0x175e1e6882880f7 0x176604a8015087d 0x177611187470231 0x404082879b0bb1) (w 0x88c10f85dd01fa 0x93a037c8c100de 0x19c03785d705ca 0x17661838b1e80df)))) (q (q (q (w 0x4ce09985550129 0x31c1eb8623067d 0xc242aa8133012a 0x1842ec874c818f) (w 0x95c23b413380b6 0x30ac3a644778e9a 0x3845fe8aeb012a 0x11da2ecc5550de6)) (q (w 0x18406381bf1856 0x17640378117022a 0x45403085bc818f 0x31e2aa80c7022e) (w 0x25403083f90231 0x95c4a4847787ae 0x31e4628555018e 0x173c2ca8027113d))) (q (q (w 0x31c0808257021e 0x19c2ca84f6804f 0x165458885ce818f 0x9c42889dd0322) (w 0x229406380670192 0x227a013c06f10ca 0x208a013c0270b6e 0x152a013c027016a)) (q (w 0x5404740c78ae2 0x9c31f80670686 0x15bc00a8440811f 0x43e03380270c5e) (w 0xef421f8015044d 0x43e013810f163e 0x255212bc6391721 0x1654113434381aa))))) (q (q (q (q (w 0x9321dec08f113e 0xef401a81330f36 0x43e08780270c7e 0x9c31f8b270429) (w 0x16540878307043e 0x9e521808f113e 0x23e03081b90231 0x28a2087c3f911a5)) (q (w 0x4ce03783e30302 0x8564bd863f08ee 0x61c04a810f07c5 0x18fc087c0d512aa) (w 0x8543ac8309006a 0x1a0a10ac24700de 0x19c3b643bd80ce 0x85404883bd0eb2))) (q (q (w 0x162c0884215848e 0x4cc02d80e507ae 0x85410f82230eb2 0xcdc111806f021e) (w 0x155c063410f842a 0x209c21f876b0936 0xf8426080150b2a 0x89c11180270dce)) (q (w 0x45a063c215021e 0x442087c05b01ca 0x2942099c06107f2 0x18fc0998bd102fa) (w 0xc2406a8955067e 0x31c4a4810f0eb2 0x43e174824e818f 0x93a099c4d9004d)))) (q (q (q (w 0x153a0bec2230aae 0xce409e421580ce 0x5f60be80948447 0x4cc0bf811b0372) (w 0x4040be424780ce 0x43a063c067018e 0x39406a8759043e 0x31e0638067048e)) (q (w 0x46c03d815d06dd 0x1ee0dc8061016e 0x18bc19d869b0fe5 0x89c0ac8b1f0dce) (w 0xcfc00b8158821f 0x60408a40178676 0x39c31c8323002e 0x576080809105fa))) (q (q (w 0x1fda056c2fd0159 0x179444f417d801e 0x16642bf418181ce 0x8a42a9840a8373) (w 0x1a417b811e848f 0xe6c054406980d6 0xad40c78bda80d7 0x213c5c682030aea)) (q (w 0x19142508ad509a2 0x2032054c1051566 0x47e2cd85990bca 0xae448a818d077d) (w 0x94445b42038516 0xcee2cd880c866f 0x39c05a811f0fb5 0x8d40ff411f8ff2)))))) (q (q (q (q (q (w 0x32462e43bd845a 0x12845bc84bb09ea 0xba400943e1884e 0x43e0338595021e) (w 0x5421484930e45 0x19bc10a85a10ba2 0xebc54189250ece 0x19c08786831026)) (q (w 0x47c178830f06d2 0x193c3ff80270982 0x16dc406410f8ffa 0x43e3ed8811021e) (w 0x56411388f10901 0x43e3ed810f0b2a 0x43c40685b70fb5 0xda61288436821f))) (q (q (w 0x43a1fcc659066d 0x2b840a3410f8b36 0x1c0c0b68a810136 0x1dbc3bc86db0e42) (w 0x1144403414785e2 0x10c44d883730946 0xdce31a84270f5e 0x10fe087880d09ea)) (q (w 0x12ec2e484a3100d 0x26c40ea814d168e 0x18d421f842703a6 0x47c07b810f101a) (w 0x1364404410f9022 0x10fe3678602823f 0x43a220c3071785 0x177c08f410f80de)))) (q (q (q (w 0xcec3ed85990a4a 0x1284101411f8fb6 0xcee11484848407 0x1b3a087c10f023d) (w 0x8a420384050352 0x6a62cc87da823f 0x1b0448584530bfd 0x65e344819705ce)) (q (w 0x1faa229c5130759 0x9a415d42f985f2 0xe461c8816888ef 0x103a240c61d1595) (w 0xe42bc440f8602 0x1574185863289ef 0x10a42108c0a8a97 0x153e07084b702c2))) (q (q (w 0x6142a784d90485 0x45408d810f1012 0x14ca0c2c1ad01c2 0x1c8c2cc856304ba) (w 0x19c02e8bdb0fb6 0x46c283850f100e 0x38408a80ff0206 0x271a12ec185035a)) (q (w 0x2f6426680790722 0x10a4210843b0c2a 0x46c25b854f000a 0x6b4070811501fe) (w 0x1e612e81850942 0x1f6a0c2cb750ff1 0x16542cc880d03da 0x2044400878d0092))))) (q (q (q (q (w 0x49a12ec10f0ff6 0x2fc1bb84e108ca 0xd3c331866502ea 0x1b6c327836b0002) (w 0x236c198871b11c2 0x2fe1d482f70e32 0x164a093c3b30661 0x7b40d441758762)) (q (w 0x20243d785610353 0xdde29184a309b2 0x29c0708c3b0795 0x12845bc89790976) (w 0x18d426c8809084e 0x170c403439186ee 0x22141bb839104d6 0xddc13588070ab6))) (q (q (w 0x8521b9c3730722 0x9443ed88b7002a 0xe9c1da88130b36 0x43c3fd8373101a) (w 0xe462cd84ee86ef 0x1bdc383856b1655 0x31343fc846b12b2 0xe4414e82c10fb6)) (q (w 0xfc40c8809f0326 0x203426c837707de 0x1e3408787fb06e6 0xb0640488110706) (w 0x1fe42cd8c4d0fb5 0x27e43c2870311ae 0xeb412885131026 0xfc40c881490522)))) (q (q (q (w 0x13f417684f50706 0x1fec1b9880d1022 0x165445b4149821e 0xe9c1da881304a2) (w 0x204416084fd0292 0x43c3fd8373101a 0xcdc40941498f7e 0x43c3fd83a7076a)) (q (w 0x942df82908583 0xeb2012c2ed04a2 0x20cc28982d50b7e 0xe0c012881313f2) (w 0x17f219bc81105da 0x204c2d985db04a2 0xce452286690f4e 0x1684160833709ea))) (q (q (w 0x166c17687db00ce 0x249447084d90b2a 0x52438c871b0e42 0x203440887bf0706) (w 0x12d20a4c80906e6 0x1364160c26b0f4e 0x18a432d865d100e 0x9743fe81490c2e)) (q (w 0x16541b141499012 0xcde0a48373101a 0x1f6c4bb85f70e45 0x166c145887f0096) (w 0x204c1bbc63d0b2a 0x20443df8337163a 0x43c3fd8373101a 0x6143fe41498292))))))) (q (q (q (q (q (q (w 0x3dc0c2c14904ba 0xddc404425d87ce 0xdcc406833789b2 0xdbc33b83ac86ef) (w 0x90c128856c8723 0x281a0a4c3770292 0x20221bbc4a10436 0xddc3b989f9098e)) (q (w 0x2a0c2ca88db124a 0xed4324818505de 0x203412e81491026 0x43c3fd881106e6) (w 0x1f2424882908293 0xb9c176848508aa 0x16542cd87db0452 0x6162b281490ffe))) (q (q (w 0xfa42af425d89b2 0x80c15c82210ac2 0x166c0c2821b0fb6 0x97440484a10b2a) (w 0x1fec1778a83124a 0x976324866b021e 0xdce00a842700c9 0x22140ea85b31559)) (q (w 0x6a41bbc03906be 0x203408787fb05de 0x86c10141a984ba 0x6a60d488108407) (w 0x13640e383730afd 0x202431684a50e46 0x2eac5bc87af0076 0x16cc0a68b4884bb)))) (q (q (q (w 0x1dd412e84f50cd2 0x74c0ea831311a2 0x43c3fd82ef084e 0x612087c1a91026) (w 0x204c087880d066e 0x16ba087c8110352 0x3bc25d4185884e 0xba0d4c6390852)) (q (w 0x103a017c0e700c6 0x203212ec6310352 0x12ec21382450b2a 0x1fe431c80e7000a) (w 0x9744e543378942 0x136419b880884bb 0x127c0034337821e 0x8a417681bb081f))) (q (q (w 0x1fe40a487ff066e 0x13cc12c410f821e 0xbdc1dd8653069e 0x89611289f284b3) (w 0x9720e7c1cf06b5 0x1efa12ec10f06ca 0x1ffc087838900f2 0x9743fc88110292)) (q (w 0x2ae32980aa80f3 0xbea087c1a30365 0x37a0a4c1950336 0xf4c17240df8b76) (w 0x10120cac407081a 0x6543a383d105a6 0x1814156867c832b 0x6643e241a38bc6))))) (q (q (q (q (w 0x1b5410641b389fa 0xb9627e8ad284bb 0x1e217dc38f00f1 0x10a43ac433785c2) (w 0x1654110858f10fe 0x18e441386150b82 0x15d403186e8871f 0x185430e833f0622)) (q (w 0x13ec53f446b820a 0x138615f84b589da 0x13644118635071d 0x2c344d089f8871f) (w 0xeb44168513076a 0x16fc2d084af004a 0x17042ca847900ce 0xe3c1768635104e))) (q (q (w 0x7b43ee438f9032 0x12be2ca8599104e 0x86a276c5bf000d 0x28ac5bc44f3895e) (w 0x133c01c8a5b1042 0x8844bb875889f7 0x21fc60084fb0b82 0x12bc1c7882309e6)) (q (w 0x209c1b98184895f 0x17020c2c5b30b76 0x9601287dd0a62 0x1b44334882d09ea) (w 0x13041c78381030a 0xdce40c84af09b2 0x2b7c4fc819108a5 0xbb4012882d076a)))) (q (q (q (w 0x1d7400a851c804b 0x5c43ee8087042a 0x19bc56f8aa907e6 0xafc46d83b50c92) (w 0x90c3e087790e42 0x9ac19c88210b3a 0xe3c2608185004a 0x13641c0876f124a)) (q (w 0x12bc40c83730f22 0x205c1d38a3c87e7 0x17f415e804307de 0x20b412885db065a) (w 0x1de439082ed07e6 0x20841388243074a 0x614012826b0672 0x1dbc492838f0982))) (q (q (w 0x20641b984d90702 0x2e642234025895e 0x126418f84f90a0a 0x27b4163838115ee) (w 0x84c17680588087 0x6164ce813680b3 0x11ea001c0030481 0x906285864d0a7a)) (q (w 0x9021b9c2350835 0x22ca120c38115ee 0x3421c7c8a50592 0x230c44f828b0096) (w 0x85c10882c8874b 0x30c13387a687e7 0x8cc31d84b712ca 0x29635480a484cf)))))) (q (q (q (q (q (w 0x105a164c2c91145 0x106e00d80110032 0x129425184730f25 0x126661e8bab0c62) (w 0x9ea0f8c1f100f1 0x1de436d86bf00d2 0xdd41dd86690ede 0x12be177854080d3)) (q (w 0x13ce32485bb0ccd 0x1d6a0e2c2ed0389 0xa341a0825b1422 0x3760d78a9901ba) (w 0x96e2cd828b113d 0xd06177838706ed 0xd041bbc58900f1 0xd040c088228683))) (q (q (w 0x166c1d2838f07e6 0x2520c0c2170422 0x1cf4081805d068a 0x12a41a9823504d2) (w 0x96c10d81ff01a2 0xb221a0c59b113e 0x85c10883410302 0x71427280068303)) (q (w 0x1492164c2ed08aa 0x6041a2c23709b2 0x9ac00c438f842e 0xdcc348839104de) (w 0x25e421b88b70a22 0x60426c82ed04a2 0x189c11984bd085e 0x84410b857f0c5a)))) (q (q (q (w 0xb0616088748723 0xdf418989611385 0xe9641388b105de 0x1e9a1f9c96501ce) (w 0x12e425b8623097a 0x8441f983a501ce 0x22cc11e823b042e 0xfce2cd838f0722)) (q (w 0x29121d2c6390749 0x2741c189c311c6 0x136427a82431162 0x8f411d83a507e6) (w 0x166c1c783911166 0x8a414843a58302 0x1a442a43f389b2 0x18942fe85b31696))) (q (q (w 0x9940c7818900f2 0x21d429a82e1097a 0xce4003832d013a 0x13d445882cf04d6) (w 0x21a4114845507e6 0x22cc26c82ed074a 0x13041c7887b0722 0x8ec11e859b0302)) (q (w 0x1a610b8211008e 0x1cf20c0c37d1161 0x205210bc0eb01b2 0xbb4276423b818e) (w 0x126c0318444847b 0xe3e2e5807885c3 0xba617483190c01 0x6721c8c49500f1))))) (q (q (q (q (w 0x1c4c36d87090ede 0xfce14d84ee874b 0x27c1d2834d02da 0x193c05f83f11742) (w 0x10de17b83a906d6 0x2ada22ac2ed08a9 0x23429982110ba2 0x1a7224ac28b0436)) (q (w 0x2de445144a985f2 0x27540f984ba89db 0x29a27dc63501ce 0x29e31a862d12f2) (w 0xc4c46b81df0951 0x16b403c41df85de 0x90c06244a98376 0x464060811a818b))) (q (q (w 0x77c0eb83128183 0x31403c411985de 0x2e00589e6818b 0xc420ebc4150975) (w 0x11ac56a80a9186a 0x9c3f684a1020a 0x8844bb86f08153 0x86c43f828b00ce)) (q (w 0xa3e147807883bf 0x23415b849b0129 0x86c1458443009e 0x20ec25082b90206) (w 0x86c43f837309b2 0x7fa046c4d91076 0xdcc0468bdb0456 0x21fc08189770eca)))) (q (q (q (w 0x1284145821b0572 0x20fa046c4d91076 0x166404643118b2a 0x1f7c0f683108887) (w 0x1052046c08d0886 0x128456c8911175e 0x97e12f80788623 0x1e2221c62f0be5)) (q (w 0xe7c03c43998732 0xe5e1cb8078873f 0x1e21cec39d00f1 0xb7403c41f583ea) (w 0xb6e16d807885bb 0x1e2102c20500f1 0x7bc03c42018402 0x7a60f4807883df))) (q (q (w 0x1e20fbc1f700f1 0x173403c43938726 0x142e2e2807888d7 0xe821d1c2710745) (w 0xa5c03c43a184e2 0x83e138820e852f 0x1e203ac07500f1 0x9c41044295852a)) (q (w 0x82e138820a8413 0x1e216cc2d900f1 0x1cc03c426184c2 0x98e131807880e7) (w 0x1e2168c2d100f1 0xa2403c427f84fe 0xa1e14380788513 0xd2a038c07100f1)))))))) (q (q (q (q (q (q (q (w 0x14c03c434b84e2 0x14464fb807880a7 0x1e2298c6d500f1 0x1c4403c453d9406) (w 0x155637e80788a9f 0x1e22adcaab00f1 0x297403c455d9652 0x15be44d80788ac7)) (q (w 0x1e2106c20d00f1 0xa3403c457f96a2 0xb8e1718078851b 0x1e207bc27101ed) (w 0x262c03c45899422 0x164e59c80788b17 0x1e22d6c6d900f1 0x264403c45af953e))) (q (q (w 0x17162e980788b7b 0x14ba095c2710255 0x9c446c452f84e2 0x173613887c88b97) (w 0x1e2020c04100f1 0x1ad403c45d39702 0x16162c280788bb3 0x81a2bdc57b00f1)) (q (w 0x13403c420784e2 0x8e0118078809b 0x1e209dc13b00f1 0x307403c40938126) (w 0x179637580788bbb 0x1aa2f4c9e100f1 0x48c03c406b84e2 0x1ee138807a8247)))) (q (q (q (w 0x1e212ec25d00f1 0x172c0a5407981ba 0x9c60f7879a81bb 0xab615982ad051d) (w 0x16f419282010b21 0x24c09d85908567 0x1642192c6290726 0x197a2f9c20103de)) (q (w 0x101206dc0ef01b6 0x10545c940ef866e 0x61412744058832 0x101c4488120830b) (w 0x484175807c8c0f 0x123412041218c0e 0x49e07a81268483 0xb2a090c38d0241))) (q (q (w 0xec417784ef168a 0x18d4290448d8766 0x542e484228a43 0x148c29089b10502) (w 0xbb431a84271376 0x108e1c08c128503 0x146a069c0d302f9 0x187443e417b82f6)) (q (w 0x71611481c48a43 0x9a433783a7048d 0x46a303c6490ba2 0x1bc2071c0e300b6) (w 0x886033822110fe 0x17a2304c4a10571 0x7222f4c63901ce 0x192433789f909be))))) (q (q (q (q (w 0x7d412b46218da2 0x128c192425781ce 0xbe045802e864b 0x13ea0f9c4a503e5) (w 0x109c31a80e70dde 0x6d60da809c894b 0x90227dc4550521 0x90621182bf0586)) (q (w 0x2112211c2430139 0x16de00787f70b6e 0x2740d780e114a1 0x16dc459805f0c77) (w 0x34c416800f0fee 0x1fdc09988448b6f 0x77a007c5b7001e 0x22cc26c88a503da))) (q (q (w 0x16540ef88a48b6f 0x8822dbc5b709b2 0x12c408942218436 0x13941968557031a) (w 0xbb42d0800706de 0x92a320c5b700ce 0x12143028571056e 0x22cc03382ed0b42)) (q (w 0x16fc04e855700be 0x16dc32081af034e 0x1e5a2b8c0d3105a 0x190631a84270e66) (w 0x15bc0f185bb0a89 0x12442d80e10486 0x1684437841d0b2a 0x221c3dc80670452)))) (q (q (q (w 0x17c04e81af0016 0x34c41688b90ae2 0x22ca005c5b7001e 0x5f42db800b0502) (w 0x3e1ce809c8017 0x12dc087803f0559 0x164407580730ba6 0xa341cb80c50ee2)) (q (w 0x30e425b40498486 0x105a02fc4f509fa 0x2d0c003405b80b6 0x186402740c586de) (w 0x43e0d7809c81a7 0x120a0bec5290ae9 0x86c14582210a92 0x2a140c067099e))) (q (q (w 0x64c02142ad897e 0x238438c82bf07e2 0xe761c1870711b6 0x24944fc83690015) (w 0x27b402182bd0ede 0x99a241c2ed057e 0x1f7427a842f01ce 0x27e42a881250016)) (q (w 0x1c6c49288cb11c2 0x131c07a84830e32 0x1e243f283530fda 0x27207ac0f10b2a) (w 0x2c0c982510ada 0x4944c3804309ea 0xfc415f87890fca 0xbb41b440438702)))))) (q (q (q (q (q (w 0x14742ce8b86824b 0x18041d6875f08e6 0x5c42e88513063e 0x2c324866f13f2) (w 0x24942ca82ed024a 0xaf4021876f11b6 0xfc44f68191013e 0xe042b28789057e)) (q (w 0x84407a40438fea 0x198c306832f0662 0x1c6438d88db11c2 0x1f7c02183810b76) (w 0xfe43f040438fea 0xe9c1da83a90016 0x10e2ca87df0086 0x12dc230833914ed))) (q (q (w 0x107401580c9083e 0x5cc18d82f305ea 0xae3c48b6d03c6 0x82c3cd805d0889) (w 0x2b45c887e701fa 0x56431c80e705fa 0x116c07d809481eb 0x1114249822f00ba)) (q (w 0x1f8413284bd05c2 0x5cc1b6802b083a 0x249438180f50fba 0x2c34324876f0ef2) (w 0x10c0ac82ed0aca 0xae3fa83810b2a 0x29345c3847306dd 0xfd44f68191074e)))) (q (q (q (w 0x1c8412887f50702 0x1f8415e80df0ef2 0x94435385a3024a 0x5643fa802b0016) (w 0x15942ca82ed0086 0x10e36781388057 0xbf449d864502f9 0x56c21d89a881bf)) (q (w 0x3c425c84bb1252 0xbdc1d482750662 0x18e4084863d0fbe 0x1fd4076894b0f7a) (w 0x128404e839b0fc6 0x199429d88e68213 0x19c425c84f50486 0x42400583af1102))) (q (q (w 0x3b431c83650942 0x1f8c4a587f50c9e 0x1fc2084c09d0736 0x13641218bab0056) (w 0x3b43f181090fda 0x3b604e87bd0736 0x3f448882230685 0xbf40ae8b9111e6)) (q (w 0x1f9407384370fbe 0x5041d086390f12 0x4261a383e701da 0x1f7c3f682fd0d01) (w 0x3b40848c5f09b2 0x7cc0e941098fea 0xe4c01587f1187a 0x42607381090fc2))))) (q (q (q (q (w 0x128456d82450975 0x1fc42ca84d90fda 0x4240738639094a 0x46c02c84b28213) (w 0x1a243f180e70dda 0x16608484d90fc6 0x145c0b8c4a5187d 0x4243f180590fda)) (q (w 0x2a626c80a880b3 0x111402a83cb05d9 0x6a401884b70946 0x2e442e5820b0f36) (w 0x1dbc49287e701b6 0x18e41b287f1130e 0x193c1cc80ed0282 0x1f8c1c687e10fea))) (q (q (w 0xbf402c800b0212 0x1a06dc17102b2 0x136411482ed08aa 0x27e428984870fda) (w 0x1f7c3b783bb124a 0x12943f880db130e 0x1fd41cc836502e2 0x4243f1838d0fc2)) (q (w 0x127202cc0590016 0xd62017c2fd005e 0x18744bc40db80fa 0x165445840ed8c62) (w 0x5c60fb85ae8213 0x1f8a0bec18110d1 0x97c12e418184fa 0x944154193872e)))) (q (q (q (w 0x7dc14741a9902a 0x7ce12e80238046 0x18c430e80e10975 0xc3418580ed082a) (w 0x38412184b681db 0x105c10a4223882a 0x6c008801914ee 0x99e0dd840c84bb)) (q (w 0x9d62ca85990fe1 0x8f215fc5bf0e89 0x121416a8557054a 0xbc44928a82854b) (w 0x288216ac64914f2 0x18744e942f3870e 0x15c08d849d0066 0x17844be403381ca))) (q (q (w 0x86c145803905eb 0x166411b883b107e 0x2f8415843538b36 0x156420c861b094e) (w 0x56414583bd10fe 0xda62cc85de8563 0x296c25189b11799 0x2721b6c4270c36)) (q (w 0x6cc45e83bd8a0e 0x26c42e48bcd0a46 0x16cc161836d0c6a 0x35c213888506ee) (w 0xda444f80391146 0x2e1206bc59b0b32 0x22141bb88a30b66 0x166c2cc889f0072))))))) (q (q (q (q (q (q (w 0x8dc14582f486db 0x35c1a9836d0436 0xbd600585990072 0x1c243c089f91161) (w 0x121c0788513066a 0xdb417a84a10572 0x35c1a98069076a 0x35e005859b0b32)) (q (w 0x64441387d711b9 0x12e41d680e701c2 0x306c52242f587ce 0xbd41a9c4f50486) (w 0x22c438388e1098e 0x164217ac51309b2 0xeb421885bf0456 0x144c2e880c306a6))) (q (q (w 0x23843c089f90cde 0x18b432487070e12 0x1e143108a448457 0x8e4533877906db) (w 0x21ec1f3817d05de 0x188c115417d9162 0x136445882ed05ea 0x8ac26383348457)) (q (w 0xd4c19284b88457 0xbfc39088e11552 0x27e442a87850efe 0x18e4073822b1232) (w 0x1364458817d0b82 0x8dc41f8b5700d2 0x35c005859b0b32 0x8ae11b852482fb)))) (q (q (q (w 0x35c0be84d90b32 0x8e61828bba82fb 0xbd62cc834501ad 0x18e419c80e712c9) (w 0x1614160434589b2 0xc7a160c639064a 0x2a6c33185050772 0x238427c8b8b0136)) (q (w 0x1e143bf809d0e42 0xb041c080f5161e 0x18e443d87ad046e 0xbb4005864905fa) (w 0x1cb448b80f48137 0x17cc25d42c1846e 0x3f4160827184e2 0x215407380ad1722))) (q (q (w 0xd1426c82ed0136 0x56431c88b10c92 0x51c1b6409b8016 0xebc1be8649092e) (w 0xa1c0b040ad9806 0x14d40c485b102c6 0x2520a3c87504ca 0x51c04285310a6e)) (q (w 0xeb42d988fb12ba 0x6bc070879d13ae 0x2741b3824305c6 0x21ec3d68c03015a) (w 0x1cf20a3c2ed0016 0x2ef402982170aba 0x1261218049051a 0x8bc168825f08ed))))) (q (q (q (q (w 0x19b428983ad0b7e 0x13e431081c9074e 0x1e141a98663148a 0x12404e84970ef2) (w 0xdf4324887b0f5a 0x30ca024c2ed0016 0x23441d6871d0322 0xa4c604879f0a26)) (q (w 0x198c52284f908ca 0x1de43c283530a5e 0x288c1be8649092e 0x23842814053846e) (w 0x19b43d3877f09ba 0x88c24985d104ca 0x2ef432486f313ea 0xeb4289809d0486))) (q (q (w 0x27412181af042f 0x51c42a804900a6 0x21ec3d684c105da 0x26c413837d0016) (w 0x5f417a88b109b2 0x1262cc859b01ae 0x26e2b0823507d1 0x128410182b90abe)) (q (w 0x1c344ed40d78016 0x24a43c2883f01e2 0xd0406b85df0422 0x1664260821b0516) (w 0x2c2cd88b10c92 0x5f626c889e828f 0x227a0a3c59b028e 0x166c2cc84d901ae)))) (q (q (q (w 0x215206bc00b0c92 0x20fc0348b7101e6 0x1c3431c802f01ce 0x166400580d70f0a) (w 0x21a411b81470b82 0x166c45880490b36 0x7fc1d381ce805f 0x35e30c8617092a)) (q (w 0xc7c4138a230589 0x19b428e875f093e 0x1dbc3bc89250d7e 0x17f45228b410b66) (w 0xcdc2ce82650716 0x144c0b5832d10ea 0x31427a833904d6 0xd8c148809d000e))) (q (q (w 0x8a43d68237059e 0x22c432482ed08aa 0x124434802f0016 0x3002017c59b0b32) (w 0x1294410404989b2 0x8240ac8440818b 0x1ebc4bc881509d2 0x128c1af8635094a)) (q (w 0xddc52d89b1018a 0x31621386350072 0x124411821b0bc1 0xe4062832909b2) (w 0x2b9c61e404986be 0x1241c386630ef2 0x75432482070946 0xddc44285b306be)))))) (q (q (q (q (q (w 0x109c4d8803914b6 0x166401784a50c6a 0xbc29282370016 0x13b2024c2370b32) (w 0x148c26c88a30ac2 0x12401c888509aa 0x372017c599005e 0x1c345b840498c72)) (q (w 0x68c04a40c580d2 0x272079c233095a 0xce425c414782d2 0x120415941698946) (w 0xaca0b5c6390972 0x9020d1c6390c62 0x24b20d7c71d0eea 0x18cc2cc808101ce))) (q (q (w 0x227c31e84a10c72 0xbfc017865909b2 0xcd40738a128103 0x3cc1d38691015e) (w 0x49442a865907f2 0x1a434f800105da 0x1c245108599104e 0xe043d6887b11a2)) (q (w 0x2be458802f0cd6 0x21541d3859907f1 0x2bc38e8ba307de 0x22c41c0802f0586) (w 0x40408854815f 0x1c245108599104e 0xe0405781af11a2 0x63d6887b1162)))) (q (q (q (w 0x1fc2040c609113d 0xf2c2cc85cd032e 0x1425d846d048a 0x1ac250863901ce) (w 0x16005889f068e 0x19c0fd84c50e79 0x45c46d84e680d7 0xd2c475803b0df2)) (q (w 0x8440ea806b104e 0xb9c2a18a09133a 0x2be033806f107e 0x3ce00586890329) (w 0x19c0d680e10235 0x656114826681c3 0xb9c50481d50a82 0x20fc41380f305de))) (q (q (w 0x386070809d00de 0x2a079c2e70329 0x2434541419584da 0x2a8400541978c92) (w 0x49617681250c02 0x106c228862d0b8d 0x109c17689bb1362 0x2a0d7c6350a46)) (q (w 0x70c05141cf84a2 0x2ec014816f053a 0x1bdc3b98959013e 0x1c344e183f111ae) (w 0xa61da87210e06 0x25640ba8583117d 0x19241da866f05de 0x14e41ce844e8147))))) (q (q (q (q (w 0x18842cf84df0146 0x199433789f908ca 0xa43bc87851706 0x452051c649076a) (w 0x2ee0c881991872 0x5be07880c910f1 0x5d618d873f0625 0x13820e1c3970139)) (q (w 0x236c470871915e6 0x9cc01041ff8e0e 0x2e8c0ce834d0ef2 0x193c1d482f7074a) (w 0xcbc14e81488043 0xea419741498f9a 0x11c4ed8794833b 0x18d452d4045808a))) (q (q (w 0x23ac47684f2808f 0xa101c1e3070e 0x15cc26c86b30d8a 0x236c355871d152a) (w 0x1be437f88d10336 0x77460c837914d6 0x230c10883770586 0x24a2001c2ef0652)) (q (w 0x1364078889f04b6 0x166c03488db0666 0x88e17783130df2 0xccc1fa80f10175) (w 0x1be446888db0e3a 0x2ec26c81188177 0x26b4238411985de 0xfbc26c83a7113e)))) (q (q (q (w 0x32408c88db0e32 0x1a411f80bb062a 0x1eb443d804b05de 0xc119822303c2) (w 0x2ec1be89ae8177 0x7ca001c02f0006 0x1624096827900e6 0x115c22e82630b26)) (q (w 0xde41468365061e 0xdec04e80ed06fa 0x25205dc3e71532 0x225c09680750326) (w 0x301400e85110b5a 0xc3c5d480ed051a 0x2741be837906ca 0x2ec1f38a9906f6))) (q (q (w 0x4c42348896803b 0x6ac16d815f016e 0x301403880610a22 0x97c0114061851a) (w 0x4b413c809500e6 0x16b2011c28d025e 0x7403080231752 0xa3460280ed0176)) (q (w 0xde41b283e71532 0x761bd809d06fa 0xd62011c26f0015 0x29c320406184c6) (w 0x3b61cc85dc8177 0x15f208cc21b10fd 0xbfc192419382b2 0x7ce00e86f683c3))))))))) (q (q (q (q (q (q (q (q (w 0x102111c6390ec5 0x18e42f2404185f6 0x6e60dc802e846b 0x4ea120c2e70675) (w 0x166412d413b8616 0x94632e88de8487 0x143212dc01d11b9 0x10d401742678c72)) (q (w 0x9b6324866e805f 0x672015c59b0055 0x8a4164419d85ee 0x9ce00e854484df) (w 0x2f7a0d9c3830365 0x18d424c42878782 0x1e603c87d6851b 0x1f9a149c63507c1))) (q (q (w 0x1964005429d860e 0xae631f800a8567 0x2a160c63d0015 0x195c00542c38caa) (w 0x8ce119800a858b 0x2a164c6890015 0x12c00542cf8cf2 0xb6e2ed800a8097)) (q (w 0x2a171c5e30015 0xf3c00542f58cee 0xc7e1e4800a85ef 0x2a192c52b0015) (w 0xf44005432f87be 0xcd61e9800a8667 0x2a19dc3dd0015 0x84c005434187b6)))) (q (q (q (w 0xa8e151800a8427 0x2a1a2c61f0015 0x19ec00543678cfa 0x2e342800a86db) (w 0xefa1bcc66b0a69 0x19ac1f1437b8cd6 0xe5e33583d886fb 0x272097c12f0139)) (q (w 0x4b404e415582aa 0x55e0ab809c825b 0x272098c1310139 0x1d404e439d8a1e) (w 0x36606c809c80eb 0x2721cdc39b0139 0x6ac04e41ad835a 0x6c60d8809c8357))) (q (q (w 0x2720a9c1530139 0x1cc04e40eb81d6 0x56e0ad809c80e7 0x272038c0710139) (w 0x67c04e41a18342 0xe7e1cf809c833f 0x2720b1c1630139 0x58404e416782ce)) (q (w 0x5960b2809c82c3 0x4f204ec15f0139 0x5041d1413d8282 0xe8e0a083ca82bf) (w 0xe820dfc141037d 0x12c2fe41418282 0x278c3d343a1839e 0xe540c180230aae))))) (q (q (q (q (w 0x2520c1c2ed0522 0xb8c1b343a585c6 0x7a40fb875a877f 0x174075811a8783) (w 0xf26098816280bb 0xdea1e5c12f0b25 0x4c41b0437b831a 0xd860e182610276)) (q (w 0xf3e61c8423096d 0x25921e8c54b108d 0xf4418843d3877a 0x219405284a30436) (w 0x8ac13e84d909fa 0x17242e181dd10c6 0x21b42cd8869071e 0xe8c2b0886483bb))) (q (q (w 0x294a115c27d09b2 0x8ac19c88630b86 0x18d4434422b88e6 0x776115859b03ba) (w 0x9f62cd852310d1 0x9f443185c914a5 0x2b6213ec1dd0b4e 0x1364432859b15fa)) (q (w 0x8ac0ee861704fa 0x30e421184b883bb 0x166c00f88688457 0x1c40b241dd83ba) (w 0x34602580d082cb 0x9f6304837b090d 0x4d600c81350955 0xb14161841b009d)))) (q (q (q (w 0x8f2027c2330c4e 0x103416b86cf031e 0xc460dd839b023e 0xdee16282c310e9) (w 0x91c16682e30689 0x91e11482f70816 0xd9c153818f0a8d 0x432166c23306da)) (q (w 0x8a44a3410d8316 0xccc04a418b85da 0x2e1c0fa4333866a 0x16643fa41fd83fa) (w 0x1c272832c87a3 0xf662f785f10bda 0xf620fec1fd0491 0x7f413a42498b7e))) (q (q (w 0x11cc12482b704d2 0x7f61c785f10b4a 0x12ea124c5990095 0x4400d80190832) (w 0x18dc19c80e7085a 0x169423981fd170e 0x6420c81d683fb 0x39c31c80110036)) (q (w 0xbb420741d78672 0x181416b85530452 0x7f60fe82ed0452 0xade0ca82c106d9) (w 0x106c0ca82c10999 0x6420a843c87b3 0x170c5f0841b0036 0x1921edc2ed08e6)))))) (q (q (q (q (q (w 0x6400884150836 0xd9a00cc4730036 0x21a200dc2b9065e 0x9d2000c83f0002) (w 0x1f8a032c015042a 0xb343f883dd8056 0x2aa2032c1cf00ca 0x22c4434838118a6)) (q (w 0x8cc1b383a70b36 0x142c2d385b309ea 0x169c0328599039e 0xa8c1a240658a16) (w 0x19417586cf0666 0xbb40e780190c0a 0xa8c367401987b6 0xa8c11e4065868a))) (q (q (w 0xce400c43458122 0xb1416183d88033 0x11cc00c82b70c52 0x73c1964019839e) (w 0xb0e00c85f105da 0xb8c16184e50479 0x302200cc1cf0032 0x1b4308851309c6)) (q (w 0xc6c2ce8007028a 0x154c13d8a0b0216 0x9d41c48a23170e 0x170415e833705ae) (w 0x8a40fe832d0922 0x1dbc492833908e6 0x1d443bc86bf0e06 0x13d432486610eea)))) (q (q (q (w 0xbb421180190b66 0x7743f1406d835e 0x1f9428087f0828b 0x21ec24b41dd8f12) (w 0x142a0fec59b0f5a 0x9ee12e87f10056 0x20fec14503fa 0x166c43a850b01ea)) (q (w 0xb0c13d87e28587 0xbb432481fd0b82 0x161c2df427b835e 0x20fa161c067189a) (w 0x1140b9887b0146 0xb0c2d081a9083a 0x974285819300ce 0xb1611b81af0706))) (q (q (w 0x20c410182c30049 0x218c434850b0326 0x236c3bc827b058a 0x1924330876f124a) (w 0x2b7a012c1af0b66 0x136c41f86f508fe 0x85400a84c11486 0x17541c181af0f5a)) (q (w 0x942ca827510d2 0xce423981af00da 0x1924330876f124a 0x108c00c85b309ea) (w 0x1b618c807a804b 0x1ee09c815f00fa 0x62c3fa84d5135d 0x11cc19c88970b4a))))) (q (q (q (q (w 0x7441f8418b804a 0x234446d871d1582 0x210c1da83fd0df2 0x19c16181931056) (w 0x19c22284b10b2a 0xdfc1768473112e 0x21b4211859b0fea 0x15fc26a88b10316)) (q (w 0x6601280190672 0x642ff83270c01 0xff4161882a8317 0xaf41f7871b1196) (w 0x64c42183b50316 0x9ac19c889704ca 0x1fc3fa41d18056 0x640e8886d0b36))) (q (q (w 0x9ac19c889704ca 0x21b4114828280ff 0x108c00c807f06fe 0x9ac19c889704ca) (w 0x1fc0e7828280ff 0x9ac19c889704ca 0xa8c21f407f8032 0x1fa0e8c22905b6)) (q (w 0x91a101c7f50b32 0x91e27286cf06f2 0x180c2728379059d 0x90213dc019000e) (w 0x6bc4d742418032 0x1fc16e818a8547 0xa8c3fa859504ca 0x1fe1358339112e)))) (q (q (q (w 0x62e26c81df1145 0x16542cd87f50586 0x158413e42a39162 0x1fb2133c267058b) (w 0x16542cd84d90bbe 0x1c7c1b98082859f 0x9f424381190436 0x210a041c4a112f2)) (q (w 0x17ec0c8801304b6 0x144c2638395075a 0x27c1f9425b8032 0xfbc0b688fd055e) (w 0x1c843818715174a 0xbc432983af003a 0xaf453a8312855f 0x174430986010ad2))) (q (q (w 0x308c33784c304b6 0x136417682af0f0a 0x1fd403382811146 0x194c178859b0b2a) (w 0x743da83e7075e 0x56436b43279056 0x155c42183d7060a 0x96c3008ac105d2)) (q (w 0x19bc33885d1098e 0x92c5e9884285d3 0xc4c16e81d50026 0x232c174860d11fa) (w 0x7438c871b11b6 0x21c532867285d3 0x49c1988287098e 0x3c428984c8810f))))))) (q (q (q (q (q (q (w 0x32403f8113075a 0x1c2c46586b911ae 0x182c32880870e0e 0x180203fc2ef003a) (w 0x19bc33885d104b6 0x27c009884300fe 0xfc41f78191057a 0xbb410a843305d2)) (q (w 0x216400e87b509b2 0xa044518067064e 0x166c3fa859507ce 0xc142f3407f9056) (w 0x21e1d383b51086 0x49c4ac83fd0b01 0x27c009884305de 0x1c341f883ef057a))) (q (q (w 0x1fc3c287210e06 0x19c14088a3010e 0xf9c2cd85950fea 0x2164415801d0f6a) (w 0x4e15188b1064e 0xd6a03fc2250e8d 0xac4451408784be 0x1fd42cd88b109b2)) (q (w 0xd9a093c1bb00de 0xca112c04b0592 0xc1c1848279024e 0x177c5994127893a) (w 0xc34185875884b7 0x441de8166850f 0xa3c237850b06aa 0x18740fb82dd052e)))) (q (q (q (w 0x4603980eb0c62 0x4220b3cc2510b1 0x13c11241098176 0xa5e119804b0666) (w 0xa8e0dd8229000d 0x1f840148193105d 0xac600e82af1092 0x116c1bc81070225)) (q (w 0xf3c21883ad0876 0x41e22e84231872 0x14c056858510a9 0x13642df82ed020e) (w 0x1fc41178243099e 0x64c249860f097a 0x21ec051883f02b2 0x4c00e82650f5a))) (q (q (w 0x308c1a98452815b 0xac426b87790f0a 0xac11785850b7e 0x41e0ac8193097a) (w 0x5cc28582dd0c01 0xbb403385a1083a 0x10dc2c287e08563 0xac43f287df0056)) (q (w 0xae13282ed020e 0x99426c82b10f12 0x41e056859b0026 0xbbc5b6850b0bb1) (w 0xac0c98397011a 0x99426787a50fda 0x4c056859b020e 0x1364158886c8057))))) (q (q (q (q (w 0x166c3f184cf10ca 0xae015886904ca 0x252056c3910129 0x1554378410780e2) (w 0x10840338431064a 0x13d402f889f0ac6 0xb9429f84d90386 0x2840cd82b30a26)) (q (w 0x70c096835c8327 0x98c03982948337 0x4c409788750e7a 0x166412242658386) (w 0x18e40d1816b0976 0xe7c62184d9113e 0x9160cc87d30fe2 0x21e1598341010d))) (q (q (w 0x66e159833b0335 0x1812158c39f188d 0x8dc13a82ed0096 0xcec05642e9839e) (w 0x1614156836710ea 0x73c159804b0466 0x4f426c8168815b 0x7bc39e80fd12aa)) (q (w 0xe7c1c9889f0402 0x5745428c451722 0x4f617e863901ce 0x5761e583d308c5) (w 0xea405f824507e1 0x8ac0ae885506d6 0x22c443d87ad0606 0x68c09e883f0c72)))) (q (q (q (w 0x1cf205fc39f1886 0x16f40d180bf12f2 0x2fe31c839f1886 0x14240a1877913ad) (w 0x21ec3d6864f0b32 0x13640eb415d907e 0x464111846d113e 0x18e413a84bb0b0a)) (q (w 0x8d439e80e703c2 0x57442a80930726 0x1fc409e80bf0706 0x2fe2f480939162) (w 0x1eb412b8437107d 0x24c11b88b110f6 0x1202049c0bf10aa 0x7ec18e80e302b6))) (q (q (w 0x310c18083030e7a 0x2fc00087f0817f 0x2fe04983e705fa 0x272c218815b00b9) (w 0x71c0e681b880bb 0x18e402e8b910416 0x310c3f88001017e 0x227a02ec09307ce)) (q (w 0x8ac0f584d900d6 0x17431c83b70646 0x5f202ec0bf1886 0x417e80e7188a) (w 0x1aa05fc09307ce 0x215417f832303d6 0x17426c8c5f113e 0x20fa035c0e70c72)))))) (q (q (q (q (q (w 0x1fc4458806b016a 0x1a7c15b406b817e 0x2fe25086330b56 0x38e1b682a70bf9) (w 0x5400082150fe1 0xb6c07182330572 0x24c00c83e70d3e 0x9ac1bd833910ea)) (q (w 0x50418e40e380d6 0x2fc18082ff0f36 0xb040ca8a350976 0x24c1f380e30942) (w 0xce443a863900ba 0x1ac135837b01ce 0xed4382811a817f 0xdfc05a883f00ce))) (q (q (w 0x38e073809300ba 0x9d400082ed01e9 0x249439080e30fe2 0x1924522876f0ef2) (w 0x13d403588b1017e 0x24c02e837f07ce 0x17407380e880bb 0x1e6c0e381b880d7)) (q (w 0x2e4406e84b711f6 0x39c03587f10002 0x17431c809307ce 0x1ae121802e80bb) (w 0x1664174804b00c9 0x24e2cc84fa80cb 0x2d9205fc22910d1 0x1cc39e40dd9886)))) (q (q (q (w 0xe7403a814680e7 0x3a61758b3a81c7 0x194002c4d90009 0x215412480e90666) (w 0x17443482c90242 0x1941cc80ee80cb 0x21a416480e90666 0x4e2032c24900ba)) (q (w 0x48442a804d000a 0x1943f882e70592 0x2152026c05d10d2 0x6dc2ad8121000a) (w 0x21a4164804d0666 0x6dc2ad806d00ba 0x1fc4173804d0666 0x17443482c900ca))) (q (q (w 0x2fdc062883e800b 0x1c943bc84d9113e 0x1d1c28f404d8fe2 0x19602e886905ae) (w 0x134032818d0479 0x101c42a83650736 0xb9c36780050242 0x17443482d70e8e)) (q (w 0x5c30a8a8c80cb 0x5e17e8101067e 0xc0411885990185 0x5c4e5862f0c4a) (w 0x1fc403283ff0bea 0x21a417382d70d9e 0xdd4026401780ba 0x1cf442a8b9b01da))))) (q (q (q (q (w 0x21a4181830105fe 0x100c0d689cb00ba 0x21a400b8139000a 0x2bc44f406580ba) (w 0x2154026806d89b2 0xd941cc838d0736 0x21a400b813900ca 0x21a200bc00500ba)) (q (w 0x1362c5805d00da 0x61c31c813f0971 0xe6c00b84f502c6 0x310c02e8869035a) (w 0x17442cc85f880cb 0x14541368513113e 0x2be3b7892513f2 0xd1c1ba8065148a))) (q (q (w 0x5c1d380050c92 0x2152032c04d0fe2 0x21a41cd806501ba 0x46444f406580ba) (w 0x1cf43f884d90b32 0xc7403280ed03de 0x174434839b1886 0x2bc4f54065809a)) (q (w 0x5c1d380050c92 0x16032804d0fe2 0x215417f838d1395 0x1602e8869000a) (w 0x136002859906c5 0x134024810d0a3d 0x6ec25480170652 0x8dc02e8869000a)))) (q (q (q (w 0x13613d836e8093 0xf341fb831901be 0x12441f81a50dd2 0x140dd8229002e) (w 0x1fc200bc05d10d2 0x140dd8017189a 0x16458805d10d2 0x5e4bc80670695)) (q (w 0xc52024c30b06c1 0x474064834f0e1e 0xccc0388165028e 0xdc432782f1001e) (w 0xe9c4588005104e 0x19619b840880bb 0x21a40da84230521 0x51c0978072815f))) (q (q (w 0xd84039c1c302c6 0x3160ae84368187 0x7443d87ad0652 0x12044ae80c310aa) (w 0x2bc08784231872 0x3764588005104e 0x1c4058851902c1 0x43c011832f012a)) (q (w 0x5b421240b1831e 0x1c540dc83f107de 0x1e1414c82b50e42 0x20fc0588c2306fa) (w 0x1eb41d3818f01ba 0x23ec1b7801d07ce 0x193c17883ab0a26 0x12044ae80c310aa)))))))) (q (q (q (q (q (q (w 0x2bc08784231872 0x2c64588005104e 0x21d415c82db06cd 0x8fc27740238046) (w 0x5b41a6809f0536 0x1c541f883ef0626 0x308c3c287210e06 0x37441f8023075e)) (q (w 0x2154178864f0162 0x257428984670186 0xf3c1d5836f0902 0x7408784231872) (w 0x209c45887ad015e 0x27e05f8023800a 0x1cc06c80eb0e79 0x8e34f802280e7))) (q (q (w 0x8b421d8a31082d 0x9d40dc802f0862 0x28c41f8a510fe2 0x30e41e788fb0046) (w 0x27c00e810f0846 0x209c458887b0f5a 0x28cc41f4023800a 0x1eb462e80090192)) (q (w 0x22c4002882710f6 0x21d40968060813f 0x1cc1de839d0a9e 0x186434800f0812) (w 0x1cf43be803f051d 0xc340ab815502a6 0x25412f808706b2 0x1840d881a10a9e)))) (q (q (q (w 0x3c159831f0ac6 0x244c040403f90d2 0xef40bc809d09b2 0x17441f807109ea) (w 0x30e41d382f70666 0x215400780e10fe2 0x22c44348005104e 0x21a400780650046)) (q (w 0xfe43481ad007e 0x54c3be879b051d 0xd64186815702aa 0xacc2b1825f010e) (w 0x21a4164803e80bb 0x1060208868807f 0x166427a88fb00d5 0x69441f800909b2))) (q (q (w 0x3843f8887b0f5a 0x30e400288b1104e 0xfc434800f0046 0x1cf2020c04110aa) (w 0x102030c1710a7a 0x36a020c869035a 0x4ec14a826500e2 0x21d432d82630a16)) (q (w 0xf22032c337001e 0x3c0718065077a 0x1d414a406b90d2 0xd8432e806508d6) (w 0x3ac39e830b04c2 0x3c19b806b01b2 0x184106406590d2 0xd64098812f02aa))))) (q (q (q (q (w 0x6c40d0809504be 0x1403283fb0802 0x1060208869001e 0x18626c809f113d) (w 0xd3c29c86bb1711 0xdc417886490776 0x20fc374840280cb 0x58c038811d00ca)) (q (w 0x14413800f028e 0x215403084f5066e 0x8c434803f0082 0x21a40d68c391162) (w 0x12ec214873c807f 0x186408a84a101fe 0x142c26c85b1113e 0xef443a826305b6))) (q (q (w 0x8c61c807301c6 0x10615980490386 0x2541a082d100b9 0x70c02081ab033e) (w 0x126013883e8083 0x133c2cc8275086e 0xef443a84d9113e 0xfc011887b0f5a)) (q (w 0x176458804110aa 0x21ec3d680c5107d 0x14413801d1162 0x1761ce805c80c3) (w 0x3112032c4d90045 0x174032889f0902 0x30e4020885500c2 0x740514041807e)))) (q (q (q (w 0x26cc12187f080bb 0x136444f80270942 0x1eb4020805d107e 0xfc01188b110f6) (w 0x712011c005104e 0x139c304403f8846 0x13642cc8069113e 0x22c417986f911b6)) (q (w 0xcca020c005104e 0x1fc4173840b1432 0x6b401f82c90082 0xa42032cc390046) (w 0x1a608784230d3e 0x1c743ba8af30969 0x92c0ea88eb11a2 0x40c3b985570762))) (q (q (w 0xbbc48e811301e2 0x14fa035c38703fe 0x10e402f86691256 0x17fc2a385b30912) (w 0x2d8442a40738aae 0x106c3bc87210042 0xe740ad81570cd2 0xe1c43d87ad09ea)) (q (w 0x1441388b10046 0x215409783428043 0x84410e819d0e7a 0x1e9c30085a90576) (w 0x12dc24084310872 0x238409540759872 0x2cc29f85210e92 0x842d986010912)))))) (q (q (q (q (q (w 0x1d427a815b02ae 0x144c192807305ea 0xe1c0ff84d11252 0x155c0c884a10582) (w 0x67c0d5809505c6 0x209c61c806700d6 0x1eb426c889f000a 0x194434887b1162)) (q (w 0x3c452340218046 0x1ac0cf85570042 0x13643f8889f00ce 0x21a4034800103fe) (w 0x21ec3d68c3900ca 0xbbc4588023070e 0x860028827107e 0x282c11484f50125))) (q (q (w 0xe1c3f88a230002 0x209c41f82ef1162 0x1744344065800a 0x209c458887b0f5a) (w 0x30e4528405d800a 0x84011806500d7 0x1043f84073821e 0x2060d6806a80eb)) (q (w 0x84039807500ba 0x227a010c023107e 0x842cc84d90bbe 0x1d63f8806900e7) (w 0x1a404fc1330041 0xbb410b406980ea 0x108c42a810f04ea 0xe1c43d88691806)))) (q (q (q (w 0x1441388b10046 0xfc3f880690042 0x8403987f08043 0x82011c63b0043) (w 0x2b2010c023013e 0x215413a82e905a2 0x21a43f8800100c2 0x6c31381b88003)) (q (w 0x941b785bf0556 0xba4176804b0506 0x22c4000869f04ea 0x74443a40018fe2) (w 0xa8c19c801904d6 0x117a00cc2ed038a 0x6e1768283004a 0x266a000c0190001))) (q (q (w 0x694021815f0202 0xe8416681828033 0xe52011c2ed0096 0x540ca82a5004a) (w 0x1684210837b0046 0x4033821505da 0x1cf2000c69f1162 0xcb2011c1e903ee)) (q (w 0x24c012c2ed0672 0x1743f88229066e 0x282201fc001107e 0x112c03380c10046) (w 0x17401f82d907ce 0x2011c001107e 0x38201fc02300ca 0x8a401f82e700f6))))) (q (q (w 0x84000805d0046 0x8e458883f000a 0x69c2df85310a6d 0x7243368513075a) (w 0x13e417685b300a6 0x1e145c18a4506a6 0x21a42cc84970ef2 0x841c4887b0f5a)) (w 0x43248005104e 0x19162 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026926274868412457),(1,73748238569168318079868969),(2,15302303844),(3,1153043564357484640),(4,2576175532481312576006844515188742),(5,9224480053219892379774),(6,73753145997634154232348774),(7,106115556016156),(8,56826413410408389541199900),(9,125352849408065),(10,14362927207),(11,73752887657644880819462189),(12,5192905983371837419037308305645597),(13,9445804928561866129504),(14,4362575925),(15,15839567974),(16,15301640220),(17,125356540199008),(18,140752320856160),(19,12282306646),(20,1072094459851175067233418649606),(21,8670996640920169660469),(22,1387146622408237061),(23,124258102329385),(25,869295344134955110),(26,135252212498579),(28,15369789542),(32,8412165710904297889833),(33,106115624058976),(34,170436516552711),(35,15369781453),(36,1026913630484611126),(37,16040050790),(38,633889985320169902368961577056),(39,1130534362044940390),(40,396186149503405242578198904868),(42,14832738440),(43,10738606213),(44,103915996905512),(45,896309245452107913),(46,1026926276680384567),(47,107760528924765),(53,11342708764),(54,68915892922423378059206701),(55,12953510057),(56,79724055724060),(59,986391133604241540),(60,58033309714318412401254444),(62,106115691405456),(63,869291496448467046),(64,12953395228),(65,9002979484703006703713),(66,8117553795110544859232),(67,6936818042713389645868),(70,12214607926),(71,92918800064608),(74,11678236816),(77,1022437526365986918),(78,6936696432327499284508),(82,563000534916046884),(83,1876195),(84,106115153797160),(85,124830667691178069007491127),(90,12282405033),(93,1876137),(99,100617394921524),(103,19948530528350729278636036),(104,108862792253542),(105,1108020214481076326),(107,4259864323766299538227829260195835527773863991),(112,68915893008022012179751012),(116,140753461846161),(121,106115489931360),(123,105557210341421),(124,93702007797178551429808146),(125,12550660243),(131,783713206043770908),(132,11342413927),(133,1603406818917769252),(135,10805313564),(140,14429610086),(143,106115624304736),(145,11342741548),(146,115461123429100488565194846),(147,869295343061139558),(153,12282306657),(154,8633995058687260131475),(155,819750800901554279),(156,106115624206432),(161,309517956813362631720034557958),(162,864783494277496885),(163,8117414157133011845148),(164,7951472116774661223595516512051233),(165,134152566636691),(166,567035780855558017233789034532),(172,16577388646),(173,121508719763484),(175,851282596234371101),(177,8117414157133414563868),(179,837769594571071551),(181,990895284262436908),(183,5571587780693650235445),(185,4686036000205548462125),(186,762591013689665890137728401412),(187,15839568004),(189,12913288357382577635351),(191,10671521928),(192,864783493941952540),(194,6715407572033548124263),(197,92917054881889),(201,263418499971448348206082132007888533062064534412689425),(202,122609975935072),(203,314474552637033247722902560818),(205,6899884011720674738204),(207,10805829660),(210,140750441906359),(211,10805829728),(212,864791196093284397),(213,10805714972),(214,12953329692),(215,1876064),(217,4612172460517820334109),(221,12953329760),(222,106113677795424),(223,7084274890715557535773),(225,103916398542876),(226,14765531232),(229,1098999267572482184),(231,17248010336),(233,1876132),(235,1053963822531256416),(238,51179902643074882730397282986130382864),(239,14429790310),(243,2028404381750012634529708617285636),(246,15369314407),(248,125905155678252),(249,1387144423049437220),(250,99517145063468),(252,116011698561126),(254,4828433961053140910107115393521813660929269789),(255,6308138901064377235555771897716742),(257,8154217553493519761453),(258,125905155432492),(259,70730204146705235390537773),(260,6641584561993418833965),(261,8412471993069535789101),(263,8412526036265064235053),(265,141300197212256),(266,13288939616),(268,125906699329699),(269,16577650790),(272,118208842465382),(274,9224480028478732746854),(275,100616656707686),(276,17248559200),(278,100616522457190),(279,100617059360870),(281,16576921702),(284,74357940935341590908985527),(285,98967388340276),(288,121508988264544),(289,125357680934953),(291,67405768868272591523266656),(292,16040050729),(296,9076897086833690108051),(297,9076667379610442449040),(298,16577429685),(299,100617462030380),(300,63477006094381798199058578649008005175),(301,100613636276321),(302,1053962173263118376),(303,102816082649132),(307,9224340410288986439777),(308,16040452198),(309,14832738400),(310,1720444885033402430),(311,120409476087904),(312,9002826350222457847852),(313,309517654545023247114308067364),(314,15302197351),(315,125909316288644),(316,89070240825468),(318,981902924790415457),(319,97318255829036),(320,118210386272358),(322,4612140932570844381229),(323,842272098378350644),(324,103915728248876),(325,14430036070),(326,9224480052670942191764),(328,140752253616224),(329,1031442520556920885),(331,918840436520370278),(334,115461492395529701814124646),(336,8707800060926620917862),(340,1720444884831944751),(343,1072094461142447151843197124614),(344,99516808527900),(345,16845856894),(351,968369588738883680),(352,16577650814),(353,99517144547424),(354,995413723672526945),(356,17248559230),(357,517249968874817763061610332816706338160646),(359,100616589058145),(362,314474552637015223978544291893),(364,106114751733804),(366,11879653420),(367,14020097521897922011165),(368,1605777),(369,16040452222),(370,106390084249006641032732701),(374,1712224),(379,106115691372670),(380,1396146123604926483),(381,106115557187628),(392,1153027619626418204),(395,11812544549),(396,14026940512),(398,103366241058964),(399,106115691405438),(405,837725059920863261),(409,106115691053182),(410,106115691176062),(411,12953460780),(412,14832853088),(416,105015911243902),(418,140748159696992),(420,869295343060959283),(421,68915413338626850674475053),(424,941358437811839072),(427,118209782374560),(428,855787295844155546),(431,15369273446),(436,14429904937),(441,124804368728166),(443,15368765484),(455,15906676780),(459,141300130111585),(460,106115557138476),(461,106115557138460),(462,14832738332),(463,103915995889692),(465,995415378107310109),(466,131402243899518),(470,999920077515260000),(475,116010624819348),(478,14832853020),(479,9445859000898815385726),(480,7084310923361001144364),(484,66499000599488434413928476),(485,71031328720402175523913756),(487,13154123804),(488,11275305063),(489,134155116642332),(494,7084306384573646086184),(498,7084410011900531949695),(502,3547421),(514,1098977825753546884),(522,108312768168068),(525,128657491853511),(539,309504959495711182305943158790),(545,1022416632558010470),(547,1837526928123854914),(548,604171263131810597752248008732),(549,1026909232438181952),(550,1769972933713297474),(556,120407396073604),(559,9445723872019474071648),(565,15906480172),(570,765111928727205296960700866613),(572,134701919838310),(573,435579043897361967101744708191226041860102),(574,7708078258234492957876059268947974),(576,14765416596),(579,14899929190),(581,11806353092075653038109),(582,1393934065102628254362415282727498128373710854),(583,15369412710),(584,9445728381117666959529),(585,130854165962854),(587,1072094459851175063384188231686),(594,1876149),(599,38388006895662307666591773),(603,14765555860),(617,106112939622496),(631,14811038588914364519153670),(635,1099004216314462310),(636,1711436583984922653),(653,12913288357382577635358),(659,125909249769636),(662,118210453495904),(664,11879563308),(665,130857052069990),(675,1153052360450580638),(677,75566940623002805772705955),(678,140752387711072),(683,11879653534),(687,115460754669907780031168614),(691,117660227215418),(699,129757741613220),(701,6494015111902113087532),(706,129205166456876),(707,96218609942630),(709,12148088876),(710,824251650608767078),(711,118210654707814),(720,13154451552),(735,11678261344),(736,125356406538292),(738,75564874330933330237825068),(742,130307430506541),(743,824251651145662566),(747,106115154362527),(748,1153052362329628716),(751,14429904998),(756,102816485285932),(757,12617949331),(763,1108016361559580774),(771,945858430452988419929801539680),(772,14429634662),(805,1711436585059000380),(833,12282126472),(842,14499438098204019703812),(854,11363757329598631878676),(855,103366241058949),(864,1153027620230996113),(867,11806353092076122857503),(870,3350811),(871,12953460894),(872,1711437685778645052),(877,3383611),(881,815244452360765564),(897,3547445),(912,3547457),(914,14020097521897922068509),(922,756693807639068712),(926,1026909785281298532),(931,12953436321),(933,3514721),(936,3449189),(937,118209782218888),(950,92919672586376),(967,6715430087282637553718),(973,108312969625746),(979,15705260229),(999,99517815881782),(1025,100616656683110),(1031,11678236689),(1040,1053962173263806516),(1049,130571663156617975836426300),(1061,99517815881786),(1063,109413689352324),(1071,1031423831544315944),(1073,1053962173263904832),(1089,38388006913682203868504096),(1128,3449141),(1131,1387141674270367764),(1133,3383607),(1141,11363757329598632009764),(1142,3121461),(1149,15235514516),(1153,11363464594523139973161),(1155,9076622340864248823952),(1157,1153027620230996127),(1161,119859250946199),(1165,135254830145686),(1170,3383679),(1171,134153036538003),(1177,1445689568937787414),(1184,1711436584052031539),(1198,16846127252),(1202,134155184332948),(1208,11806353092075317469213),(1211,1622149),(1212,16376283269),(1214,15369781412),(1219,14020097521898190503981),(1230,96768365977736),(1233,810740296265998376),(1237,15369650309),(1240,134156191047876),(1243,3137845),(1253,12617949362),(1259,1711436585125814331),(1276,1720444885033271358),(1280,15302197372),(1283,8377244297794979301006968348926005),(1284,11812544676),(1297,1026913077574344741),(1300,11342708886),(1313,14429905065),(1314,1711437685778513980),(1320,11342708884),(1331,2398355981899552628777),(1334,15369691284),(1335,103366375415956),(1339,1053962173263708200),(1345,124524045456307010006327346),(1363,13288939665),(1373,16846004372),(1378,1062970472097415308),(1384,6863004039872313966650),(1390,7896026206651404181640),(1401,1711436584387829820),(1414,14020097521898190544941),(1419,118210453528759),(1422,4686035998006323896349),(1427,1107986125593821343),(1433,14362312801),(1437,140753461706897),(1454,7748432628240355637306558062886978),(1457,1098981675722252436),(1458,103366643851412),(1461,140753461944496),(1468,15369732311),(1473,14020097521898660306997),(1482,134153036554421),(1487,11363442076524667445268),(1497,105563989123136),(1517,11678236809),(1535,9002875902464957423680),(1537,4685765761137155350569),(1539,11364032118995359801380),(1551,11806479210458210877469),(1562,118209782374532),(1563,37783433354935644885319712),(1564,1220636),(1569,12147925020),(1573,117659019255848),(1574,12148088992),(1575,824257694701199412),(1583,4612122903329330618397),(1584,58493130969887786238063657035741003806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2469152 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x175c511821100a1 0x91c15e83370202 0x14b40e28007004a 0xf9c01183890896) (w 0x1fc417680010452 0x1441388b10042 0x173c4278b268003 0x542148159044e)) (q (w 0x19c52182150b42 0x34a000c0010046 0x136411980030486 0x1fc441f824904ea) (w 0x40028869104e 0x1fc426c889f06d2 0x125c3bc40038002 0x1eb4434800305be))) (q (q (w 0x1441388b110f6 0xe3f880010042 0xb2459d8b6b052d 0x10419b8599002b) (w 0xc3f880010492 0xb8c13a80148047 0xb2419b840b0e8e 0xc011883f05ee)) (q (w 0x136458b889e807f 0x20fc0d2803f02be 0x400282c90046 0xba001c0030042) (w 0x227c13e86090136 0xc26c85990486 0xefa001c0010fe2 0x4da011c2b30682)))) (q (q (q (w 0x7540f3824b0382 0x25dc39e402f846e 0x2c08a84cb01fe 0x2441a082e3037e) (w 0x79c01781c10116 0x21541598067046e 0x77c16082dd18be 0x22c441f84d9113e)) (q (w 0x400187ad10f6 0x33406580c910d2 0xbe00288270042 0x246c00581030749) (w 0xb2c1d380970326 0x1c743ba8c1f0916 0x8dc38088d10e96 0xacc3d6887b0006))) (q (q (w 0xb040108c5f10aa 0x21a445884d9113e 0xfe0008005104e 0xfc356802f03e5) (w 0x1401088271162 0x932017c83f10d2 0x1a5436180f90422 0xfe17781d503b2)) (q (w 0x25c460f82c70595 0xfa020c71d0eea 0x1ab40f980cb019a 0x13640ff804111a2) (w 0x8dc1c4883f005e 0x22c4010800300ce 0x21a400087ad10f6 0x40998005104e))))) (q (q (q (q (w 0xc5c052402f8006 0x13f416c82fb10aa 0x84001800101c2 0xfe00288b1104e) (w 0x8c30a8623002d 0xc7c360890b012a 0xfc0af82e70592 0x22c4002802101c2)) (q (w 0x122002c02f0006 0x14001805d09b2 0x1b401f40058002 0x1445880010006) (w 0x21c08381468003 0x166c00040038336 0x5e31c8270800b 0x1812010c26b03ad))) (q (q (w 0x12c17683450a62 0x8e00081cf0b2a 0x4011800507b9 0x12c1a285468047) (w 0x7d4158402f85da 0x66c0438094807f 0x2b7451440418386 0x1654017404980ce)) (q (w 0x8e0008023039e 0xc642a681950099 0x6ec10983350666 0x712017c3350d9e) (w 0xbc01140518406 0x84c1a28042805f 0x122011c02f0046 0x5bc047402f837a)))) (q (q (q (w 0x2f6c05b4043857e 0x6ac0204049812a 0x14e2cd87e28083 0x1761cf80e702d5) (w 0x14cc08c897706e5 0x16540258c4b0516 0x18601180050002 0x1f8417f83cb0891)) (q (w 0xe741de8a77086e 0x18e43c487e500ba 0x39c02c8a6f0fbe 0xe020800280bb) (w 0x2192020c04b0a65 0x13642ca80658502 0x1b64ce879a80d3 0x1ce01180690001))) (q (q (w 0x1204001407580c2 0xb9203dc1c31872 0xfac0a440878a26 0xc0088286811f) (w 0xe61c88170386 0x4627e83830cd1 0x844068805b0495 0x12c2fb80b905f2)) (q (w 0x77c439405b8466 0x76c02d80cf0123 0x7cc26c81d503ca 0x236c381804511ae) (w 0xca400e876f0ef2 0x9cc20e805e80b7 0x23ec02088508127 0x13d461c84d900f6)))))) (q (q (q (q (q (w 0x16c4eb86690083 0x23203dc01d05ba 0x1ec04bc4d9004e 0x1d040478c6080f7) (w 0x104047c44d08f6 0x1b1c26c80910286 0x236c3a5871d008a 0x2bcc37c870111a2)) (q (w 0xca4177805b03e6 0x12242dc85b5003a 0x12c03d85b30c02 0x1ec2b5809705ba) (w 0x161441040418b2a 0xc40b839d077a 0x1e4411d881b086e 0x165411b803f0082))) (q (q (w 0x2c05080868007 0x11460f83a7091a 0x24446d87210e96 0x13643b787790eee) (w 0x8cc11b81b30022 0xcac15983290096 0x244047404198be 0x136402286c715e6)) (q (w 0x236c3a5871d0eea 0x122437c870111a2 0x16e42b5860103e6 0xbbc02085b30b6a) (w 0x13f42ca804b0652 0x13a020c0970706 0x144c064800b1576 0x28404c82e502a2)))) (q (q (q (w 0xe0c0cc84fd0466 0x1e442f487988017 0xa7c00584ee80b7 0x307c363800b874e) (w 0x1ddc39083ed0e96 0xe0c0d980110ef2 0x53c05e81288023 0xfd4165809902a2)) (q (w 0x1c841f68c1f0d8e 0x2bcc62f819909fa 0xecc499407b8706 0xb9428d817b0d8e) (w 0x1b343a0807b0e9e 0x2bcc4a08447089a 0x1ee27e84d90706 0x307c363800b07e9))) (q (q (w 0x1ddc39083ed0e96 0x1364048807b0ef2 0x16d42dc86010912 0x317c02d80110b66) (w 0x66402582dd046e 0x162c11d400b8706 0xb7400180410016 0x18401180010b2a)) (q (w 0x16540c5400380ea 0x18401180010006 0xd41e088028007 0x67c04a400b844e) (w 0x56c25c40118356 0x193c61b4035989a 0x31c0d440418752 0x1f3c0ad89ca80b7))))) (q (q (q (q (w 0x1ee62689790972 0x78c17780930509 0x2cca043c0970b76 0x16c04385950502) (w 0x56c42589ca810f 0x25e40c881cb0082 0x16ec1948067189a 0x310c1db86390702)) (q (w 0x8c0018075010e 0xedc03d80610002 0x1d40438c430c72 0x18400080230006) (w 0x31342c380108083 0x21c02080670212 0x1d403080030002 0x2c9c3b640118046))) (q (q (w 0x2020c21f060e 0xc0308023010e 0x17340c282a080eb 0x93c045849b154e) (w 0x1542ab81bf0746 0x313405a817f0396 0x15603380e70c72 0x184001801100ea)) (q (w 0xe03080730046 0x52008c5950001 0x8cc11283350d9e 0x18600180110096) (w 0x5429982e71895 0x8c03086270096 0x42cd80030022 0x1d1c169807e8007)))) (q (q (q (w 0x8e073801594a2 0x51c04e84eb1225 0x82c01880370222 0xc845b1831d0602) (w 0xc61cd81ad1886 0xde1de84f102c5 0x69400c83c302bd 0x21b200cc22902b2)) (q (w 0x1632030c0030026 0x10410785cf0202 0x1060ac880300ce 0x1840d6806b0fe9) (w 0x9f401b848680e7 0x1ce0028072806f 0x2340ba80270f11 0x23ac0b9802d09b2))) (q (q (w 0x1d4408587790e06 0x261c3ba85bb03c6 0x1cc0018001070e 0x5cc20e83ce805b) (w 0x166c01680010006 0x1702016c00100e6 0x1ce0d484d9004e 0x166c0d6806b0fb9)) (q (w 0x1ae01680730002 0x8a40e2826f0921 0x170417680410352 0xb4020c0010b2a) (w 0xec504402d80d6 0x19c17380150696 0x16542cd87f500d7 0xb3a03ac0610002))))))) (q (q (q (q (q (q (w 0x23426c8027804e 0xb7c3bc870311d6 0x1d400081e30006 0x1ac2e04075805a) (w 0x1d400080730b2a 0xf14021802e80d7 0x4e41d383c700fa 0x3cc173884302be)) (q (w 0xb4500838500de 0x1ac001801310da 0x9ac19c825c805f 0x107406484b70087) (w 0x166c0f181730636 0xe144c387790e06 0xc00085950056 0x4e41a8860480e7))) (q (q (w 0x3cc173815f0c0e 0x1cc11480190fbe 0x1de4492870311d6 0x16544c3859b0ede) (w 0x78c0358003005e 0x10401683850002 0x3fc08a401980d6 0x13643fa88a30dc6)) (q (w 0xe6c621831d035a 0xca430e80d6805b 0x42cd802c805f 0xd2016c01900c2) (w 0xd662183b70c72 0x401a859b00b1 0x2b44055878e806b 0x95418e876f0886)))) (q (q (q (w 0x2ffc5868b650bd6 0x29bc31c80030002 0xed429d89f88083 0x1dbc3ef89251106) (w 0x1040c08b0d0b36 0x310c001800114de 0xb400c80350022 0x17ac3cd84ba805b)) (q (w 0xc740f58639076e 0x106621839b006b 0xb402086390061 0x1b8c504402d8032) (w 0x228c033811701fe 0x18417380e709b2 0x2e543ef40318032 0xc4500404180b2))) (q (q (w 0x458e80528063 0x166c02040538006 0x18e402a805300d7 0x165401140538002) (w 0x99a011c0530002 0x1643f689cb0c56 0xc00084d90b36 0xc401180010b2a)) (q (w 0x712011c019005a 0x4028802d8482 0xc011801310da 0x4401182c28063) (w 0x2d741d640518032 0x1442cd83dc80a7 0x16202ac0010046 0x174408f801b0b2e))))) (q (q (q (q (w 0x144c4fc866d074e 0x6ec32482ed000e 0xe2c4c3876f124a 0x14402a82290622) (w 0xc400180230032 0xf400a40078002 0x208a00ac58f0442 0xb43fa401983be)) (q (w 0x6e001801310da 0x8e1ea825f0575 0x48c341806d0b41 0xc600382dd00ce) (w 0x12442380770b89 0x4d412c85bf07ca 0x2594240895d08f2 0x2ecc20a88630672))) (q (q (w 0x7e401586db124a 0x1e40088a830af6 0x4418881905de 0x1c2c5800305ba) (w 0x1684214842105da 0x1714024403d80ce 0x1dc23c85bf07ca 0x208419c89650cba)) (q (w 0x205c2c2828701f6 0x8ec40d8791086e 0x105406a842105da 0xf42c585950af6) (w 0x6c001802d0062 0x10a400382dd0002 0xcaa028c0670b42 0x144c27882d50b8a)))) (q (q (q (w 0x2541d6804900e2 0x11e409a85bf07ca 0xce44b2848112ba 0x14400e802b0836) (w 0x16542bd841501aa 0x16842108429007a 0xc41768067042a 0xc00082dd005a)) (q (w 0x117a016c01b000e 0xbb40008595004a 0x1f8c1148007066e 0xebc4194025805a) (w 0xc60008003055e 0x1be42df892500a5 0x15ac300847d04d2 0x192c27c84ff0b66))) (q (q (w 0xc3248a450da2 0x8a01ec0010b2a 0x203a011c269045e 0x11ac0fe81dd010a) (w 0x19c415481250772 0x1c2df83ad0a26 0xf9c17680030c92 0x12638180010b2a)) (q (w 0x12401480230fbd 0xf43b78779124a 0x42ca87e5000e 0xc17680310fc2) (w 0xf243d340238f12 0x30e41e7810f0386 0x1c01887e10046 0x268c176801b0f12)))))) (q (q (q (q (q (w 0x42ca802b0086 0xc1f3802d0fba 0xd643f04023804a 0x2b1416a828904fe) (w 0x17ec289818f0312 0xa441d687a704ba 0x8c29881a7010a 0x268c2ca802b0086)) (q (w 0x1c00180010fba 0x941f382ed0036 0x16542c24023805a 0x5ac21b80210fc2) (w 0x16431c80e70082 0x1f943c480250046 0x1c000801b005a 0x35407e84d28037))) (q (q (w 0x6e002801a8043 0x39c49380170639 0x282200bc6390732 0x54411402385b2) (w 0x6dc48340158fba 0x6c01b8002804b 0x1c0d6800f1872 0x3c04087ec801f)) (q (w 0x44002801b09b2 0x6c26c8090801f 0xfc26c80188023 0x1f7200cc01b000e) (w 0x3c00387e300ba 0x6600780610032 0xed40f989b704d9 0xac140883a8057)))) (q (q (q (w 0x17642e884d900ca 0xc00d8397000e 0x11d43f6402b80c2 0x1f7c1da81f309b2) (w 0xc2b5802b0fc6 0x18400085b30036 0x25a015c00f0032 0x1de446d80450052)) (q (w 0xc00e8b830ede 0x6c00080690036 0xac007801900c2 0x2e0c0148778805b) (w 0x1f8c3ef8789003a 0xc0158019005a 0x42cd800f00c2 0x6a00cc0010b2a))) (q (q (w 0x25c167402989b2 0x64194801b0002 0xfc00287e48033 0x25a002c019000e) (w 0x166c0cb87e505de 0x4c002881b003a 0x64208841310ba 0x6c0018001001e)) (q (w 0xc0178082800b 0x165400a400f8036 0x166c00380170002 0x5600d800109b2) (w 0xc8c18089790809 0x1c3f181f50296 0x166c40c863901ce 0x5426c88650942))))) (q (q (q (q (w 0x8a00ac01b0002 0x77c45184af03aa 0x6c26c8005000e 0x249400740178006) (w 0x2454187e111b6 0x1e243f684fd0712 0x1c00080170fea 0xc00d84d9000a)) (q (w 0x13f4004400f85de 0x1c00188a30f4a 0x1fd2004c0050036 0x86c0ef8a071506) (w 0x194c1dd80090942 0x3c1b282fb0656 0x136400280070002 0x165417780030036))) (q (q (w 0x5400d808d0002 0xa02004c0010b36 0x42cd87e30b2a 0x6c00484d910ca) (w 0x6c2cd80a88013 0x1aa007c0090002 0x1c000863904ae 0x2c0a240158652)) (q (w 0x5440c8159000e 0x42ca800f0012 0x1458e801a800f 0x6a001c0030026) (w 0xa40138003011a 0x1a001c01b0002 0x1f942ca80030022 0xc00380010b36)))) (q (q (q (w 0x9f41de8b788003 0x3a414b40038002 0xe4023804b0592 0x6bc00040058002) (w 0x261bb8000800f 0x208a005c0bb0001 0x157a001c4d90006 0xe2c392876f124a)) (q (w 0x136441184a10006 0x1c00086490072 0x22001c0050012 0x2001c0030352) (w 0x123c000400f894a 0x20aa001c0030023 0x8e2001c0030022 0x4e00086350946))) (q (q (w 0x560008c4f035d 0x109c00f89b10519 0xa00bc0010c6a 0x18d40004003802a) (w 0x662138000802b 0x200dc6370001 0x15dc000401d871e 0x9e21580008047)) (q (w 0x2014c5790001 0x2de4000402b8432 0xbe4d58000805b 0x2018c85f0001) (w 0x74c0004037829a 0xfe1af8000807b 0x201cc0390001 0x5dc000404192fa)))))))) (q (q (q (q (q (w 0x1164d880008087 0x2024c1ed0001 0x149c000400d801a 0x14e149800080a3) (w 0x200fc01f0001 0x152c000405589ee 0x1860f8800080bb 0x2032c0a70001)) (q (w 0x29b40004067840a 0x11e023800080d3 0xa000c2770001 0x5401440038022) (w 0x1ae32e805c8023 0x1dd436885b3003d 0xfc0ea88eb11a2 0x1a036c009070e))) (q (q (w 0x1b6001806d011a 0x136445182c50059 0x142016c06d000e 0x152006c00d040e) (w 0xb841a44051840e 0x1fb438180191206 0x16cc36884d90ef2 0xe1c2ef806f003e)) (q (w 0x82420a802880ab 0x1b443b78925053a 0x6ec019801f0b66 0x5401c80550042) (w 0x1924187806f02b2 0xb40018009070e 0xc64175804c8053 0xc1c116833d0452)))) (q (q (q (w 0x96c010805704f2 0xa40938089036e 0x8601685df02b2 0x75405280130acd) (w 0xfc02f804500a2 0x56400a80190bbe 0xe4023800b061e 0x32014c0070006)) (q (w 0x3600a8039008e 0x1fd460188590026 0xc3c00581450052 0x56401080090006) (w 0x1162009c039005a 0x128c128806b005e 0x23b46034021802a 0x17c2d981d50cd2))) (q (q (w 0x7e00c801f007e 0x32002c0130009 0x8cc01c800b0042 0x7c001800d861e) (w 0x1fd200fc00301ee 0x340b38a670016 0x7c421886d05de 0x2400980050006)) (q (w 0x3601d8208800b 0x5a002c005000d 0x124c027803f001a 0x8cc01c804b008e) (w 0x24001830f0016 0x1aba001c013000a 0xac49387350062 0x8a002c01b00b2))))) (q (q (q (q (w 0x74021802700ce 0x1141e982068013 0x30e40328047007a 0x3600580150032) (w 0x22009c5990005 0xd5c129400d801a 0x1914082875300c6 0xd42cc8004802f)) (q (w 0xc006839b1886 0x1c0c5cf808c800b 0x42006c2df0ef2 0x1f7439a800d00c2) (w 0xc06a80c90b32 0x1f84159805c801b 0x543ee873500a6 0x342cc82c10942))) (q (q (w 0xbc03280490032 0xc03480d50942 0x41461a8024801b 0xbc00680170c8a) (w 0x16002800f0942 0x14001804907a1 0xc0248c4a800b 0x160038013000a)) (q (w 0x1fb2006c05b0fb9 0x2e26c800b00d2 0x32007c0030b32 0x75401b4005800a) (w 0x35400080190082 0x241c5800501ca 0x3c2cc8c3909fa 0x39c00540018006)))) (w 0x1fd2000c0130002 0x166400180010092 0x70006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h56 h58 h59 h60 h64 h76 h92 h100 h106 h108 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2469152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4003,(R u1 Z3 1),(R u1 Z3 1)⟩,Z907,Z1652,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u7 Z306 7),Z4094,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1107,(R u101 (R u71 Z1988 71) 101),Z3261⟩,⟨(R u76 Z525 76),(R u121 Z1270 121),(R Z2351 u42 42),Z3569⟩,⟨(R u71 Z739 71),Z1515,(R u52 Z2598 52),Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,Z947,(R u106 (R u100 Z1749 100) 106),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),(R u121 (R u106 Z2093 106) 121),Z3325⟩,⟨Z605,(R Z1337 u92 92),Z2411,Z3619⟩,⟨Z787,(R Z1550 u126 126),(R u37 Z2710 37),Z3919⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,(R Z991 u28 28),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z3039 121)⟩,⟨(R u65 Z415 65),Z1187,Z2170,Z3412⟩,⟨Z652,(R Z1391 u92 92),Z2463,Z3752⟩,⟨Z811,Z1571,(R Z2776 u56 56),Z3962⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4068,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1054,Z1905,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u106 (R u76 Z479 76) 106),(R u120 Z1223 120),(R u37 Z2285 37),Z3503⟩,⟨Z700,Z1498,(R u121 Z2529 121),Z3830⟩,⟨Z879,Z1598,(R u120 Z2839 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,Z1656,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1116,Z2011,(R u120 Z3299 120)⟩,⟨Z535,(R u121 Z1277 121),(R u106 Z2366 106),Z3575⟩,⟨(R u71 Z746 71),Z1519,(R Z2641 u116 116),Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,(R u106 (R u100 Z1753 100) 106),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1149 7),(R u121 Z2106 121),Z3333⟩,⟨(R Z625 u5 5),Z1341,Z2418,Z3663⟩,⟨Z794,Z1554,(R u101 Z2736 101),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1018 u92 92) u116 116),(R u37 Z1875 37),(R u57 Z3106 57)⟩,⟨Z440,Z1199,(R Z2196 u59 59),Z3443⟩,⟨Z665,Z1461,Z2477,Z3759⟩,⟨(R u65 Z843 65),Z1583,(R u120 Z2791 120),Z3967⟩⟩,⟨⟨⟨Z261,Z4073,Z261,Z261⟩,Z1067,(R u101 Z1933 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z483,(R u120 Z1227 120),(R u101 Z2310 101),Z3522⟩,⟨Z704,Z1502,(R u52 Z2545 52),Z3861⟩,⟨Z891,Z1608,Z2850,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4015 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z330 71),Z4121,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,(R u100 Z2050 100),Z3317⟩,⟨(R (R u76 Z593 76) u92 92),(R Z1309 u28 28),(R Z2379 u126 126),Z3591⟩,⟨Z758,Z1529,(R Z2645 u116 116),Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,(R u106 Z1758 106),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z367 71),(R Z4156 u126 126),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u106 Z2161 106),Z3341⟩,⟨Z635,(R (R Z1364 u28 28) u59 59),Z2430,Z3690⟩,⟨Z798,Z1558,Z2748,Z3929⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R (R Z1022 u92 92) u116 116),(R u37 Z1885 37),(R u57 Z3116 57)⟩,⟨(R u76 Z467 76),(R u120 Z1212 120),(R Z2219 u108 108),Z3454⟩,⟨Z678,Z1487,(R Z2486 u108 108),Z3778⟩,⟨(R u65 Z853 65),Z1588,Z2806,Z3973⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,Z1076,(R u101 Z1938 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z493,(R u57 Z1242 57),(R u101 Z2317 101),Z3530⟩,⟨(R u7 Z713 7),Z1507,Z2586,Z3874⟩,⟨Z897,(R (R Z1629 u28 28) u64 64),(R u120 Z2889 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,(R u101 (R u65 Z1703 65) 101),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z337 7),Z4130,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1129,(R u100 Z2055 100),Z3321⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R Z1313 u58 58),Z2401,Z3614⟩,⟨Z774,Z1537,(R u60 (R u52 Z2656 52) 60),Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u100 Z1845 100),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z387,(R Z4167 u126 126),Z387,Z387⟩,(R u71 Z1175 71),(R (R u106 Z2166 106) u108 108),Z3385⟩,⟨Z644,Z1384,(R u44 Z2436 44),Z3727⟩,⟨(R u76 Z802 76),Z1563,Z2770,Z3937⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4063 u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1032,(R u101 Z1898 101),(R u121 Z3144 121)⟩,⟨(R u106 Z473 106),Z1219,(R u60 (R u44 Z2229 44) 60),Z3469⟩,⟨Z688,Z1494,(R u121 Z2516 121),Z3822⟩,⟨Z869,Z1592,(R u120 Z2833 120),Z3979⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1097,(R u37 (R u7 Z1962 7) 37),Z3257⟩,⟨(R Z515 u12 12),(R u57 Z1251 57),Z2339,Z3563⟩,⟨(R u7 Z722 7),Z1511,(R Z2591 u116 116),Z3879⟩,⟨Z903,Z1635,(R u120 Z2899 120),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,(R u1 Z5 1),(R u1 Z5 1)⟩,Z908,(R Z1653 u92 92),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z315 7),(R Z4099 u126 126),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1108,(R u101 (R u71 Z1997 71) 101),Z3262⟩,⟨(R u76 Z526 76),(R u121 Z1271 121),(R u106 Z2356 106),Z3570⟩,⟨(R u71 Z740 71),Z1516,(R u52 Z2601 52),Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,Z948,(R u100 Z1750 100),(R u121 Z2937 121)⟩,⟨⟨Z360,(R Z4145 u126 126),Z360,Z360⟩,(R u7 Z1141 7),(R u121 (R u106 Z2096 106) 121),Z3327⟩,⟨Z609,(R Z1338 u92 92),Z2412,Z3620⟩,⟨Z788,(R Z1551 u126 126),(R u37 Z2716 37),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4048 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z3040 121)⟩,⟨(R u65 Z418 65),Z1193,(R u44 Z2171 44),Z3424⟩,⟨Z656,(R Z1392 u92 92),Z2464,Z3754⟩,⟨(R u1 Z814 1),Z1580,(R u120 Z2780 120),Z3963⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4069,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1058,(R u37 Z1910 37),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u76 Z480 76),(R u120 Z1224 120),Z2299,Z3506⟩,⟨Z701,Z1499,(R u121 Z2532 121),Z3833⟩,⟨Z882,Z1603,(R u120 Z2841 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z913,(R Z1657 u92 92),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z321 71),Z4116,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1119,(R (R Z2032 u36 36) u56 56),Z3300⟩,⟨Z538,(R u121 Z1279 121),(R u106 Z2368 106),Z3578⟩,⟨(R u71 Z748 71),Z1520,(R Z2642 u116 116),Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,(R u100 Z1754 100),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z364 71),(R Z4151 u126 126),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),(R u121 Z2109 121),Z3335⟩,⟨Z626,Z1355,Z2420,Z3665⟩,⟨(R u76 Z795 76),Z1555,(R u101 Z2738 101),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1019 u116 116),(R u37 Z1876 37),(R u57 Z3110 57)⟩,⟨Z446,(R Z1205 u56 56),Z2214,Z3446⟩,⟨Z673,Z1467,(R Z2482 u108 108),Z3762⟩,⟨(R u65 Z845 65),Z1584,(R u120 Z2792 120),Z3969⟩⟩,⟨⟨⟨Z264,Z4074,Z264,Z264⟩,(R Z1072 u69 69),(R u101 Z1934 101),Z3211⟩,⟨(R u106 Z484 106),(R u120 Z1228 120),(R u101 Z2311 101),Z3524⟩,⟨Z705,Z1504,(R u52 Z2554 52),Z3866⟩,⟨Z892,Z1614,Z2858,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,(R u37 (R u1 Z1678 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z331 71),Z4122,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,Z2052,Z3318⟩,⟨(R (R u76 Z594 76) u108 108),(R (R Z1310 u28 28) u58 58),Z2382,Z3593⟩,⟨Z761,Z1531,Z2646,Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,Z1765,(R u121 Z2945 121)⟩,⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R u106 Z2163 106),Z3353⟩,⟨Z637,(R (R Z1365 u28 28) u59 59),Z2432,Z3699⟩,⟨Z799,Z1559,Z2753,Z3930⟩⟩,⟨⟨⟨Z153,Z4058,Z153,Z153⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57)⟩,⟨(R u76 Z469 76),Z1213,(R Z2220 u108 108),Z3455⟩,⟨Z679,Z1489,(R Z2487 u108 108),Z3780⟩,⟨Z859,Z1589,Z2817,Z3974⟩⟩,⟨⟨⟨Z290,Z4087,Z290,Z290⟩,Z1077,(R u101 Z1939 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z509,(R u57 Z1244 57),Z2325,Z3531⟩,⟨(R u7 Z714 7),Z1508,(R Z2588 u116 116),Z3875⟩,⟨Z899,(R Z1630 u64 64),(R u120 Z2893 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4020,(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,(R u101 (R u65 Z1704 65) 101),(R u121 Z2933 121)⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R u120 (R u100 Z2056 100) 120),Z3322⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),(R (R Z1314 u28 28) u58 58),Z2404,Z3615⟩,⟨Z778,Z1538,(R u60 (R u52 Z2662 52) 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u52 Z974 52),(R u100 Z1848 100),(R u121 Z3036 121)⟩,⟨(R u1 Z389 1),Z1177,(R (R u106 Z2167 106) u108 108),Z3388⟩,⟨(R Z647 u69 69),(R Z1388 u92 92),(R u44 Z2442 44),Z3732⟩,⟨(R u76 Z803 76),Z1566,Z2771,Z3938⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4064,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u121 Z3149 121)⟩,⟨(R u106 Z476 106),Z1220,(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z3488⟩,⟨Z694,Z1495,(R u121 Z2519 121),Z3823⟩,⟨Z873,Z1594,(R u120 Z2834 120),Z3980⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4091,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,(R u37 (R u7 Z1971 7) 37),Z3258⟩,⟨(R u76 Z520 76),(R u57 Z1253 57),Z2343,Z3564⟩,⟨(R u7 Z723 7),Z1512,Z2592,Z3880⟩,⟨Z904,Z1642,(R u120 Z2900 120),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,(R Z1654 u92 92),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u7 Z316 7),(R Z4100 u126 126),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1109,(R u101 (R u71 Z1999 71) 101),Z3263⟩,⟨(R u76 Z529 76),(R u121 Z1274 121),Z2359,Z3572⟩,⟨(R u71 Z742 71),Z1517,Z2639,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z950,(R u100 Z1751 100),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z361 71),Z4146,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1145 7),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨(R Z620 u5 5),Z1339,Z2414,Z3632⟩,⟨(R u76 Z790 76),(R Z1552 u126 126),(R u101 Z2729 101),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z3041 121)⟩,⟨(R u65 Z424 65),Z1194,(R u44 Z2174 44),Z3425⟩,⟨Z657,Z1393,Z2465,Z3756⟩,⟨(R u1 Z823 1),Z1581,(R u120 Z2783 120),Z3964⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4071,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1060,(R u37 Z1913 37),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u106 (R u76 Z481 76) 106),Z1225,(R u101 Z2304 101),Z3512⟩,⟨Z702,Z1500,Z2541,Z3841⟩,⟨Z884,Z1604,Z2843,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z914,(R Z1658 u92 92),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z327 71),Z4118,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,(R u100 Z2048 100),(R u120 Z3310 120)⟩,⟨Z545,(R u121 Z1280 121),Z2370,Z3579⟩,⟨(R u71 Z749 71),Z1527,(R Z2643 u116 116),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,(R u106 Z1755 106),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),(R u106 Z2148 106),Z3337⟩,⟨Z628,Z1358,Z2424,Z3666⟩,⟨(R u76 Z796 76),Z1556,(R u101 Z2742 101),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1020 u92 92) u116 116),(R u37 Z1879 37),(R u57 Z3111 57)⟩,⟨Z457,Z1209,(R Z2217 u108 108),Z3449⟩,⟨Z675,Z1469,(R Z2483 u108 108),Z3763⟩,⟨(R u65 Z847 65),Z1585,(R u120 Z2795 120),Z3970⟩⟩,⟨⟨⟨Z267,(R Z4077 u126 126),Z267,Z267⟩,(R Z1074 u69 69),(R u101 Z1936 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u106 Z485 106),Z1235,(R u101 Z2313 101),Z3527⟩,⟨(R u7 Z707 7),Z1505,(R Z2566 u58 58),Z3868⟩,⟨Z894,(R Z1627 u28 28),(R u120 Z2887 120),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u101 (R u65 Z1692 65) 101),(R u121 Z2930 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4128 u126 126),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1126,(R u120 Z2053 120),Z3319⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R (R Z1311 u28 28) u58 58),Z2388,Z3596⟩,⟨Z768,Z1532,(R u60 (R u52 Z2649 52) 60),Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u100 Z1799 100),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u71 Z369 71),(R Z4160 u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R (R u106 Z2164 106) u108 108),Z3382⟩,⟨Z638,(R (R Z1366 u28 28) u59 59),Z2434,Z3722⟩,⟨Z800,Z1560,Z2758,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4059,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1025,(R u101 Z1891 101),(R u121 Z3142 121)⟩,⟨(R u106 (R u76 Z470 76) 106),(R u120 Z1215 120),(R Z2221 u108 108),Z3456⟩,⟨Z680,Z1490,(R u57 Z2490 57),Z3810⟩,⟨Z864,Z1590,Z2824,Z3975⟩⟩,⟨⟨⟨Z293,Z4088,Z293,Z293⟩,Z1080,(R u101 Z1940 101),Z3246⟩,⟨Z512,(R u57 Z1245 57),Z2329,Z3534⟩,⟨(R u7 Z716 7),Z1509,(R Z2589 u116 116),Z3876⟩,⟨Z901,(R (R Z1632 u28 28) u64 64),(R u120 Z2894 120),(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1712,(R u121 Z2934 121)⟩,⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R u120 Z2057 120),Z3323⟩,⟨Z599,(R Z1335 u92 92),Z2408,Z3616⟩,⟨(R Z780 u12 12),Z1540,Z2700,Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u52 Z977 52),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z3037 121)⟩,⟨(R u1 Z392 1),Z1182,(R u106 Z2168 106),Z3390⟩,⟨(R Z649 u69 69),(R Z1389 u92 92),(R u44 Z2448 44),Z3733⟩,⟨Z804,Z1568,Z2773,Z3960⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4065,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R Z1049 u5 5),(R u101 Z1901 101),(R u121 Z3150 121)⟩,⟨(R u76 Z477 76),(R u120 Z1221 120),Z2276,Z3500⟩,⟨Z696,Z1496,(R u121 Z2523 121),Z3824⟩,⟨Z875,Z1595,(R u120 Z2836 120),Z3981⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4092,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1103,(R u37 (R u7 Z1973 7) 37),Z3259⟩,⟨(R u76 Z522 76),(R u121 Z1265 121),Z2345,Z3566⟩,⟨(R u71 Z733 71),Z1513,(R Z2593 u116 116),Z3881⟩,⟨Z905,Z1646,(R u120 (R Z2906 u116 116) 120),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4007,(R u1 Z7 1),(R u1 Z7 1)⟩,Z910,(R Z1655 u92 92),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4101,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1110,(R u101 (R u71 Z2000 71) 101),(R u120 Z3298 120)⟩,⟨Z531,(R u121 Z1276 121),(R u106 Z2362 106),Z3574⟩,⟨(R u71 Z745 71),Z1518,Z2640,Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,(R u106 (R u100 Z1752 100) 106),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u121 Z2102 121),Z3331⟩,⟨(R Z621 u5 5),(R Z1340 u92 92),Z2415,Z3661⟩,⟨(R u76 Z791 76),Z1553,(R u101 Z2734 101),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1017 u92 92),(R u37 Z1873 37),Z3105⟩,⟨Z436,Z1196,(R u44 Z2177 44),Z3427⟩,⟨Z661,Z1447,Z2475,Z3757⟩,⟨(R u65 Z840 65),Z1582,Z2786,Z3965⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4072,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1064,(R u101 Z1932 101),(R Z3183 u58 58)⟩,⟨(R u106 (R u76 Z482 76) 106),(R u120 Z1226 120),(R u101 Z2307 101),Z3519⟩,⟨Z703,Z1501,(R u52 Z2542 52),Z3854⟩,⟨Z887,Z1606,Z2845,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z915,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z328 71),Z4120,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,(R u120 (R u100 Z2049 100) 120),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u76 Z574 76),Z1288,(R u106 Z2373 106),Z3589⟩,⟨(R u71 Z751 71),Z1528,(R Z2644 u116 116),Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u106 Z1756 106),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),(R u106 Z2160 106),Z3339⟩,⟨Z631,(R (R Z1363 u28 28) u59 59),Z2427,Z3670⟩,⟨(R u76 Z797 76),Z1557,(R u101 Z2745 101),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1021 u92 92) u116 116),(R u37 Z1880 37),(R u57 Z3112 57)⟩,⟨(R (R Z462 u12 12) u42 42),Z1210,(R Z2218 u108 108),Z3452⟩,⟨Z676,Z1470,(R Z2484 u108 108),Z3764⟩,⟨(R u65 Z849 65),Z1586,(R Z2804 u126 126),Z3972⟩⟩,⟨⟨⟨Z285,Z4078,Z285,Z285⟩,(R Z1075 u69 69),(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u106 Z486 106),(R u57 Z1239 57),(R u101 Z2316 101),Z3528⟩,⟨(R u7 Z710 7),Z1506,Z2577,Z3873⟩,⟨Z895,(R (R Z1628 u28 28) u64 64),(R u120 Z2888 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u101 (R u65 Z1698 65) 101),(R u121 Z2931 121)⟩,⟨⟨Z334,(R Z4129 u126 126),Z334,Z334⟩,Z1128,(R u120 (R u100 Z2054 100) 120),Z3320⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R (R Z1312 u28 28) u58 58),Z2394,Z3613⟩,⟨Z772,Z1534,(R u52 Z2651 52),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1817,(R u121 Z2981 121)⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u71 Z1174 71),(R (R u106 Z2165 106) u108 108),Z3384⟩,⟨Z641,Z1378,Z2435,Z3726⟩,⟨(R u76 Z801 76),Z1562,Z2762,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4060,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1028,(R u101 Z1892 101),(R u121 Z3143 121)⟩,⟨Z472,(R u120 Z1217 120),Z2222,Z3458⟩,⟨Z682,Z1493,(R u57 Z2493 57),Z3820⟩,⟨Z866,Z1591,(R Z2829 u56 56),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4089,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1089,Z1957,Z3247⟩,⟨(R Z514 u12 12),(R u57 Z1248 57),Z2332,Z3545⟩,⟨(R u7 Z720 7),Z1510,(R Z2590 u116 116),Z3878⟩,⟨Z902,Z1634,(R u120 Z2895 120),Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,Z4023,Z35,Z35⟩,Z945,(R (R Z1734 u36 36) u42 42),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R Z2086 u42 42),Z3324⟩,⟨Z602,(R Z1336 u92 92),Z2409,Z3618⟩,⟨(R u76 Z785 76),Z1543,(R u37 Z2703 37),Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u52 Z983 52),(R (R u100 Z1867 100) u116 116),(R u121 Z3038 121)⟩,⟨(R u1 Z398 1),Z1184,(R (R u106 Z2169 106) u108 108),Z3397⟩,⟨(R Z651 u69 69),(R Z1390 u92 92),(R Z2459 u64 64),Z3746⟩,⟨Z808,Z1569,(R Z2774 u56 56),Z3961⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4066,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1051,(R u101 (R Z1904 u69 69) 101),(R Z3155 u126 126)⟩,⟨(R u76 Z478 76),Z1222,(R u37 Z2278 37),Z3501⟩,⟨Z699,Z1497,(R u121 Z2525 121),Z3825⟩,⟨Z878,Z1597,(R u120 Z2837 120),Z3982⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4093,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1105,(R u37 (R u7 Z1974 7) 37),Z3260⟩,⟨(R u76 Z523 76),(R u121 Z1268 121),Z2349,Z3568⟩,⟨(R u71 Z736 71),Z1514,Z2594,Z3882⟩,⟨Z906,Z1647,(R u120 (R Z2907 u116 116) 120),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
