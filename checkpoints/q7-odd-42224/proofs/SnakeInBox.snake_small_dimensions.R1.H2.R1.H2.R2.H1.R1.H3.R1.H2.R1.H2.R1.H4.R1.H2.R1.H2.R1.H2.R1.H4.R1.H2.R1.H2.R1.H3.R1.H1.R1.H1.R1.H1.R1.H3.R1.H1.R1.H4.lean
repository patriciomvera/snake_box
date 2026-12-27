import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 9445746397716005191888) (lf 3211601)) (node (lf 5435957257) (lf 69823350956063) (lf 7584194637) (lf 16107044871)) (node (lf 123705863938193) (lf 7315529805) (lf 15168323762) (lf 126455380754476)) (node (lf 129205167055019) (lf 1728711) (lf 3211529) (lf 136352864600136))) (node (node (lf 11074084997) (lf 828761849185206420) (lf 7315431461) (lf 3408225)) (node (lf 46731190542357) (lf 1614019) (lf 1135039063399170220) (lf 15435874328)) (node (lf 2751766563) (lf 909391) (lf 1711436586065690716) (lf 136351522422836)) (node (lf 1062946280693907620) (lf 14832853203) (lf 3490073) (lf 123159530176596))) (node (node (lf 79791760605864921497911300) (lf 105015911211163) (lf 8121016393) (lf 3359091)) (node (lf 10404224882845128286226) (lf 15503794375) (lf 140203773452463) (lf 123155772080156)) (node (lf 810742502202319010) (lf 123709085556881) (lf 141304358756543) (lf 1597504)) (node (lf 11745452199) (lf 123709890977949) (lf 3309873) (lf 138554572243056))) (node (node (lf 918820095555379332) (lf 8389091357) (lf 7449960491) (lf 3359103)) (node (lf 990878240020267148) (lf 876623) (lf 9445818464107209818288) (lf 123156577386536)) (node (lf 101716705222823) (lf 1531274456545771588) (lf 1157564759124410592) (lf 15033172035)) (node (lf 91882494582086001678942224) (lf 1826911) (lf 3375425) (lf 91882494582086001678942224)))) (node (node (node (lf 1335429) (lf 1482931) (lf 9445746396616225063072) (lf 3424597)) (node (lf 10805715081) (lf 12819325103) (lf 7315497005) (lf 11274616856)) (node (lf 2885984291) (lf 100344827939109294114897932) (lf 2039929) (lf 139649520484396)) (node (lf 1417261) (lf 14564368585) (lf 3326221) (lf 14228774996))) (node (node (lf 13221601413) (lf 1564857) (lf 131407143526567) (lf 3514795)) (node (lf 99516339626117) (lf 1613893) (lf 69826572574767) (lf 17046683672)) (node (lf 3557105701) (lf 1958095) (lf 16980476124) (lf 13087752250)) (node (lf 1062946280693858444) (lf 14698569883) (lf 3277083) (lf 138552693194836))) (node (node (lf 110512261177481) (lf 104466155389082) (lf 925769) (lf 3408249)) (node (lf 14631256219) (lf 12101424440460528091144) (lf 9372022478413690945710) (lf 138548935098396)) (node (lf 810742502202318980) (lf 132505178546321) (lf 140203706269886) (lf 14227767360)) (node (lf 16040452263) (lf 139103322218709) (lf 3506485) (lf 139654889193596))) (node (node (lf 647199) (lf 4362444829) (lf 15906726059) (lf 3506559)) (node (lf 35736342749209) (lf 1679555) (lf 974931) (lf 138549740404776)) (node (lf 828755251310133384) (lf 1531274456545656852) (lf 3187075) (lf 16107724912)) (node (lf 97318390276241) (lf 15101321435) (lf 3506497) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 1466531) (lf 15504007331) (lf 3391835)) (node (lf 14027071633) (lf 139650796044462) (lf 139104396091597) (lf 524312)) (node (lf 11476967587) (lf 15906480325) (lf 17181909176) (lf 13087703092)) (node (lf 90673421184014633310388236) (lf 16711885001) (lf 3260687) (lf 16107044943))) (node (node (lf 7231862348606289805445) (lf 12416622761) (lf 130857387475110) (lf 3359083)) (node (lf 98966516703364) (lf 5704818693) (lf 69826438291503) (lf 102265050841116)) (node (lf 88253503491431971867082756) (lf 53331750395921) (lf 69826438225983) (lf 116560715481146)) (node (lf 4228243499) (lf 53332555767885) (lf 3408169) (lf 136354475212896))) (node (node (lf 9887797121270329483268) (lf 4362559533) (lf 598057) (lf 3539321)) (node (lf 121506840682651) (lf 936859236700815496) (lf 7583965233) (lf 102265856147496)) (node (lf 11745435815) (lf 6107603027) (lf 141304358969585) (lf 16643981376)) (node (lf 35737416622121) (lf 139103322218653) (lf 3506491) (lf 35737416622121))) (node (node (lf 1695889) (lf 8389042221) (lf 1071986469458690218) (lf 11274616839)) (node (lf 35736342732825) (lf 1925327) (lf 1007667) (lf 11543248940)) (node (lf 25841543503907) (lf 972894631594852500) (lf 3285391) (lf 16913031292)) (node (lf 797232803100295312) (lf 1843297) (lf 3162443) (lf 797232803100295312)))) (node (node (node (lf 4630618117) (lf 3557072917) (lf 6644342821) (lf 3277151)) (node (lf 46730922074131) (lf 1597507) (lf 1135039063399416012) (lf 647192)) (node (lf 15235113123) (lf 15906480269) (lf 8523833451) (lf 116560312827956)) (node (lf 95119232770189) (lf 1794139) (lf 3375385) (lf 16912449615))) (node (node (lf 22541666164741) (lf 136351858458792) (lf 843817) (lf 3309935)) (node (lf 153933305774088) (lf 117111747289221) (lf 140203907735783) (lf 109961632350236)) (node (lf 99517413531813) (lf 101553901283135817486237712) (lf 14093884496544365527102) (lf 136351925076026)) (node (lf 11879702699) (lf 68725718556701) (lf 3391789) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 3959857181) (lf 8120770601) (lf 3391869)) (node (lf 121506572181645) (lf 647245) (lf 141303419347153) (lf 109962437656616)) (node (lf 1384489) (lf 1794259) (lf 141304224751841) (lf 1597519)) (node (lf 62126769446957) (lf 139103053652125) (lf 3309885) (lf 62126769446957))) (node (node (lf 1140957193) (lf 11658900732827557789724) (lf 62129722712109) (lf 1597447)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 13651140118577370775602) (lf 11543371820)) (node (lf 102815948431523) (lf 1777875) (lf 3449251) (lf 116561655005256)) (node (lf 1080961228892078224) (lf 1585320401457348640) (lf 3342667) (lf 1080961228892078224))))) (node (node (node (node (lf 155655) (lf 3959840803) (lf 8302034753247350751392) (lf 3342673)) (node (lf 5436219409) (lf 69823216705583) (lf 68727060930637) (lf 16643981319)) (node (lf 10805805200) (lf 5436448781) (lf 8523817079) (lf 131952938975276)) (node (lf 129205167022243) (lf 1827015) (lf 3326217) (lf 138551887888456))) (node (node (lf 13221568645) (lf 99517749035156) (lf 1603340847549022244) (lf 3440993)) (node (lf 46730922074117) (lf 1630403) (lf 1957999) (lf 16107044888)) (node (lf 3020202019) (lf 1712335) (lf 140754468831452) (lf 138550545711156)) (node (lf 8707655931444491223180) (lf 14832853147) (lf 3522841) (lf 126458065109076))) (node (node (lf 92918464454789) (lf 855786745484361882) (lf 8121016361) (lf 3391859)) (node (lf 10404368998033204142098) (lf 1035941177416278210) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 774711505958748292) (lf 132505178579089) (lf 140754603065566) (lf 13422362688)) (node (lf 12819226795) (lf 139103053766869) (lf 3309875) (lf 139654083887216))) (node (node (lf 918828891648401540) (lf 4362510381) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 990879889489035404) (lf 876611) (lf 1153054011731607728) (lf 126455112319016)) (node (lf 6789194545579406164104) (lf 1531274456545771540) (lf 1157564759124345056) (lf 15033983072)) (node (lf 97318524526761) (lf 69825498701915) (lf 3408193) (lf 97318524526761)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 876643) (lf 3490133)) (node (lf 11879456905) (lf 17114325179) (lf 139104396091627) (lf 11543085080)) (node (lf 3422855203) (lf 14832771277) (lf 25233924214) (lf 102266661453876)) (node (lf 3288703013) (lf 16711885013) (lf 3162383) (lf 15033172047))) (node (node (lf 11074183301) (lf 1515687) (lf 130857387704518) (lf 3539297)) (node (lf 117108525670533) (lf 46734412161093) (lf 69826438324327) (lf 92369446043676)) (node (lf 2751766533) (lf 1712209) (lf 140754468831452) (lf 109963645616186)) (node (lf 1433647) (lf 999920078253867162) (lf 3391773) (lf 139652204838996))) (node (node (lf 92368641532036) (lf 102816283967642) (lf 925737) (lf 3424633)) (node (lf 1286173) (lf 119311039013061) (lf 1974385) (lf 139648446742556)) (node (lf 1368103) (lf 132506252353681) (lf 141304359002361) (lf 15033172032)) (node (lf 16040583343) (lf 123709890928797) (lf 3522869) (lf 16040583343))) (node (node (lf 647215) (lf 8389140525) (lf 16040943843) (lf 3539327)) (node (lf 53328528793625) (lf 1794253) (lf 974899) (lf 139649252048936)) (node (lf 828759099802173576) (lf 121510330785941) (lf 3195139) (lf 16643981379)) (node (lf 132503030833321) (lf 17114603743) (lf 3522881) (lf 132503030833321)))) (node (node (node (lf 1409359877) (lf 12550824099) (lf 15772442787) (lf 3244381)) (node (lf 14027202705) (lf 4362592305) (lf 139104396091565) (lf 548888)) (node (lf 12013838499) (lf 13758931085) (lf 140754200232120) (lf 109963242962996)) (node (lf 97318390292645) (lf 123709622493385) (lf 3293455) (lf 16107823216))) (node (node (lf 73735) (lf 16711622837) (lf 1071983720075411622) (lf 3391851)) (node (lf 116558702747780) (lf 117111747322053) (lf 110620845065368920025317422) (lf 10469507100)) (node (lf 95119098552483) (lf 62128917192777) (lf 14093884496544902529118) (lf 123157785346106)) (node (lf 7449468971) (lf 68725987057749) (lf 3457321) (lf 138553498501216))) (node (node (lf 86321394720901) (lf 4362559517) (lf 8121098313) (lf 3187075)) (node (lf 86322065875085) (lf 972888033719779464) (lf 13577312605488510795824) (lf 11274813480)) (node (lf 15503532199) (lf 5704933395) (lf 141304358969569) (lf 16912449600)) (node (lf 62126769446959) (lf 139103053717709) (lf 3195197) (lf 62126769446959))) (node (node (lf 1695919) (lf 8389042205) (lf 1941613) (lf 11543085063)) (node (lf 53328528777241) (lf 1794243) (lf 811091) (lf 11543273516)) (node (lf 58826892337187) (lf 990909030104334484) (lf 3293443) (lf 17047249022)) (node (lf 1080961229026328744) (lf 53332690051153) (lf 3195211) (lf 1080961229026328744)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 892997) (lf 3318163)) (node (lf 46732801122323) (lf 565315) (lf 1135039063399415980) (lf 1695768)) (node (lf 8338730055520019054755) (lf 8707854109071898083468) (lf 8523833435) (lf 123157382692916)) (node (lf 130303739125925) (lf 6376104027) (lf 3408153) (lf 16913129596))) (node (node (lf 22541666230281) (lf 1531963) (lf 8121098343) (lf 3342703)) (node (lf 153933775577096) (lf 918844288368394372) (lf 132507192058031) (lf 10469629980)) (node (lf 95119098552453) (lf 123709085556937) (lf 14093884494345342271550) (lf 138550948364346)) (node (lf 11879702695) (lf 105181121531399715726917660) (lf 3440941) (lf 138553901154406))) (node (node (lf 112711552868493) (lf 8389091381) (lf 1925227) (lf 3416479)) (node (lf 720662262378037388) (lf 630851) (lf 1153054011731837136) (lf 11274936360)) (node (lf 26940786647049) (lf 1744981) (lf 141304224686305) (lf 1695939)) (node (lf 35737416572945) (lf 9298167940976811344076) (lf 3326269) (lf 35737416572945))) (node (node (lf 5435957261) (lf 1564735) (lf 8389501035) (lf 13422362631)) (node (lf 53328528744465) (lf 1679437) (lf 1859795) (lf 13892943916)) (node (lf 129204227498147) (lf 1827033) (lf 3514795) (lf 123158724870216)) (node (lf 1466419) (lf 1585320401457250336) (lf 3391821) (lf 1466419))))) (node (node (node (node (lf 286727) (lf 3959840787) (lf 9445746397716005191840) (lf 3375445)) (node (lf 10805715085) (lf 69823216705567) (lf 8389501005) (lf 16912449543)) (node (lf 15033704592) (lf 6241755205) (lf 8121147495) (lf 136350985551916)) (node (lf 1053937981860438178) (lf 122060287918278) (lf 3178765) (lf 139651399532616))) (node (node (lf 10000375941) (lf 101167217803412) (lf 1892455) (lf 3473761)) (node (lf 46732801155093) (lf 1728707) (lf 69826572574827) (lf 16643981336)) (node (lf 3557072931) (lf 1695943) (lf 17181941996) (lf 139650057355316)) (node (lf 1062946280693907596) (lf 14967070931) (lf 3195163) (lf 131955623329876))) (node (node (lf 110510650499205) (lf 104466155454634) (lf 6912811049) (lf 3252619)) (node (lf 120409073885339) (lf 44535120437257) (lf 9372026984762365821102) (lf 131951865233436)) (node (lf 810740302977712260) (lf 132506252353737) (lf 140754603065534) (lf 647232)) (node (lf 16040452267) (lf 121510733455517) (lf 3375413) (lf 138555109113976))) (node (node (lf 385041) (lf 4362510365) (lf 16040960235) (lf 3408255)) (node (lf 4228128799) (lf 12175328519692063703106) (lf 1153054011597390000) (lf 131952670539816)) (node (lf 828759099802173604) (lf 1531270608053633044) (lf 1157564758855909600) (lf 15436636262)) (node (lf 132503030849709) (lf 69825498701855) (lf 3440961) (lf 132503030849709)))) (node (node (node (lf 1597603) (lf 12148170915) (lf 811043) (lf 3539285)) (node (lf 14026940553) (lf 140200551866543) (lf 132507057873069) (lf 12080021528)) (node (lf 6644080675) (lf 15906513101) (lf 141303956054201) (lf 12080119860)) (node (lf 3288702989) (lf 15101272265) (lf 3211535) (lf 15034081376))) (node (node (lf 13221666949) (lf 1564839) (lf 130857387704486) (lf 3391845)) (node (lf 117110136348821) (lf 5704851525) (lf 61030076833839) (lf 94568469331996)) (node (lf 3557138469) (lf 53331750395977) (lf 2089087) (lf 12482895930)) (node (lf 4228259887) (lf 1810525) (lf 3522845) (lf 126458870415456))) (node (node (lf 109962438189188) (lf 855786745484361882) (lf 991305) (lf 3449251)) (node (lf 85837127537679366701088780) (lf 972891882211819716) (lf 7584210993) (lf 94569274638376)) (node (lf 11342766243) (lf 8855446076609906966672) (lf 141304359002353) (lf 15435874368)) (node (lf 1450033) (lf 139103322218701) (lf 3359035) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 8389140509) (lf 16040943787) (lf 196615)) (node (lf 53330676293663) (lf 1925325) (lf 1007715) (lf 98967589650476)) (node (lf 828759099802157192) (lf 990910679573217476) (lf 3227907) (lf 16644595832)) (node (lf 132503030833297) (lf 17114587355) (lf 3547567) (lf 132503030833297)))) (node (node (node (lf 2483101701) (lf 1482805) (lf 1053968771877191842) (lf 3277149)) (node (lf 7674638256168252833928) (lf 4362592289) (lf 132507057627309) (lf 1597464)) (node (lf 15235063971) (lf 15906611405) (lf 16711876792) (lf 12080242740)) (node (lf 97318390292621) (lf 136903762026697) (lf 3326223) (lf 16643981391))) (node (node (lf 581639) (lf 16711622825) (lf 925799) (lf 3211631)) (node (lf 116560313360516) (lf 112713432342661) (lf 132507192090855) (lf 10469531676)) (node (lf 99517145063587) (lf 53331750363153) (lf 14093884496544902529086) (lf 126456320278586)) (node (lf 4228243495) (lf 53332555767837) (lf 3244331) (lf 139653010145376))) (node (node (lf 95117487743109) (lf 8389140539) (lf 8121098281) (lf 3219847)) (node (lf 121506572230805) (lf 972891882211819656) (lf 141303419363565) (lf 11274838056)) (node (lf 15503515811) (lf 1745107) (lf 141304358904033) (lf 17046683712)) (node (lf 35737416605737) (lf 121510330736797) (lf 3244349) (lf 35737416605737))) (node (node (lf 13825851536) (lf 8388976669) (lf 7584194667) (lf 12080021511)) (node (lf 35736342732817) (lf 1925315) (lf 811059) (lf 13087637548)) (node (lf 10994520702001000833058) (lf 990910679573102740) (lf 3326211) (lf 13422420040)) (node (lf 1080961229026328720) (lf 53332690051105) (lf 3244363) (lf 1080961229026328720)))) (node (node (node (lf 4630814725) (lf 101167217918116) (lf 892965) (lf 3342687)) (node (lf 15944596496389) (lf 680003) (lf 1080994218401956012) (lf 14227767320)) (node (lf 1351717) (lf 663631) (lf 8523833403) (lf 126455917625396)) (node (lf 130303739125901) (lf 104576584825608357357961242) (lf 3424537) (lf 17046683727))) (node (node (lf 40133852274697) (lf 4228341803) (lf 7584145481) (lf 3457393)) (node (lf 1261025489527668744) (lf 954873085387358340) (lf 140203907735727) (lf 13892812828)) (node (lf 99517145063557) (lf 132505178579145) (lf 141304358887647) (lf 139650460008506)) (node (lf 12819243183) (lf 105181121517887267174711324) (lf 3522861) (lf 139653412798566))) (node (node (lf 95118293049477) (lf 3959791645) (lf 7449976939) (lf 3441021)) (node (lf 990879889489084564) (lf 876621) (lf 1153054011731837104) (lf 13892911144)) (node (lf 3288670217) (lf 51132995624981) (lf 141303956250849) (lf 14227767363)) (node (lf 62126769446953) (lf 8265136760400524181660) (lf 3277119) (lf 62126769446953))) (node (node (lf 2214731785) (lf 69823350956091) (lf 7315742765) (lf 14227767303)) (node (lf 53330676293657) (lf 5436448837) (lf 1859763) (lf 116559775957036)) (node (lf 129205167038635) (lf 1777863) (lf 3547567) (lf 126457259802696)) (node (lf 3959857203) (lf 1585320401323032608) (lf 3457357) (lf 3959857203))))) (node (node (node (node (lf 9518817198302440767492) (lf 11289668610479358230546) (lf 9445746397715736690848) (lf 3391829)) (node (lf 11879456909) (lf 11732417495893935505438) (lf 8389500973) (lf 10469212184)) (node (lf 1335331) (lf 5167947789) (lf 8523800679) (lf 138550008840236)) (node (lf 1053944579064422562) (lf 15101272277) (lf 3195149) (lf 14227767375))) (node (node (lf 11074117765) (lf 1515699) (lf 131407143526599) (lf 3490145)) (node (lf 83417800140907063963435012) (lf 1859779) (lf 69826572574823) (lf 16912449560)) (node (lf 3020234789) (lf 1827023) (lf 17181941980) (lf 12482773050)) (node (lf 1062944631225090188) (lf 14967070875) (lf 3244315) (lf 136353669906516))) (node (node (lf 110512261111941) (lf 104466155454618) (lf 991345) (lf 3375481)) (node (lf 14631010459) (lf 5436416009) (lf 9372026984762097385646) (lf 136349911810076)) (node (lf 810742502000967812) (lf 123709085524113) (lf 140754602934462) (lf 1695808)) (node (lf 12819226791) (lf 139103053766813) (lf 3391797) (lf 139654620758136))) (node (node (lf 647185) (lf 8389140533) (lf 15906726115) (lf 3441023)) (node (lf 1318945) (lf 1695949) (lf 1007735) (lf 136350717116456)) (node (lf 792726454291169416) (lf 12544200348022960848916) (lf 1157563659344281824) (lf 16107044931)) (node (lf 132503030849705) (lf 12913153249393756454942) (lf 3473729) (lf 132503030849705)))) (node (node (node (lf 13020446852) (lf 1532083) (lf 15772475619) (lf 3359067)) (node (lf 11879587985) (lf 17114325167) (lf 139104127639725) (lf 12482723864)) (node (lf 11208532131) (lf 14832738501) (lf 17181909208) (lf 12080144436)) (node (lf 7315267629) (lf 16711950553) (lf 3244303) (lf 15436734566))) (node (node (lf 13221798021) (lf 104465954128038) (lf 127008761233574) (lf 3424613)) (node (lf 117110136283269) (lf 5704884293) (lf 69826438324271) (lf 98966515908636)) (node (lf 3557072901) (lf 62128917192781) (lf 69826975096895) (lf 13893058618)) (node (lf 7449485359) (lf 53332555817045) (lf 3309861) (lf 131956428636256))) (node (node (lf 9887797112474236461060) (lf 4362559541) (lf 991273) (lf 3506553)) (node (lf 88521223397525) (lf 7969930299079227113608) (lf 62129856716849) (lf 98967321215016)) (node (lf 127004935774371) (lf 1728595) (lf 141304359002337) (lf 16107044928)) (node (lf 35737416622125) (lf 123709890863261) (lf 3391803) (lf 35737416622125))) (node (node (lf 1433745) (lf 3557138461) (lf 15772442795) (lf 10469212167)) (node (lf 18143888220177) (lf 1794255) (lf 1007699) (lf 102266124582956)) (node (lf 1400875) (lf 990910679573217428) (lf 3252619) (lf 16912449603)) (node (lf 132503030800529) (lf 1144037465621479630) (lf 3457353) (lf 132503030800529)))) (node (node (node (lf 4630585349) (lf 3557187621) (lf 811045) (lf 3244383)) (node (lf 1220629) (lf 1441187619047604256) (lf 139104127393965) (lf 13422362648)) (node (lf 11476983971) (lf 14832738445) (lf 8523849851) (lf 13893009460)) (node (lf 130304007577771) (lf 136904298930377) (lf 3227925) (lf 16644694136))) (node (node (lf 1122313) (lf 136901614280873) (lf 991335) (lf 3285391)) (node (lf 153933775577108) (lf 117111478853765) (lf 140203907735787) (lf 13087506460)) (node (lf 99517413499043) (lf 62128917192721) (lf 14093884496544902398014) (lf 131953878499386)) (node (lf 7449600047) (lf 68725718556749) (lf 3260715) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 3959857197) (lf 7583899689) (lf 3375485)) (node (lf 121506572230797) (lf 972891882211803272) (lf 141303419363505) (lf 13087604776)) (node (lf 1035923583082487970) (lf 14698586323) (lf 141304224751857) (lf 13423370312)) (node (lf 35737416605713) (lf 139103053717661) (lf 3277117) (lf 35737416605713))) (node (node (lf 1187857) (lf 11658900736126495326236) (lf 68727060930667) (lf 524295)) (node (lf 53330676293661) (lf 1925339) (lf 679987) (lf 109962706092076)) (node (lf 102816082665643) (lf 14564352199) (lf 3350935) (lf 13893173320)) (node (lf 1080961229026295952) (lf 1585320401457348688) (lf 3260747) (lf 1080961229026295952)))) (node (node (node (lf 10000343173) (lf 101167217918100) (lf 565285) (lf 3375457)) (node (lf 29139004497941) (lf 811075) (lf 1135037413930401964) (lf 15033171992)) (node (lf 24741763391523) (lf 778319) (lf 2072701) (lf 131953475846196)) (node (lf 792728653582860428) (lf 14967087323) (lf 3473689) (lf 17047347326))) (node (node (lf 40134926082057) (lf 94905178124557991190806554) (lf 7584145449) (lf 3482023)) (node (lf 1269787) (lf 954875284410613892) (lf 140203773485287) (lf 116558702215196)) (node (lf 99517413499013) (lf 114912724066449) (lf 141304358887615) (lf 548928)) (node (lf 16040468655) (lf 139103322218715) (lf 3178801) (lf 136355548954736))) (node (node (lf 112711552966797) (lf 8389091373) (lf 7449960547) (lf 3539325)) (node (lf 990879889489084556) (lf 745551) (lf 1085498367919390896) (lf 116559507521576)) (node (lf 10920688686960707141640) (lf 51132995510293) (lf 1157564759124410608) (lf 14228676692)) (node (lf 62126769446929) (lf 9298154428528259072156) (lf 3350935) (lf 62126769446929))) (node (node (lf 3288473609) (lf 69823350956079) (lf 8389533805) (lf 15033171975)) (node (lf 53330676293649) (lf 6241787981) (lf 1728691) (lf 123156845821996)) (node (lf 102816082649251) (lf 1827027) (lf 3178761) (lf 131954818023496)) (node (lf 3557187619) (lf 141302345474257) (lf 3178833) (lf 3557187619))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155442940d781ae1fde13986b281af035c3a387410fee242446d8919837a24640f681e90e9e115436949198e8e01d2484c25b0e4e2416107817d048923f625b854491b7035c46d88f1888e1d3a46dc7470e821fdc24687470e82242448d487d82521a22330c0a50b8f171c32d86490a1613ac27488db0435035e06b891a8c0f078c18bc1e900e9035e30383ad0a3e0d6c06b87550a2e140c285864b0c9a197423f852081af083c47e88f1051609141238865122205e443e80d101aa035c1ed800f061e0c2c18b81930c6f022c0184317862e06a2303c91b12321d5428185170a3e14242b0874f06b623f41d6850b0c8e192c331864d0cc21974290847303ca083c28185170a3e0d6c47e88f10c0e18dc48883db061624120f2c1ed03ca01d231bc27b051214d403a84a300ae1384048863692331d3c28f835b1232246e12d8726923323f4478820f051621941228247122207b402b817910fa03441ed81a9001e0c2c18bc021062d245e02b818692131fdc0be890903491f4e29a8521094611cc27046378fa6036a2eec5dd00d9164631b85908c0f142c324865b0c0e192c326865d075a025c06c85c706c604742778915835211cc2904913862a0f6a488c3a3048d23f617382ef07b50f7e47e8904862f025418b805707bd0afe15082be921f00dc16a490d85820e12485c05d0276069a484c05d01ae2104125490786520c94218490589c6139418a846505f10e861d0839f0709222e281888a92070c3c18582cc92030aa416648ff8dae1fdc35548fb91f6116422086e291fb0a8415182cc91f71b64221877c91f308b40b148f7851e01d247ac3290646138a479c20f048d23c617482f307b523be17b83da91db0a2c2a348eb88da0612474c13302f2067a473c179023523960f7804902d5238e32e852091c3145c29b48df8822140246ec2370449236e3f8836291b30d541b948d784ce1d522fcc5f905c916861aa83708af716842bd850a91ab08dc28a48d38416088a3f9c0a5076602f43f985c691a311cc29447d786aa0e241b746598cb21f5c28548cf88da137a466c62307f9232e1d98362919313bc1b145c78b8e181c463c21b09ee0d8a462c38f0a2516fe2df806c8b3b19342ce45a3817a15f62be85a291870e2c1b7458d8b1a01b2460c38b0a1d22fe056821e917b22cc10f48bb8722145245cc497110122de1188153045d22d609c88a68f9f1dcc3e748b3805602ca458c0a1112122be40583fc915b155c3f348ab8ab21ed2454c33307f917d62fa82e4914f08c410e45b38b6618fc2cf48a58fe6181a451c3ad0a55228608e821c913f029444ec0fd016d226e06480e091330ed444948978722143a44ac0f3016d224e1568368912303cc446488f871e143a446c03f0179222e28287bc9113047410d4887814a0d92442c4970a55220e15a8025063517de0a6822e8ae30b942b885f69103017c0d4487f816e193c314c6290b411f8e3f1859c90eb05f40d34149878621d20a0c1410012052243ec31508d20be243dc3a3018d21e6105821c8bbb164431b85dc90ef023c03a487586ae0dca439c5050a1521c6281850a90df0fa41ac838483cf079c03a45f1888e17c4362486d8582054c21745f1889a1ae428585030a0a1b2c36184b9058210c40a9844f0d5515a62b485f105c921ae12383a70a9101f603f807d052d14ee1d383ee8a7314ec273853890d313ac2788536839304a439041bf839206fc0b546098c9a1822433c55b1051219603a885f82ee217a431c17700e916ee2dd819090c317cc172485f8512091242ec54b0a4d216e128873a90b31ecc13586fe90af0a3403a48558a9e214e1f5854690a304cc0b1484f82f2092a426c3d706aa0dba41fc247107e092a3efc6c10d921b2c356854f0fbd212e131824f0ddd21264028656908f152c287484584ce1a9a421c26304ce1c1a420c213001d20fe0e18074907b04dc111483b8a0a0b043714839826e08722d5c65b0b5520de23984de906b04e4419c1eb02d920c6188830f0a4520be25c85448af715ec327482d837a01d22d6c57d0b5918b632d862c905704d410e482989261492413c2c105a920961da83688b4b19542d245b98cb616e2411c3fd1013202430348218de207ac3a7475f8ebe003a40fc78900e918be326862e8e531ca400745b78c6e16da40ec2330a2515e62f285790b3a02da40dc8050c3d2066104821c902f0824111481580da0b942c686550be5204e11988118716144a3efc5250a4e123c3ef480f87ae149a406c3c906dd202e2f486278c52189a404c65b0c41201e1da80f707f1201633186608f9f1f3c10e48038c9a192a400c3550a011ffe1eb85288ffb0e2c28a47fb8412054c117842f0862103c0e584c48ff30d5c28047f7879e0f0417c45cb8afa172a3fac35507091fce32d859a8fe3182c2e446418c8213e23f7c06d0082162c329857e8fdb02b4111459580ae06a22bbc06d0aee1652305c57b0c15061e0d481a50222061a3f5c65b0cb11fa611985108fcf08dc28847e58c961f8e32685e48fc3001c036856b0caa16322b7c0070adb15bc2b645eb8afa17aa3efc3c307a60be23eec65b0c0d1f6e04b82228fb3031412547d78cb619223eac65b0b8d16fe2c586530b7d1f4e12081a48fa3040403a47cf826a04f400747cd855a0d8217ac2f5001d1f2e22384370f6d) (q (ReplayFast.packedGroup 6 0x3ec05d439d86a20ebc1f1839c932b0c8418f853292f714741f2897a931b147414184a90a69245648a898d0dcd264636e8990931b1b444c686cf0da21b4c4c9c209046609444a7821f0d9a00ac26186309323002c0068630931b093c3694915922a1cec3e28975131a1c8a4c7c38f0f6526364c4875293170e5c28a498984a2253c383813f130f04dc32d49858e461cec4bac24f0ea5245648a89749307093c3a8496d92da086a4c0c0b501c525fe1fd84cf0a7125f61a883af06c525ee142853692eb1d4439c844b0f7e25dc4ba4979814222724bbc4930a5125d6128870492e700dc05e496f8e62093c38c4875801621d248ac96f122924c63a3893090f7002c43d4971806602e24b7c5270aae112c39b824f0e9d25b62e48629016d25ae13f82810ae525a610d85c90c5222724b3c3390ad217fa458c0a1076a22c42cd87dd1125245648a852692cb0ff42d1c5a30c55258e1c8872a92671c5c499496181fa03c4360494b84a21bb248ac94b0ab2152c2ab844b0e6e1d3c3e1827d122a1dfc38f892b846622ea48ac7af01fa1c7c1048233129e087c04b802b111a18a42f4892b1229257e193838492bb02841da836292b708cc28a49598bca167444e4957823a253a4aac22b085d254e04b889c929f08cc40c494b8d1e253c4a54951875e0ec42fc494f849e1a424a5c68d1296149a4a6c335065a25024a5c2330aae22ec34b84570d45252628384a70a69251e09f8654928b045428048eb801623aa4a1c4930a552196005886492830f8c1f28814927f00ec07d80bc927b038c02e86529277217c3d749398df61c0c24889218016248249bc35306c524d62a58754926700340058642926300340058644925f0ec41fe44618152194a0d9c51d0a6a08fc0d9846100da18e4259492d8152038a495c71f0986003a494c71909861d7a493c32f102924962ab85109243003430d491b858210ac48cc4fb0709245612886ff0e0603f40ee829690c703cc1da8863116123fe16082ce91d70034394487b801a18f243ac00d0ebd186630c83e690cb0034329486386661674466486190c21ab412886b090c3094c13486ee90bf155c2874841897e10aa41ec44f0dc11f8602b819e8fbf074c23b88148ee70a642fe87e0893300bc24c81a88ee3084c179476d83fe08042b74769862a0c441b94765841e0a2c1224763808602523adc47f0dc91d66109824a8eaf13fc1b947418f1205e40be800b0ebd1c4615083728deb05dc0bc860f00e91b5e01480608d6f06940cf848d001a002c0a246958e8e05f400581790c8919e635e87de85f3072c41e42c3864a0b0a006c00d05f1002e00582f8801f1da400746638ec6003a32dc771001d195634a800e8ca71db400746458e82003a321c711001d18fe3b2800e8c7b1adc00746338ee6003a318c6d7001d186e37a800e8c231d5c007460f8eb6003a2fec759001d177e33c800e85e70bcc00742a38546003a14cc299001d0a96152800e85d30ba400742a18542003a153c2a7001d15d62ef85748bb7177c2ed45898bbe16222c1c5df0b0501b630d806c800f186c00345978c8a165a2f6c65510c1090e32a82428ba719542e945878caa161a2c5c6530b1516f62f685bc89f3196c27c45c38cb6170a2c9c65b0b25163e32d858e8b9f196c2e743098c7e0c222fdc63f0c7917be31f85ee88c7198c231439d8cc60e7227cc64309f1118e31884628b8718cc231439d8c1e0e722c9c61107390c262fe83088b1f17ec18442078b86081a036c59300d9162e2c5806c8ae7163c03640078ae6001a2bac575000d20f629f846509aa13123fdc2310ff50f7e47a83de905b083c43247df8d6e1f7a172c32105c91fbe01987ee8fef1b7447f4659891e21d2326c20f10bd18d6106883c86730c7419c44b3864212ca1f3c31f07cd010601980408bbb0a2c2a444c3841a20e21a6c32306990fbe19484c2864f0c9c1f742bb85420aea15ec2a10579131619484c4898f0ca42634415854e1052264c32909910b0e15182c28b9b071447545c781aa21ea29dc3270a751646160842a8ad7164403642878bba0a1a121c56b000d058e021816283c70ecc31a41bb8cc617320ccc3b30b8d035e06b81990e8e142410a891b032a023c0dd4195811e20b206bc7f712361d0412189050e8e035c0cc819501be031417c80e3041e14241ad8215016a00b40dd80930636065c12241bb841e01d40f181bb047208ba121c9190333246c13986b303321d1c107824307661d2c080886484871a4413986b30486241410781990e8e1d04330811d1082218c0cf8179048e031406782f9001e0c44018808910c9192e28b85030c6b196429042439236066434882730d661d1c14582890eaa01d43e885170a0602143a5850b0766192c330864d023a197448a41998e8e1d0406b835b042a09cc35989211236083c4828635124a017c0cc82f9018a090a31ac84110c618d2490c74701ae0d6c10a891b051201d402b8921124b038c01580b48c6b18d407180df033e031423480b505f2007c1868094908306840d4817900ba003a320c6630c8106560ca805d1081248e0bc824490c701740ce88419082091231ac863033d15b606180070ada169a2f9c34708050b9617284b30be6195431a492181be09040cf40d784e2035c378491f8b3602da48ec39f0a8d24261f5854891b7) (ReplayFast.packedGroup 6 0x5f41254adb891e149256cc79f001a18ca56bc23511752b562f2829695a72a9c552863283270d543d340d180aa00bc01081930336091c04a831b01a2031a568c0ab0ca52b3e05282ad06c9058e09d816288eb049423a4acd841e0544144822e948b0db4522836e95970f64295489981e60ed441180a111312a3e5478514866b0cd407f83fc9593145c2994ac785161512562c135158704f432d4ac18516214a55fc0af0ca92af655d84ff04412aee09a813d05492ae61b8836f061e0aea55bc135027a003a0fac16502d207d255ac151051e08ba559c1e9008604ec0b645f7842217da558c55714ed2abe283827f096214d2556c47309a50d36186834c94a703dc1da8a5295572374554c135027a1952553c20d10552a96054813d11b92a8e1d6852695431ecc2ab87ae953f1f042a587c2953b1ea42ab87a495371c1c2a5870895331d3c2ab8752952f1d542a8874e952b15743a74a9385820b4a548c54b0a212a3625e854494a7294c1fc4367853a0a6c1b34049809205b2406c0fd1119109e1c3880c82d3059404581688397031c125416b8a22054c2138a910396135c0b54317837a0c5a50cc273143106fe28a8a8f0a22054c546816b037e135c0a98a69152313f4207822f0a7e1312547c15306fa10c2546c51506fa072e0a98907086210bc27e8411045e26b40e5804300e921ee10582468d7b1af443d4a8b86aa0e1c1e48a1290eb1e5c248848b10c9071e1a784ef10ea0eaa08dc1c3038e046a51ec8c90a4111d6210847506a20d924fac40b13e9225604f889490ff21fc285482f8a9a20ba4e5c3d9092214a2436c4b5081e1642216c4b5081e10b2395c9630e7228f439d8727088e113421b844f0da21cdc3958493109621844e5870a8e571cd439584fd081e14a44368a858e5e0f1c54249cb8462272a544c1eb110121b6358886104ca22d4385472b8e6a21b43954a87858210c251ec9630e7228f422786d0947b1c9c51a82311419272e51e89ca950b0f644754a83839a05aa540c1eb09b9230e1aa88c28fbf077c24187de94ff0834394440981fa101e1d983f887bf0e5c2ae8345059a0b54011804b0112022c2048407073e0f7a40dc53710360fe253ec55d111d29ee04c80a3048529e62a8851092c7258c3934a77846a144253ac76d0c8129ce13f8281102929c61ca851494df12a4252881494db11ec40a42918a7e072c1484a5394a618824b1c9630e76292651a82331419291e19983fa92c7258c5238a490aae112c39b4a6b899e249c28c8534899b133414b49638a2a258c524855708921cda4eac29713aa134a534c37d085d2026404836094c714645314a6784fe074c14b4a6586aa0db2531c51b102929862c685d304f1297e207850094bb0f0c1b74a5b8a3614ca493c337124d2926524851094b313cc2114a4984661c2c393826510961ac4292848f1491202e2a1854507c209ec1fd880b052d295e1e1852694ab0e542874a498e5e149c24b8a4894a71f741b14a518afa02ea527c0fd052d293607e8a4b807e02ea2ecc5d904ed29261e388ea948f08d436848c58ab22312522c02d054d290e2ab87e89483152c2a24a3f879215642934a3d827a04d43944a3b841208cc10f4a3987160dc251bc4ff06dd28d613382550e15283612a8a0c93ab17ec2f3498993122752519c72713d6097c518c9e10de128be1c587f4945b08dc50f4a2b867a0c6a512c1c1144928a6097821a944f196c491c2131245289608b818483cf07bc0f34a238aba143a510c2351189287e09c8878943b04e44a74a1b84ca1c8a45ec209117a253a50cc2650ea5161e02885870b19285e274895c942b26bc3064a1386da0dbc508c02d0575027601c809d0179283e11988c4941b099c135826d0e161bbc35889cb027e04dc3944a0b841208cc10f894f026e13e2504c36912fa0aac40a4917896e245a503c8a5017110262ae8345072e1022502c6c3015218fa4ffc3b313fe1482501c20d0ca527861198209129e087c01589e09403253c09f8137001d27fe32e860906d127f61a9836493f7015c07149f980ba190a27cc0a90ebd1036101840d09f10816102835309f127de25b854293eb17d4206856e93e719bc35a881493e310440aa842c93970874112820d139527be07189ed80ba19524f5c25504b61c324f4c2550e91279e257853493cb1b040548662876f0edc241852093c70a7414d836093c304dc32249dd92e2268440a491593ae1b4448a86d30dd227744efc4470dc9277612889770d99276e01e80bc93b303ec05b49d7889e24524eac24f0e45274e0ad80ba890309443834475890211d421085f90aea0d4c04c836493a31e6c006800b0cb521d61f085368f131e2443a49cf926212443a740ef807603bc05e49cd8926125c3c9800d0016003a4e5c0a90e51272601d80f90179271e06580b2938b043c11749c393360d8c4d1c30513452706127868c937f02a432a49bd827e003a4ddc635027e198a4dcc1af0a6926de1d783f8936b00cc05d49b393661f0c2ad87b49367153c2a687ae93630bfc17e8368935f15f405b49ad854a0a9c28045d9800e17624d5c50b135319444d3c57d1139269618e831f07f50c161b1830506c9268e2b88615077518664cd861893430a7414d8364933f1e2c2ad8790933b03a405b46198ad618624cdc35107360d8a4ccc03b132f))) (q (q (ReplayFast.packedGroup 6 0xfea3c6ca4b06711d1e3bb872f0e8e1e9a3bbc7a90d920f541e289d08e8f1cbc54e86fd10521e92397c3d707860f4c35e46fb8e2e1bec29388c315391c5e3e2870512ee1efa37dc8c30f511b76038882d0ca604ec2ca469b8afa17ac117827b01760a5c01b8a8285df104427d82c107121fd44af839f1489058613382650f8a203c363407182c21e5c223807082c3058411a807111761ddc21e82ee8c1f156428945af802e1fba194c02f05750c8e00a87ee85df0bbc3c74131800e16bc09842f1846208920b0c1610db90bbe0b086dd02a6241a173c0a900ba03820f8c47303210586225807185ce01c434d874700e21e4c0f881610f260c8c19484da85cf1d1c173879b0f2601c4194832302c2155c26d42e7969609ac37d820905de0bc4173826d043e183c35e469b84661c5a0f8c55704ce1e6a038c0710f361d1c5a48b5080e31e5c0b0879306460ca426f84db0a9a156c3c6879f0e8e0734038872f04fa1a6c43880738fca293a038c79702c21e4c191832909be136c2a6855b0f1a1e7c3a381cd0d3603f443886510bd60a5c13d820f048a2d243a3807300e20bc437d81f1030a098c08888a696930ca419181610f261e5c26f81eb169120e61e8852a8c1f02a441c860e943b03fc2bb48f582762bda41ac13b064b00940d4416182c20c942278796893f200c285432582c21e4c19282f105ce127c2ab815900e601c4191832903e2138a192c1610f260c941778329139a282421c878f085610443a38b4b129e04fc15341618f260bbc36e8161139a282441a8797169a287438b4835906a241c47a48358dba1e4c0b08b4f0e2e04e41188209029a20d4110801f0c1d2d561188a1e969f1e4c0b082ef139a28245a6c2670e8d05860b086dc91eb10dc3c74161969a05843cb843702a61e3a0b0cb4d0f262d3c3cd855711ea05842884b5184d61bea5a6cb510df62d343cd4b5196a21e4a5a9c23110312d465a889070f1d2d4621b8ab10f2d229e4538716969f1bec5a6c26b0e8d2d2e13387169693113c36e4b3d87b20f1c006414f829e2cf25a3c3c707552d0e2ac8afc967b08d445d843508921df21bbc2630e11053e11a8411029e10bc109851506ee140258fcacd00e92c5611b8aa691d32cf40de44c796861b920dec179163e06f426388e8909f0a5405b44c783ca12540d241bd8012213c0bc8b1f001a248c2098b15034a11c40f281bd167a131a5a2c4350e992d0e22787be962b2cf4004884f001a1234474cb1f11d22c525a0c5eb149d2cfe22586ce967b084c2088155085e2cee1c08500966f02941d985210cbe19742e58609118d046e58f81790012213c08d8b3703ca0692599cb110dd1046e004884f163e046c58d8b331623112c3e0411b82361f040bc8b1f034e04cc22586e8898f1d94263498194d61ba208dc981023507de2288742823705e458f81a5034e04cc1098245037a07dc049808b022a046c18b8009109e1efc37285250a52152c1ec82bf001a11c426388ff162126060bc8b1f034a069c1098245032a0c5c0048137130205e458f81a5034e04cc1098245037a07dc049808b022a0c5c004884f07a20f6415f800d08e2149429f8565098e23fc2258b3988921b6247fc39111fd2cde58d8a0882370024427844702362c6c50487c08237111c0bc8b1f034e04cc09b811b166b113c3724b3391d21ba218bc213062e104440048e7829e239a474c60711d10c5e18b8922965b1f141338750862f2c7c596831711d12cc621a871c965f1b94094871e965b084c58c811b16292cae3df847f0f892ca6133874c964f1ba413386d2964b0f2c2014b238e3e0774367411b842605e41228b1f0012213c0f2811b0d6d2c8614b80fd108a1a3258fc0571059046e0bc8009109e084c09988e90fc2017c0068413023601d258ec009109e0f5c2948b1b892e123c00646b7834a125435b4b19826e1fb258bc71f12921c7258acb150872112c3db4b158dca10d43714b1388962c46228877e961f099c3464b0d84ce1c7a585c2b307aa0db2584c2b701560dc2583c02f05412c162a58b038a4a0c542934b018eaa154c3a5406381ba0384042806291df0bb44774a298416087a427c0c50ee2213a23ac0a5145211d410d4aff814a0d8a49bc099126d2bf61e8852695f7138c18684dc8eb3060c3ac4af9818a037a57bc05d03512bd629b81b70a6528f63ee87eb14792bce3ee88c695e303141234aef88d20912576c48b0a492bae1078355145e257c29d87f9073e093408c8a4495d3015c0d24ae7954e2a9432d48e78426104409988e694d711443c14a09892a12344e849c3818a0382250c17d091a12d423843ab818a0eaa18ec31d14d5126e4d089c289330ae424c442786aa109a0fcc49b05da12820f9c1f300de07e21b3c36714112b9618f861893870c7c4e14499805212620e3c4e9038d253618f894c94df0c845374927863a249a3b9c5df0ee5250618f8940948b13ec52249f38d7627ca4ebc15913ad2a3e11a8a8e95131254544416383d2058a571c2350a2906fe11a81be94672924519439d8a360e724c4c255131124e64e6893895c32a543a544f9815a13e24e6c48f13992106207884092431bec49048eb8e5e23aa432c79710c929fe1058a7e8daf0c4c36b473992c61ce256cc79f00162b620abc11702ad16ce05d85b302bd2b7e2ab882895bb) (ReplayFast.packedGroup 6 0x2d5e09681290d992cf61eb85290efa0db424b82ba80e301c459e4b1f80e22c7a474c07111d12c760388b1c963701c458d46b780e21ada08dc07102350c5e038831690ef01c443b41e780e2079a005c0710015181e0388606801b01c4006419580e2065247bc07111ed215e038885683cb01c40f2483f80e220fa416c07110591fee03887fa80eb01c403a47d180e21f4231bc2350c6d2a4e02382b51525292e1e38955891e2b62064c0db01c60e8c064463792aa24ec31b89759086292c3a9493b8a121ce451989748c6f01c44aa8983037a235c107828b0eca23a4123882d018a26b402a8a111276035418783150616034431b8594927701c44aa898311d206f410788d70516091c0628a11135a20b402a864d09d213ac5ab8b5b12761b4c3a98749014a2d7c094821b0b92182c4658b5d0e952d7e24a8b1188961d3a49dc07116b6015413386e9162224ec5aec7d10682038c016831a9277099c3d486e9112e24ea5adc0ab11852c465048b1096af01c40de88d7130620b4286855316a22d5c5ac86d312761d225acc26713012d5e02282b5067e0b5a5a8c0ab05720dd24c1ca190d92099c35948d791ae1f224b6c0711222260a4aac1bd12aa25b2594c527160614945a183bf0d7a123c356496d8a121d5449a8b050a4e14944b68931091e11a4378876504ae1ce24b6c91d078e0a2c35982590e71255628f8509037a098c127873912aa2a6c3848527160614941458765123a11a4490495580e206f4284824f0e720994131864d16520a2c37586cb00ea015c5a887ab12da149c294895516b2143424b80df08a20afc048808916ad25b605281bd0d9613a427583ad12da0f1c57f8ad90c1a19642e5888896b31b2c29389550a1a037c0708451012202240168b5785ae1e125a8c0710d9623a41eb852912aa123c24b80e115b22d3e05582f2965314241278739041e248c28f850904c609941278739048e09144aa891112da284454d85cd0a8a1c22508c071120a260e00589ac92db2c141ec86ca92ab147c29385290a962a6c24784970d96031456c483187ae1cbc0be86ac8f2f04ec0b380230e2f007c1ba41f7934e18320dec503037a2cb40de85030ea22a0c28181bd0ea207dc13182650e0a1b1c1e88529091e125c43283e912ed07de0de85030a0e1ee40fb86e702a61d4413182650e0a1b1c38b87bf085a124c4e58529078e219238bc1bd0a061ec438b87510a5a132c4aa856515451c5e28181bd0a0e1ee43d381930e2e0e1c1e4877d12d91d1e13187048e2f140c0de871713061ce238bc503037a1d44283851f0f4e064c3dc820f0a02103c3cb826304ca1d1c38b47978a0606f43a8852d09961e5a3bec36d005a0dba19dc3c307a62192115c36d06de20c450841bd80e2141c19d822b071e1eb41c587a303ee1b8c11a85030e9a093c13189550e721c041da820f0d8606f44168ab313590cee115838f0efa08d419d822b0a0614b4288860f0e72093c2b184cb04b62a623bec33b03ee2c9a19dc22b0a06147c19d82350a221df454c860f15051df6115833b0a060e443078739049e11243a1460f82a608d45478acd02d629a219dc1f706761b942ab86d304c6149424986cc867708ac1c881f7167108ae0fb850704561b8c11a833b0c1e1eec2838b288df72ca43dd433b8a0e08ac3d6833b0f4602940fb86e3046a13a445d877d159e18342be889d0e9908ae11581f7169d08ae0fb822b0df62b8c59c495589d22bfc30684c58afa227a115c1f715c6132c29685150da6093c3688b39041e0b044aa84fb081e0e1411582290a7610c412681c509890cee0fb833b169f2b8c372885f164d0cee296850703ee112419d4b4d84ce1ba2447c2350ff90d1e12786d08677223c1a387fd15c60cec36c488f8dc61df411a8a70868f1ff45718b4b0db107de28181f7068e1d420fbc88f068e112c283852d0e9a1d3c53e87fd03ee2d2e177895585822552503c3c9140e0db25a4c02b0ca52bae1078500949709c4378488f8896223a4c7c3c112ef0d641d5488f911e0d1c283874d0e9225dc1c881f692ef1d3c42f8753014a056427484eb0252114410d87430b920f7c30588cb0e9524ee09484e909d60294228821b0f061dec2e4860b11951fc63f8821a911f0d1c2818750868f099c1a346fb871e145419dc22b00e20e3c160886f086210bc2358411054e002c15a833b05990f7e16083de868f1bec28183470f8a1ecc4bb8a4a868f0d1c37d898f111e24ea541c24f0e71223e2ac888e940f2a2c188852a92db194c10888de868f01c450385030a0e1ee437d87b112da099412782630d8e1ce4382864d023611443e88781105a0b041a380570ca6038c022802d059d281e28186fb0f620e34228878092db1bec281896d12ee2a0c3d883d1140d2a0e37d898f871e0e44228877a92ef263c3e2496d8a0625b44bb87c51497288c5884907807e241a4bbc3d10a0625dc503c2650d8d25de2ac850e92db1bec28187b10f6624ee225893a920f13a40528a0715fd1f9646180ab05462baa3c7c8c30f451bee09485070a061e3c04b80a5013e093c39c826704c6112c37d87930e8e0bdc3cf87e507ae1b14453c38b10bd1f9654e86fd139a14923cfc7bb0e0e1f04250c40f09411e6e2ab86c48f2f15940b0478f81fa1e3a3c9c7a70d8e0f5c3e2478f89d625b217fc3f905fe)) (q (ReplayFast.packedGroup 6 0x11c0b086dd0a0a1d3437d824f0a9e2b0439a44c191161f1a177c04702c218dc0de82ef11ae1b74428828b0981214610a88ca8983260c4ba885101260fac2a484bf09821f4447b826701ad23de4ba89830ea6093c39d820f144e20b4123805d008607a4062809506822742428c3eb070e1fd40a989350a920a3c47b82290fa207a40b18b250546023442849358796130403a87d103d22c943cb808d054604cc0b346dd8dba1d42177c04702c206f4177854f10a60a2c12c854f15f9096612c8265049e1ac2177c3f10eaa0994131824f0d9624d4384873d11ce20b408081e900ae037c062863302761d8c32c834115b1011e5bf850505de058402387ad0e9609941338263049e1b043d986ff0e660a2c10788e7048e24142188662808f2dfc28282ef02c2011c3a686fb04ce0994131824f0d861c0439a811b0516083c48282470c7e10c641680c5027607a445c800a808f0bbc0b08215008e054c218828b1197232c5b387529197099c127873a886310c404980a516fe260c0b0821509d2139c5c1875303320ecc46589eb04e2047430487270de219744168b610a412e0e133824f10861cec4168a2703d223c609d842d8086059a049c74904ce1ea2023c43105de024c1458b8102c2054c10a8047085a23c2023c2ef11ee05840a98b7f05822a1c420842f097214fc27e84111606149424e81e9008d2e063a4824f0e61024e177882f02c210c45c088f102c2054c160842f09fa10441778a87098221045bf809300ea011c0f481850eca212c12cc72704b21aca478cb7916fd024e0b0815316fe0bbc1608a87108210bc26084fd08220a9c03a804300a6011c0f4808f012606141688765005a0322023c04711e12e063a4826504c6093c35f86fd0e62083c3b288e7048e1d7c062882d02761d045bac1e916e92dfe31b87510c6e0bbc0b086dd84ce1f141328263049e1b1c38287390516083c482811b0db92dd624b8594963b0f1c1ec88648dbb20b412381e90dba031429ec49710c910c6177816116ea1414218874d0a7a2bee22687428863099c218453d82a60d541c482c1070a10bc42083ed09fa10444d68a93001510c65ba850505de058410a84310e9a1d4c0a9853d0e9e10b625c842d13e22bea29ec43102c22dd417787530a0a1d340a9853d08a61d0a33cc0f30d6514f61aa838905822a1c1c2884107da14f4581893088632dd41778161086219e257dc54d097a150c0f783ed09c6137457d808d0926002c0a38166886314141328263049e0d5458e8153097210b42188b7b16fa1cec1c185dc96fb15342934a1187a62dca33cc2ef037a0994131824f14221ecc33c86ff0e660f5c145820f0a52091c4828497018a2dca508c2ef16ea28445bcc447089a1dfa508c0fd049e098c132835507122de41608a111082025c1b78b7b86b61cbc3bb4b79849e098c13283550a0a2c763dd86c30e021cd41458b1d120a10545754a1186aa0e24160838510820f841f680b70e56167431183fb06560b34159828b041e24840068a1096eb18dc3a882670c6e1d441ad82ef03261f141328263049e1b1c3c987050e7214a424b848f10ca0fb41d544eb818a2842177c1bd0c6e1f1c5ba81bd0c6e1f1c44581610eaa1ed417787ab16f21f0c0a982c1085e13f420884ea91130f1c29344eb82c2079c023c0a502c213ac44f89ad0b36011c3ea888902cd2de60de863716ef111c3e342ef837a1d5413382ee96170d541c48b0a85df06f43e481bd0c6e1f1c44582ef16eb11343c24b73801600343314b7186720fda5b7c00d05412da61aa8aea92bf0034005863e85df0d541778389058214044af821107861df4319437586ea2d4615b82a0965b194c580c3d516a120ee2938b03078621920b0c83b0da6099c41d816116021b4c374854f16d2214a41dc44f10752c9e1e48526907718dc3a8883b0c6e1d440b08b010a9e18dc1328afd0d8d0d1e07880b682c305841a389df889e1b4a1a3c1610a0a2c0459386e304ce1ba41a3828b105e277a593c44f02c3058431b821509d61b9c3a887b10f4e02940e4896882c30584593844f16592db613387b296d711643c14b6793d61c9a596c1610c6e2cb241dc2670f89058641d816116ce1b625b4c28b068d2d9e31b844d0dcd273e3a7848b139d20ee580863702c21b9c282883b0dc60d541c4838507da111c42086e51322153425c8491067a136a0b0c44f160218dc0b0875096cb2bc443241618c6e112c3df854d02c12c060de8b010dd52d8e5288650960306f431b893b889e1f1a25ec8f70a8a12f403a49358f6a0f4436547fd8a4e123c1e387888c6f18dc3fe8510920f0f1c24789908ffb1ff428f8907037a13a427389351602223c3a480a50766232c13889831276182437888e90cba1914290882d02762d8630384730b2929e604b80b6926b099c3fec1bd0ffa2d844838637126a29e42a58a9f16c61eec45d843d0f052d8e0df8906926b06f44558ad70f921e1449a80fd014a13a44d7860d159d1ff631b87fc920f06f45b38b6516ce2d8c5b4826707661d0c48386d296d318dc5b382670ffa1d225b3cb63037a2da42a585510dd22d9c3c14b69837a2d8c37587c90f0a155c5b3c457153d2d961338b0091572d9445587c896cb152c2a987b296c718dc45d4b618f56152c3d44b5f8b9218a444f4b5d87a624c25adc00b1359) (ReplayFast.packedGroup 6 0x22411a816c9747039c14b83658bc2178c40287dd038e107c1b249ef892e14a20cec2650d0e098c34581c9049e258c56f86a3033a039c4f789ed8a3e046c2948497091e2d8406289ed01bd06760ce81c8970f03145c380e100ae041218ec62b07f90676131868b049e258c56f86a304ca1a1c107831d075a14a424b848f16c20314123824b0336065c0ce80df020a02242258689046a23e218ec66d0d262e8c57985e30c4219945338297136e2cf418e83fc95e71f545794ba384ca1a1c131868b012e16044f7cbef0f17112c34445818a3e046c29489ef092e123c0828b6100ae270a0e4c1c9012607244228267014a1ecc4d587c4898b227c2cc859d100a17943118bc88393072426283ad04c608065a4870483ff13dc0ff8201159e090c2c080408ec3166c44e44c58392093c39c826504c61b1c38284c5023a20b402b86590cff2c745a444c583921a943d884c50f4d185e5ec8534839307243d082630dfe1d7430b439b849e1ccc052867f0ec21e2c10d84f109ee20b4182888700ee0ac43b6861312d60eec1cd85368c2f1a7c2858651049e1ccc32487dd0afa191c40280a5126e198457f836909de0d4400e82630dfe19fc3b0878b0d3e20b403b81250ade185c4b58537133a0f9a5afc07f0175072628586510afa09940e48687113e1afa0e4c50b049e19442be8ba30392098c5af86df0dfa193440f81e900ae2d243a0c3d9078e1e243a0848f03492d7e28582630ca215f45af889f0d122d245f7c51f02360f641e38b610caa242e247817d12152d7e44f868a8ebb0eb45a441c98a1619442f58215049e098c22786a50f2a1dac34187a70e0a1ce407e80a5039220b403b889f0b32166c40287d50fba086c27b888705621db45a6896b07ca21a214ec29d05361d744438692898b0294262860d16be231a5d1c2150d1e227c5d1467d8cfa227c3364b8f8a360f8c5c7853697db13143284beb856a00c2580c56509222c025f4c3d716912e4e2938be916062e4a5f4c51f0f5e2a845764a5d86ae2972030c48f02fa19640d081e900c12b0e5f38225154e2b0a5f3ca2914192f96474864497c71974317c62f0c12296652c836097c304e41124bdf91761d0a5eec8bb0e252f6e45d86b8967b0f9459e4bd9852e0ff40d785c0943b0ec429c832112a20b9450e8bc881ff03fc14b808307f927f609e82248137026c4fe432186420c7c29c4b0189162dca18bc31709fe0d5c1528245160205f40054bd7862212725dac6af01ee2ed414b463b84261402198c92709660b9431d83310aed2f5638382550ddd2f4e1e3826f0d652f4629283c7139d2ede1da80f7103613bc5db4bcf869e1f325e6ca6f14c614d25e5c5390a6e146c5374bc992fe0a5a404c81b07f213bc4044bc78a4e2c0c29283c709161e225e2c85f0e3d2f0e2ab89cb0a4e14941e3848b12652f0638185570a4e14941e3848b12712efe1fe807b01991706041806d063a17040f04bbd90ea15925ddc0ff03ae0a5a466c25504d61ce438288d311d223325dcc13f0445259e09f8610894f02041fe43f783aa0a5a076c5370a7213bc28c851b0962129c4b380ed07ed28461e18a1081eb076c07a8296976f14745298963012e28a25dacb8915be2c8a50ec0ed14392ece01482ba9763146417243f781fe15dc531895107ee2ebe17e8360970f03145c34bad841614025d5c527160614941e3859789162642053c48f0016184200dc3610bea006c1a98597014d0c3e02e80e301b600c41d1830e97530ab437b4ab9957200bc1b84377849e1cf44748376974f149c2928aef16392e9610788e913592d761e18b5c97472e0438c4ba180ee20b25cfc72f0d7d2e7619583fc936f0f8c4db4b9b84a6093c3574b9983ce05b25cbc135027a19125cac6270c9d1c461528710895714d455784ab12812e4e1e38b72972307940d449eb891627aa0abc20f048a08bc0e08156971f0a541fc4967852e0bfc1fd81db12cd2e3612982590e152e265c486ed171709a43574b8984c609943564b87878e03720b1c1630c652e161fc82ff075e17b25c1c5190be92d6e090856e969b15cc4b581d1052d2d26293852909261592421c8430e4609ac376494b969a1b3a425c84b12961c2a59ec0ed07f1261651a8984964b21d42944a4b826a04f432948cd827e194a465c221027a2ae216ac3c507aa24ca011c4e90552008c1b082d50c120cac466488b954e087c5a4821c909b10445254021804200bc16844d98a4e13642944505815a2132218c0af1359011e023888b0a0a1a8446580470d22011c5928b3d008e2d6c218868896ff0f4c5b0443184ca098c12786870d161a3c10788e7120a091c218865496cf01640714b618016003432a4b3d85162cf25adc44f11152cf6127868e964b222c28180470d510e0e1c18548861f0c3c1ed49078d56241c366488b808e222c3524a4b82aa10ba445c0470d22222c0238845008e152c47b49eb878e2b62445c047111627ac3524a45871e2b8a4f5c047037e18da445c0470d4a222c46549358a4e2c0c29286cb14961c22445c88b008e1a4447bc26504c6093c343868b0d1e23a41078527160614941e3848f16b5222e44588cb808e211642286909117155c02386890dbb112c35146378d52141c35044c186aa2cf2177c49707b214a20dec48f10c905862088a44808f06f431b82ef0982)))) (q (q (ReplayFast.packedGroup 6 0x1bc45e989ce869b2b5c3a141ff81da1a443a58749069a147c2b986d303fe131654c8a7683ff1b4c348874b069a07fc2e285c90c16201411a85bf09de2b3c5ef436792fa19dc39f874506c613bc29b853507ca12a425284c5124e1d0c1fe80fb06cd07fe36986910e960d3405286770e7e086c27884f703fa1c9c11a8acd0b7e19ac332857d0fba221c03a8077056207fc05c427783fa147c33b873f04ee1754158876c8b7f14d44a484a30b3f2a3c3a6457381da1a443a58749069a147c2258a990a1b114444b874289d714d44f68536898b0d8c1a784ef0a6e25241c883e1121a1d321a6c0a50ea2142c33086470ca220142e5857d043621a41fa80b681db0d340768092895f078403b807481db0d340768b6c873709b436041c9905a07b42ca40ed83920d34422824f12c6099c10a897501da09ec1cd894b046a12bc5598a26873704a412789631742099c13d824f12c61e6434284c512d503b61a6898303920e6c4228975042a03b44a58267049e258c4748235095e2acc32d44af846a2c7a076c21501da07442758b2087e712bc2fa40ed87e60f9409480a501da17842f188050faa21a410d40ed84ce1e64342876f01fa0294286821b0b8a172440286290c16189c29b8539101a03b2286c0a517de21a2076c97d01da0bfc5d843f382520854052850d07e514c601c80bc8a1b076c49f87e3164113ae2f2859d113d0fce1f9824f12c6099c34287990ae6131605289690d0a1dbc3b68011144d0fce13386850f3215cc07e824f12c61f043b780a5051201d421c87bb08a21e0c1a483f30436172431480bd006e0e4441343f3814a13dc3b68039056202f4452888687370d340e484cb0ac629dc10a844b12950d360e4851f00660d3454e87a5178e0e6a1a6c033069a0e6e13286be869b07241a6824f12c50d360e4834d05de00cc10781f70c9a207c02b844b0dbe08d40f487410a52123c3c480c5033a092c044819b11f10d3601982630df906561a88353018500ce01981c9032a147c5508a770dc2114444b877a85af147c5508b92832b00cc0e4819504f609f44b1826504c61b040fb86fe832b00cc34f81c904ca098c12786ff12c606542cd86c105de23a4052882d00ae02dc073819d16e60b5c17a813b08961b8216bc8e916e6196402e82f48553123c0be81a083eb0054052836306d213bc1a88535095229bc09482ab0fdd06560e4803304c61bfc13286c1049e258c177869f014a20b402b81950cd615f405b80e7033a2dcc24786590a5204741d68af2833b0f1c57c419584c61bfc13286c1049e258c416805703ee1f743ea82ef014a147c0ce83ad0a52123c5b9839b018a047409480df0dc206545e4419d8fba2bcc1b1811d069e13bc32c853716e60f845a34033833a02945f7803282db0eb41da879b0a4d00d616b85f4806700cc13d81c9049e258c1328263006a05b43568adf0d8905b610781f7048e1c0c062855713962bb44904035833a02943b080330526098c132827f050209ec0e4819d01fa02943ee829d006a1ab40b68337113a167c2ce85fb0c460ff41fd83ad0a622ab4294416d849e258c32689230cde02940fa811d02521aac11a80750c0e18f4021816c806b00cc13d81c9049e258c01a81f70ce500d60e4819d049e258c019827b0fba0a74265803500ee0cdc0fb82a885af12942e142a9814a083c122810505520b5c1d6852915de2894117823516ad0b5e07e83fd134e18aa154c20f048e031412287dd0faa029410a8af304360eb427b85270a52221c577834d055224845128319045e2ea4071850d016a007c16b4035849e258c13d827f050200d40fbc2ef11d2083c275824683eb1f744be87d515e6086c1d683b103f613c427a852914de09144ca847302de170c40a4035849e258c3ee80a50df215dc107824502de00d409486cd029e08d4566818508b622ec4a883670ded00d63ee897d0faa2bcc10d83ad0762254427884f50a5229bc23985c2806707240ce826504c600cc3568adf0d8a25643558235037e1b0c21e8bda806707240ce80a500662fbc05280350ec107862df81e0806b093c4b181f515be029410a8035023a2cbc11a882d00ae07a40d489cd078e031406f808902d900d63ea8af304360eb4434852907c225dc4e640338392067407e824f12c607d4052803317422fbc052803503ee268201ac32101fa00d42f18621136e24bc164c3b1065e0ff201ac7dd07e500ce01a80330cfa167c2ce85ef0bca0a5c0ee8671046a22ec33d8333055a0b221f9c0a512fa0c8407e83f3075a0ec4294847303a60f9426243f386c60da427785350a6e12a425282af128107d61318bc104c625640fa41d394de2f340e98bca83eb1b3426586730de603f41278963046a2b3403a80770b822e8c08e81f5086a1c020fac23502a607d20e9c1d307e62752497ca67052e2f341f2897e8b831be433986f30bc618843328a67052e26dc4bf83e5179a17044974ba3814a1f543ee8ba317df269c3354959814a07744ac8a4e974725f410d88c709e221a41d8853513db0f94537487d87b20f1c5b042198aae272c2938525078e122c5b0419d8392147c1328263049e1a1c345896302360bbc0ce827b0caa083c4828af1001506760e482650d0e098c345824f12c60bbc0ce821910fa2fbc294858113da123c0678b61023a2e8c0e681051793) (q (ReplayFast.packedGroup 6 0x39401a871b0e42055c0d8c50b0ca215f44bc41ad814202da0abc0350e36039407e87210a1619442f581590472055c1d681ad02b208e40d8829704f609f4385820f048a2d24294822f091628920d8c1d516921bb20abc50b02ae06b622a871e82af03f435786510afa05640d6827b04fa1c2c10782471396055c0628933017621b401f8712835b193c31380fd07fa0cac59e86510bd6191c40287150cea147c52780ff039a07540e886ed0ad6124c2eb82790a3a19f429a40ed84321b72072c0350d1a039435180ed035a22b434441ad8aae225c22886968357124429540ed806a1a340768689033308241188aa90439065634389bf02bf08c4553412f846228a203dc0970cda1a641b48363069e2eb408c89bf0caa1a1c00880f7019a09a41fe830700f6161a092c44d0d2d03b622786a48043009c01080e306920412072c69f006a1a3405c812501ca0ed4343878b01da2aaa092c27b041208cc117821f043a043c015865481cb00d405c869f0d1a19b4349869901ca025c2258689046e03b434380f7176e0f8c1f288bb0d2e22a430f862b0c4220142f587dd052e299c1b481df01f70aac5e640ed962a26fa075c2690d0d039601a80b914761a3205cc4470d4900e634482f10d1900d607686910e8a1cfc33b874b0e92029401a8753130625d442882710072047410b80b904f60d343a78129024a04bc36988211512039423981a103521a5402e80c50ee2091a072c3b30a2e27fc2908a3d08320abc32b865d0b36188432086090b0603941a8835301f6090c2ba858d0bf206dc0d8846281731d4c10b811d130621444ba88e904e2029405c815f02521b4c4108125025e03ac23983f481d70ecc28b86770e7e1d144ff8521147a106415782ad0cae19742cd86210cca1d0c32086090b0614d429b8391069e0d441a980fb01d60f841c2857504860b042fc858d095a1d320afc3b30a2e1d4433d81e30c921f74096c42106d102e61d980a5017219ec23f83b30a2e148451e865d0c421994304836680731d2c34887530766260c428897511d209c412d8517014a19dc3a28199166e2bcc3a886210cca00e4369812d0e9e20840af80e5032a0a1c0d5823500ea2acc3224195814a0ecc579862101f6129c3f9415f88e6145c33b873f0a6a14dc251845d09be0cac1fe80fb090a2504258859e825b1a443a587530a2e11fc59b40398d2202943a5875307662bcc33286210b62166c28b8b370cee1cfc3a2893f025a0654072845108f612140fe81ad036a2bd40af83e30072106c2fa83690eda1fc20fec5771282180c5b840e587ca0394203419588fe1d4a096c0a507662bcc2cd893f0cca06643a88517166e19dc39f85350a6e128c22e83e108a212143a18941072212c448d874c8137120c537403581da147c01a81ff04ee0654076874b0e921a4405286770e7e1d1433d86510c9215f43ee812d0e4e14741418285024a04bc04d824313b21632096c0ed0e961d2433d80350e9e09dc08e819504f61a440fe86d3047a0ed4359812d0de22084249892307eb17640d4423d8e96029432487dd0c9e189c328857d06d224dc00e85830b9219e20fec12904ed00d613b819501da1d2c2df84750e4e0a14094851d0d221d2433b873f0e8a07f41d683b1075e14a423983f5047a00d21fac3af0762029433b873f0b36199405b80fb07ea29bc2994035825e049428e87dd013615bc4fa803483fb04bc09286d3046a0a1414181fd0a3a029433b873f0e8a17bc30287dd123e03ec2c6824306a6105c32044758e961a443a480a50cee1cfc3a2823b08fa1acc07983b5024a04bc096891f0faa085c05287dd12fa0d8c1b4893708ea13bc27982af0ade16d42fa84a50b8606c40ba447d84f604b40fb86f0867b125c4984277832a09ec28f80ed0e920d3431486d3098a1d3c3a58691014a19dc39f87450ea219ec33086470ca219241da83b1075e172c3ee86b3043607ec27884f509ee07f4443872704ee0914123816f018a079c15882ad139e1db43a185f508b611f44988463067a19f625184de8c5303b41a6874b0e921a4433e86290d6519f628f80a5076a2bcc2cd864911221d0c33d8a99112d19ee28587508c530d3428f80ed0c522a645e885268c5303b42d3434d81da07d60fa844b0699182e2248bde8bdf224c5ef45c585822d122b6c0c511e5065628f80ed0bde06540ffca990ae50656076874b0e9207fc2f78195076a1a4405287510a1619243ee897d0ca215f4323880503761d3c08e86770e7e085c2d386d30b8a1c9c28e825712f614dc378882107ea124c0d080bd02de0054092809b0ada08fa2e2c74b076a1acc08e812d0de2124c0e445a7889e1d420cac6910e9602943a8850b0c921f7432786270ca215f4323880503761d3c08e86770e7e0d8c1b48937042e13bc00e853707ca04a4369858301e61acc2e2872704ae1bc44108493034205bc092823f0ade169c0ca458386d20ff405e808113620b1419c80410b06180a2e2c23b003a17122f7c5bf01da07fc094834d8da611241a6409b840a106404d45d980ba19122e4c23b0b8b147c33b873f0196049409685d88b830f641e389308b7f03b40fac4470ea102e605286490fba25f432786270ca215f432388050cee1cfc3a2836309de14dc29a894907ca12a4252833107fa03ec0fa80b88ae71d3c2938adf0a4a) (ReplayFast.packedGroup 6 0x250219ac45f0613108c1af82b10fde02f20ddc537082e13b40dd418d81fa0a5c19083ad075e0ec41fa81590996063429b853507ca06bc0f0807d017a0b96051809906be2d24379847c853f0a7c0dd428389da298c0ddc29b0845063628f82db16921bca097c0e501fa0fd403684cb02ae063433586650cd2199c2f587dd0c4e200c14b80ff134a2cf41fc83fd10e207340dd82830e0a09440e787390b1617fc19c812f012e26c20ddc76b07c210e41728704831b039407e806d02ae06ec184862b0c42188c2f587dd10060a5c43881cd05061c145dd8251031a063c0e7873913960cd425883e1043221d423185350946137c19582af0b1d118e27782af06c10cd63b580fd07ea0cd440d83e11282116c10c8864866b13bc1b18097025d0a0e09c8493050606a402e8a030446036426c430981fa132c4db8b3d07fa0cac18485e30bca1f742ce880310e20a0c38283351362025c0978462866b1dac19080fd07ea0814196c08101750a0e09c81eb092606841418b1d0a510c2607e83fd06560fe41f08b3d136e0c841fa815909960a5c07f81cd05fa1dac10282fb0612094439c820b043221d443285290506092c06a8a4b04450c2614b81cd07fa0cac382813909260684141867e85fb03fc07e829707fa2cf44db83210a161944324857d0fba278c10282fd13620d8405184ef0a6a06bc3f780ba8377039407e83f500da055c0dd862b0c42188c31285eb0fba200c14b887108721c140c6818f1776094439c84ad103612ac19682ab061106ee07280fd07ea01b40ac8157006a26dc1fc83fd066a0cb422681bb0bc61f7421c870508c612ae3b583e1041608644e58865095a12ac3dc8bcf14bd12b627787cc887304e40f584930352224c02e80971406088a0ddc0fd07f21dac1fe832d07c20c84065851f052e06ec172c251039e1ce44a6821908b6272c432406d8996039407e803500da1b9c28586470ca2192432788050bd615f43ee862d0c4e0a5c4db84ad098a0ec417283e107ca12cc36a86710db6132c065851f087213c616d89b903c113164db86d50ce21b6c2658b3d07fa03fc10282fd06022962256c0e501fa01b4373850b0c9e189c4db86510bd60a5c2be8647100a1b5433886db0996032c01a84ad07620b941f083e5098a2eec21cc251039e1b4421c8814898b0a5c36a86710db6147c16d8535035e0784259c07d01750b961d886e70a16191c40286d50a7214dc0d78519086e0b92256c2970daa19c436d80cb0a3e0fe41fe83e1065a06ec12881cf0da2253421cc21908b6272c4c841bb967a2f6416d853480db039407e81bb0c3e18ac31188050bd6200c14b887103aa07440ed87050eba0c8407280fd07ea132c065851f006a12b416e84b107ca15ac03685d70c7209e428e8535087212ca258c2af101112b638284930ed60c84065851f05b6206c4a0852908b62c7216dc51d0a32146c13c85db0bf106ee07280fd07ea26944db81bb0bc2178c2f288050c5a167440188710ed6293416d83ad076211d449f80a301320d7c23ec9f511a2108a23ac76b0996105c1f08529169221d4382821908c7094439c4417934a0fec29b83390a322e1430042db81ca06ec2f2880310e203f41fe8b3d0bc220142ce8a4d0ed626dc4d283f509960b6c171c2fd060218ba16dc999040b0ce430085ff0bda162c28c89e68377039407e89a507ea032c28f8035052e07540e881db05b60eb41d8845108ea0f942b585770bae105c13c81bb0cce200c4388200837703f41fa84cb040214d407e89a507ca01b431c81b305c6118a0d9c50b0ca215f432381bb0c9214d407e89a507ca15ac2d4858d136e2504255845f040a030c0d9820314f602da23ac4cb0a3e0fec19c86010ba609e411d89d6882f0eb428c8b490de6254216dc0fd052e076c0e881d5136e26941fa84cb0196147c59e83fd0ad6162c2eb85ff04f2147420b833905b60b7417e830108720cc429a862f0ccd105e07e8297007e105c528866a88c710dc25944178a3a14d4251832b03aa073420b849309bd10665b1850a882f116438243f58d0615ec4da4367846a11245ee4217876a0d9a0abc03502ae1b3c10b834d006a055c36782171562112438f436781fa0d3e454834d846a2f72183c0fd052e299c0ec8a60842f00d43908217050f111c38f4013850203f443886510bd6299c32786270afa0ff42298337017602dc00987ee84ef0a5c0ef892e842f00d438d80e50e4221c432786270c921f74328857d02ae03f426582170d5e02841da823d904a02f400b8582842f00d438d80e50e4221c432786270ca217ac323880502ae1b3c07e821704ee09ec13e870b041e0914123853b050a0eb411e848b0a510a160f383fd065608f4141c48b119d09de3898277075a0a0c5a4884a85071c8421b85270a52272c5a4871d091613544998a870b22031451284fd049509de38d8721136e1c543878675167a0fe41f084370e3a21b411e870b0a3a094430b423d8432272c4994219878e25da10bc44d0e4107fe38989630a3a09f41c88535162e14dc25182c10b220f8448c415782ae039401a871b03fe1abc0db85571162225c38941ff806a055c0fecbc3036f112c38f41b58e3e056459180fd0e1e19d452784570bc2178c2f48713100a1f7431389b707fa0cac1978337087e13ac38e84ef07220b04480836082af))) (q (q (ReplayFast.packedGroup 6 0x10203fc07f013b027458a894f03ae00ac30d407f80fe258c07e80fb052e264c0ee829f929e28ec119820903e204dc08a87030a02155c1bc851283e300ac4d640fb8a3a206c1f285e90c4e01440c0409d962a237409e81390c35020e28e881b07c60b244f184ea80ff03f404e8051037607c407d808300fe25920f8c673145a2b7c33881dd0d0106ee1f28b3d103618840c8c7dd119103ee04e820b1476253c01580fb162a26b207dca3b129e00ac02880fd0376187c3158621100a15f43ee8321017a0da4464829b002e206c29a83e3032206bc3f780fb03c106ee51d894f005603f44d283fd03221b3456f84d10dc9064611d851f03a215ac2eb89c704f106061fe89b70bc2178c2f288050fba1674036409d81fa0a5c2f085e30bca17a440287dd0b3a189c59e83fd065a0ff44db805100db26d419080bd06d223244d8829b053d014604b8a3a809f01b413e827b01ca03f40ab83f500a202741d683b5009e1ce4363820910f62e9c29480c51779013e149804e82df082403cc231043d013e28583ad009e09f413d80fd0e5619442de857d02de01e405d404f81fa142c3278627134a19442de857d07620ed405b828104fe162c2c283ad04fa09ec051804f0e5605be10582450a5205bc0f8409d80a2039407e83f500da09fc140827d04f6055c04e8739041221ec0dc86e703aa064403b818104d21b1a0c0c245174e03142b280751396060443241b9841206ea0c8c24502de21ec05f876b0f2a03f413486c7174e03142b289cb10ca116c0b98191055e12241fe862f0c4506461718303060216ea0b9c941102a298c1fc83510b26188204ec0fd07ea142c328864f0afa189c1fe832d013903be0dc84de813b03f4285864f0c4e0ff44d286510afa09fc140889d0176028c04e81d5058e1fba04ec0fd0a16193c31389a5050209fc2c686490fba278c328857d07f2227453d80a3014202ec2c585850aee180c1fe85bd04fa09ec04e8303060206440b7872b0416091204ec9e31282013c0b9819108f20b1c19c405180a20eb410080e501fa0144285864f0c4e192431686510afa02dc1d689a507620ebc1fa82e480a3039407e83f500da09fc140827d04f6055c28f803502e21e5439c8705120a21ec5a480bf07462c741ee86c705f62c0c05085650996075c37388b100a203bc2cd859d0b56188c5df40518aee162c301858506720c742be85ad013a014406641d7841222d20b8c0fd0a1619442be81ad01fa142c327862707fa19442be832d01fa142c3278627134a09fc140827d14c101b603681d70d8e09a40b8429f858a13ac102417180da075c36383b501ca02843ca80fd02e21efc14f866b0cca19a42f5857d0fba189c14b8a67017a0da459e80ff115207742d7429f83ae05c43df870500da1b1c1da80e501421a0c3b580fd02ae0a7c2f185e50bd21f742ce8627119202f44db8b3d07fa0b2429a808114dd0a7e36380fd052e094c0ee873916aa1b9a0b8c06d03ae1b1c1da80e501421a0c3ca80fd099605c433586650cd217ac2be87dd0c4e0a5c05e8369167a0ff407f801713620b1419c85830bfe07442c54171899601b40eb86c7076a039405086830ed61e5407e829f0bc617942f487dd0b3a189c1b480bd136e2cf41fe8081136205c214fc4cb03ae01b436383b501ca0284341879501fa055c14b829f0c5618842be87dd017a01f4464881b0a6a0f940d7815d03c10a7e36380fd076a02841fe829f142a26c214fc0fd076a0ff407f8b3d136e094c39c820b0e0a132c341876b0f2a081445888b50dcd075e03680e501fa147c01a850b07ea191c328864f100a17ac313829703ae0a7c0b3826903b21b1214fc9b706420ed41d886b504ee1b120b3c0fd0a16193c31389b70c8e201419086490fba19442f589e307fa059c197827683af039407e850b0c9e189c4db86510bd60a5c323880506421924316857d07ea01b414f8269031e073c0eb81d50d6a0b7417ec43705fa1464205853707ca113418442fd8762250450e42dd8996142c32388050c9e189c32885eb03190a7e26580e501fa0fd4036851f006a059c1d683b516921ab20b3c0fd0a16193c31389b70c8e201419086490fba19442be85eb13c6059c59e83fd01fe028441289b1017a05c6162820480db039401a806d0aca0a7c3ca876b0d061efc16e870503b2032c07e8297154603f42f48627059226dc2f187dd0b72178440281d9167a0ff419b8bcd09d613bc28c89370a4a0d8c2fc8473014616242ba804f02e2064216ec52715b62c7214fc56501fa0fd455180fd0a1619442f582970c9e189c32388050196147c0b381d503b2063622682fc82cf142c327862701fa0ff459e86490fba278c32885eb01fe26dc14b8647100a0c840978535099e2f640d78167007e10620b3c50b0c8e201419086490fba278c10282dd08860cc2097c9e309de2ebc16d406d80da039407e8157025e0eb40c68b490e0a0a7c33585eb0afa0a5c12881cd0e72082c294848b10ea0314525824b0446289404b897302cd0a7e0ab806d025e0eb40c68b49066a0a7c38243358a3a1ce410581ba853f14dc1f082510e720a0e10c8b24837708c4445418d80da04bc1d880e501fa0fd40ac84cb019600d428586470ca2192432788050bd615f4316862706420a5c226818d1776063c0e781bb07ca0a0c29a8335053e) (ReplayFast.packedGroup 6 0x1b3c26587230a2e1a341d980fd103609541f2826d0e2a1c3c33a81cf0d9e132c39185170d1a0ecc07e881b07ca0f8c38a870f0cea0ff422d85e10bc6179440287eb0b3a1484180832d00ca1144102445b81ca1b3a0e7c62b0bd62c840ed81d1073905c628b85e10bc620143f585350a42128c41b40e58d1a1c8c07e83b309961c543878675164203fc0e88418813723a42304073806a013c2b080e500e6026c13d817102ce09ac3e288710ca215f411885f7113a196c04b89fc82e309f40e780fd07ea05c422d870516aa1ce222dc3b30a2e03f413f828102b2142c32386510c92193c402857d0fba189c4ca89e300260cb61d9832c82e309f438381710e7604e41da82310d92089447482fd8152196a0e7c6a70d161a3c136813904621a1c0c7c225031b23a44df409b82b2026c0b380fd04d60fd43b787990f8a21c432386510c92193c40285eb0afa18b43138bbb052e26dc0ec81cf031e0bf40ac818c82cf09ac353409b82b2026c07e83f502ce145c1d981b310e2116c30f862b0c4220142f587eb0a6a0a5c29084a3039a11cc26e8b2a88b71c143b583b30a2e206c1f1831f02b20ff419582e305ae1efc211c1eb066a055c33287eb0a4211cc27243358a2e17842f188050fd61f4a16bc51710360f8c07d847f09d6212429041b390360f8c18f86470ca2192432788050bd61f7431389e302ad059e07e83f502b21dbc3cc87c502ce21c41da83b1075e191c328864f066a20142f5857d0c4e14dc14b827707ca2d7c172409b8d2619b435386a50d16145c1d9850b03c6191c328864f08e620142f586270a6a03fc5c78b3d0946026c54086a280e700d4027856101ca01cc16b81b3084610e613586e8884709ac1eec44f0f8906ce07e83f504fe0a040d986e90dce1b5436d83b30a16004c328864f0afa189c196c3fd065a10620d9c1b3076a09b40b8c0fd07ea05c43e241b381fa0fd40d983dd0e0a09f439c86c711d21184466439d8766145c2c685a50832187c31087dd0fd624dc29080c1090a11ec1ce8814883315dc30183b30a2e26dc1fe82e3102a0ce423d8417855a2f8c29042e3890a0b8c47143dd8766145c07e827f0502142c0f186470ca2192432788050afa1f74313899513c626dc1fe830106f2266413f82810aee180c3c6437988ee249a0d9c0fd07ea09fc140827d0f321f1443886510afa09e42eb89990ad501ce01a804f0ac20b5c0d9826b0f8a1ba443881d500e506ce07e83f5066206cc1da826d02ce1f12198c6e90dce1b5436d85170766142c40d86470ca2193c1f188050bd6189c0ab41b3866203f40d985e10bc617942f488050fd6200c31388710f8a1efc28b83b30a6a14841fe84a308e60cac26d41b38662293c0e681db03a20de40d98667100621c41d1c7c506bf095439c41b381fa0fd419083350a6a128c0d982550e720d7c39b41b381fa0fd419083350a6e0f942b585d70ede1f140b3827910e20ec4327862703650de652781d103b603f41fa83790cca19a433387eb0c4e200c4d289b710e20cd43b587c50766148459e83fd060229b21bcc23b149e07440ed81cd01fa0fd419083350a6a14dc25183e50ad6175c13c83790ed60d7c3b3437981fa0fd452785370a6a0ecc0e881db01fa0de422e848512810de6290865f0afa057405d435f8766142c0f1864f08e6189c5ce84e0866b145c3b787c502ce0ec416d433181fa0fd419886e90dce1b5436d85170766142c0f1881b0c8e1944327848307c620142f5862704ed0cc607e83f508aa07743b587c5149e145c1d985e10bc6206c07d88050fd60f8c1db84ea85af1a940b6c44f0d11039634687230cea1c3c38a872101fa145c1d9850b03c6210c32386510c9e09ac23988050bd6189c5c783fd065603940ac815700261c7c0f584e482af2cf430b40e58d1a03f4390850b0c9e189c1fe832b08e61b3c22a871f03ca1392027c15701ca05b40274187838a061a0b6c0cb046622f2027c0e5009e055c360816d162a2a94331416d809e039436086e108960b5a072c04f01ca05b43d88871065f194418ec0f10afa06b20b6c04f02ae05b416ec20904622a9c4f2821e858b268c464416d907a1ec204ec6ff041226ec111405186662262027c04f01ca055c028809d04d205b2155c2c5030105b651d82ab129e00ac0b682c7962a22b4007416d812e03f40b681d505f50aae51d809701fa076417d41818bd2189c07e81bb030105b637286ab0aae2eaa028c04f02ae014404ec27b04fa258c105824500ff28ec4a7802b022226b2028c04f01ca055c01a807f013a014451d8097053e0aac58a83ad0a4e05b42ab8308853f03f449f81db0b3a2b52028c0fd03be0a5c2f2859d00a202da04ec03501ca055c027807f075e0ec416e82c7013a0a7a172c32109e1027628e809d0bc2178c2f288050fba1674190897b0a6a263425289dc813b03f414b81dd01390a6635a80a90531027604e8992858f0eb44b185270416155c29482e502da1c0c16388e904460c26054800e85cb258c1da80fd05c90c0e35586cd11d202a431842e59476253c04e802b05ca077417dc579052d0b963558ba50d990b760ab8051009d0b1e0b6870303361f644e6407f81fa01fc02882c500fa168c07f42c58bca17a42ce8627094e02f2155c6cd15be1b9207dc1df066e22bc14b40178536005c0ee8a6f0556)) (q (ReplayFast.packedGroup 6 0x1b6c28586510c92193c2be87dd0c4e02f400a812b075a0ed429385290d5615942488aef018a2642095c0fd0026160a04dc2310dd101ee2968001003609ec13f8281006e00ec032820b023a01ec11180971356047404d81270e09026e105822310f6171c5a4407b841604743e2806d8fb626aa032c20b023a1a9c352887b0462142c11180bf048a1a2432886490c9e16b43ee862700f60eb45a4803f824e1a2a01dc11d103100de13e89630466082c450401b8a5a0d6c01a85170766006c346867501fa019413580370e4206342854037803614b41ad8035013600dc11a86ce806f006c296835b006a1a3403287150e1e19d41d98001036a132c1d9851701fa206c1f2812b024200dc2ba856f0c060a4c01d803f169a178c2f487eb0c4e14841fe84850671019604d852d06b600d400d868d0e2a0ecc28f8001023a09ec13e870b00ca1c8411c826d10860564357801300da2c32032c01b0a5a0d6c01a809b0d1a000411a80650d9d00de04c8036813714b41ad803500361a3407e86750766145c28f8001023a026c390850b0c9609b442186470c9e28d413586af100a189c59e8b8f07fa05c40c6c18d036505c647484730e1e19d413f8379161a079457b86428137006c296835b006a0a6436783b30a2e1a3407e809b10360f8c1f2851f108628d413686af04d61c54387867517ba05c4296868d01fa1c7c2b1832d11510a6600d852d06b600d41d985170d1a03f404d881b07ca000438a870f0cea22ec389803f0527048409580fd076602ec01b859d01321794311856f01fe2d3204dc52d06b600d400d827d0e16083c13d822f00021a3403286cf02a61c7428f811d006e10d40508b0d0d5e210c036c20f120a2a24578893280cb0a0413f87150e1e19d428b83b3024200dc53d858d1332166c3f5841d0a4100de1d9806c8037147c0008037003603f411983f5013609ac0328231066106361d9851701fa206c32588710c8e1944324864f100a17ac3ee86270a6a293c07f89e307fa11740e883011281019607e83b3023a205c04b807300ca02f204dc01b006e0004119811d04d609b404d412d8416088c1188302813709f440b80971352026a00dc3b3000214b41ad80350d261a6409686a50c9621c413686470c92193c40287dd0c4e2e3c210847b090a006c1b4412d846600da04dc50b0e720206382809b0d8d01ce14f815b0302293a032c3b300c901b644e80658b361f740968a3c806f000408e800590f22832000c52d06b600d40278073006e08cc296835b009e01cc01a8037041214b41ad804f000201cc01a8037000a258c0328480800b14b41ad804f000200143748073006a00dc516870715ce09a43644065843a087c0158986800b14b41ad804f00e6000445d8a6a800709ac1368be7141a0874181802b00050006296835b00ca14b41ad80730a12000413e8739076600d4027803701fa08cc00283fd00da0204105821f012e02f42cd87dd147a106c1b4406d84d603f4284827d0e7209ec1d9806d02e61b3445d8acd0bee1bdc03a88a90c361c0c09e8043173105ce1058a1f043a087c015814b826e18c2036c0fd0a1209f439c820b04f601b4117814b11761bdc01f82930b6501b6284827d0e72082c10e821f026e01b4136829880db112c284827d0e72082c10e8137043e00ac07e89a5050209fc2ef8418800b18ac2be895317cd0006296835b00ca09b41d985170a5a0d6c0398035009e00dc28480fd04d6206c12a831f07ca1ce4105817317ce087404b802b031a000c181829f000206043158a4f0afa07440ee89710739000e50f8aa70c3500061d980fd07fa09b4135851717ce0634015809710360f8c1f2831f053e01b452781d103ba10640008003000a19cc09b8772831b1bcc09b829882e714b41ad8035009e01cc119803681cb028c298406d8bca16742f187dd0bc2201407e829f00d9030613680c10d0d019602786a7006a01cc01b823304da019434340c184d628345f3818d0d150196104821d147626fc09b826b0d1500de032803714ee1a3436780e504fa09fc14087230766145c07e87150e1e19d431586210afa1f743f589370a4209b416b8999076e11dc2b581730b520302072c6cf0d1a03940db403780ca09f44b1827f050209ec391868d01fa158c1718235159a17dc19a862b0afa02ec01b8843106604ec3214335899603f438a870f0cea01d403b841881cb09f4072896285c71b3c265827d12c609fc140872301ca18ac2be826d05af03f438a870f0cea26641ce40e584fe0a0407e84cb0e2a1c3c33a872310862e8420c40658e460ecc28b868d01fa1c543878675103609ac1f183e50dda01940728159065a0ff419582e305ae108c38f432d8e46145c38a870f0cea187c3158621100a17ac3f585351642148425181cd08e61f7c26e871e81cb1b3c072868d0e460ecc0da84cb0a2e095407e881b07ca09b438a870f0cea187c31588050bd614d459081af03b60e72072c68d0e460ecc0da851701fa206c13586ed07ca0ff419580e503ca0cd2032c7230d1a0ecc13686af130a09ac37687150e1e19d42b1806502e30564265851701fa206c1f28235159a05c430f862b100a17ac29a8b21035e12ba0b8cacd041e07ac0ac851701fa206c1f183fd065605c40ab866b0cca1a6c3f581530a4211cc26f84c902fa073e574882c80cb) (ReplayFast.packedGroup 6 0x6607c858c802f03543ac40138002004c22787b0802b09543994013800214b41ad80350e36255c296835b0002013c3d98a490a5a00041ad804f0f6609ac296835b006a000438d804f0f660e6c06586ff11d2279451d40078466253c51d822f0056043c33140018a5a0d6c01a80010036007434686750e1e1c5400a8721002e001c28586510bd6191c07e80f700e6028404c80a300fa04c41d8835d0216043416d8640800f0074296835b006a1a3400a87210a1619442be80fd016e0074296835b006a000408e801b0e46005c367827b04fa1c2c34686750e2a0054390850b0ca215f42d686490fba193c313820f048e02fc00c86af006e1bb429d80fd136e191c38780990146004c1d8835d024627d42b78007040e2e0c32040138d9e09ec13e870b041e091407e871500260a1438f4037841e091c4828036803303f405083b5019a209400c812a806f03144168b751265005e296835b006a007434680150e42142c328857d0bd603f4000801713a60a5a00bc52d06b600d400d801d0d1a0054390850b0ca203f40d8857d01ca1c543878675000209f413f8281135602644cc896b0b1a15bc2e9811f04f10056296835b006a007434680fd0e2a1c3c33a801b0e46000401b80390d9e2ac438f801701ee17842f285e9100a167431389b705920d3c1d688d1007e02f400a8041007a0d32020c4eb03a614641f28569148e15fc020403f8a5a0d6c01a801d0d1a028c04c80fd00360004391803700721b3c558871f002e03dc2f48627069e179c2fd81d90e2a1c3c33a807b066e134c252803e80f714b41ad8035003a1a34051809901fa006c0008723006e00e43678ab10e3e005c07b85e10bd2189c1a782c9136e201438a870f0cea13ac28c803f92a2048c2ba4017803a14b41ad803500361c8c34680390d9e000401b8ab10e3e03f438a870f0cea01ec01f89630a3a005c1d783b1010617842f288050b3a07fc4ed84ea8107147407e870f0cea0a5c0ef84eb135e19aa00bc0fd0376005a01fc07b003a14b41ad80350dda0004346801b0e4600dc01c86cf15621c7c01f86af0e2a1c3c33a823b05de020c1d683af076214a4239848f126603141b280fd052e299c13c82db03be175c27585b70ae21994252840b0b8604240ba408381fa06ec07f80fb060d01ee00e852d06b600d437680010d1a006c391803700721b3c558871f007e03f438a870f0cea025c04c80a300f6258c28e8083075e0ec41ae8131081a178c310866504ed020e07e80fb018617842f185e9100a1f7431380828187147407e881b07c60f9407d809914ce16342d28a7b0186080c084823f0ba2173c313866502ad01ee00e852d06b600d4000868d00361c8c01b80390d9e2ac438f803f0d5e0bbc03d83ad0a52123c5c3893280f7006c296835b006a007439180010d1a00dc01c86cf15621c7c01f86af05de03f408e807b0bd2189c1a7407b8d5e1a3407e8723052e07341548933078e2e1a01fc6cf01fa1c54387867501420ed410b81bb0c42064400b4039803a14b41ad803500361c8c3468001006e00e40fe86ae8073056406580a1076a2ed414f8180806f00dc3678235124a1c7c13e870b041e09ec11781530e3a10f45ee4037824e1bb456f81b6803b000408e88170a5a0d6c01a8001003600dc03d801d007203f41fa8097007e01ce28586470ca2192440285eb0fba0c8407b89a100e500fe01f807b00721b9c363815f08c103fe07e82aa81ef03f40c58296807f025c00e80fd00f600dc01c83f504d20ed407b803f0a1503de03d803904d21b9c07ac1d70e0901f632786270c921f740d9812f07f901ce07e864f0c4e26dc32885eb052e15f43238805017a01f401f83b507620b6c13b853707ca0b9201fc6490fba23240d940398002006c01b807b003a047440b8097007e0eb44eb8001006e01ec00e852d023a0d6c01a801b0072205c04b803f07620ed41d6829f01fa149c2b280730bc217942f488050b3a200c313888d10e211d43634073812e00fc1da80fd149e062c0ad80810af602f201fc29f01fa0fd403981bb030202f452785990b3616740ee88050fba188c1908b8f06d20ff414d89b1055a081201cc0fd07ea1dbc3cc87c50a16191c32888050bd615f452780e503a2062c0ad81db017a028404c812114f615bc2c685d512f609e200ec001023a14b41ad8035003a00e401b807b0d4a007434481950a5a142c32487dd0cda000408e835b006a03dc1da8269036600e404b88c8803b01ec352801b006e000408e881701ea1a1c4df801d007e1a3a00ec52d0002047400d86a700f600dc352881701ea1a1c4df850b0c9e189c32487dd0ca217ac3238805012e14744bd82510a6a1a2c3ae810712fa1a64349866d01fe0da41b1801d06a6090c2b7858d055e0fca01fc11b007d03d628586490fba19442f580970d321a4c336882501ee0ed407a801d03760d8c5a6835316b5005e07e80fb0302299c2c5857f052e206c1f1817b0c3e18ac31088050afa1f7429a80bd002e0da20bdc0fd01f6060453388a9059209dc335857d064602f20b8c0d9078e01c458d817b034d01ee4ab800080db0894553806585fa1b2201dc5630fd100de000811d04fa00dc3478739041201b201bc52d0002006c01b803b050209fc13d811d0416019403d809b10f6088c04b823101fa09ec000852d0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x39653e82410e3e03943e042418032112c36f420584da1bf450586be8147028c35241b18ab6098c13287050d8e06b62498838831b083c38540a381461a3458786a7008e02dc34e818d049e1a3c10781ad07a60f0c5b0835514bd06b6127868f0246011c05b869d04c60994345868711d203e42c0418d808e02dc34e86a1031a0f5c093418d831a155c293418d886a1a8a08dc20f120a2bc45b040f981561952051c0a304661a92076c04f0445030658d85288147085405180c10d3a1a94353820907160d54282868704a61a3c43c8a290a0203a608a843081471a9400c80a30d1a08cc49286a281470814346403b84da1a9a00cc0ed02360064052803b04ca063201dc01900762a0a00cc11b00760a14076870f0e2a19d4385851d0146140c28580010c8e194432483f1100a17ac4c6853701f2094c0c681b101d200642bb8a7b0c3a06b420641b1850a00ec08d80a30a06142c32885eb0e1614743238805099a14d2051c2850e420d9c051411b80760a14076827d0e161ce402381b08077111c142803b008e141c390871d023608d43078514823700ec02380a3850a2cfa01dc11b050a00ec1ad8001016e1c84363829f0e8e0f4441680a30202015c0f480df01c6090405a802b0fc10a7e05b829a8147083c578882d11d2028c48281e90ca614f441a429b88961b9a08dc0ed01e2028413b811b050a099439080b70a0e06fc38e411b81da0284078811b04ef140c43f411b850a00ec14c80b7008e1b3c13b82690e36156408d429984ca1c820c6c50301da142c32487dd0ca215f44b889a101da140c28586510bd603e43238805064219243ee857d00020fc40c0818c850b111c14241f18462087410f8aa703e10a4e237811908290a16142844b03721b9a142c44b007603b4265852d016e08cc2748507118a0a140658a3b052622ec59c8ae306fa1fea149c6e3162a2812142c23312c20a1445d81bf0db21b84355833312ba0ed441142858dc609e636181d704d21c0213bc0ed09d20774050895d14a618342978b408487094c39c423f8fa227ea11cc32f0a150886005800d1359085e13487048077132c29680f5008e140c01d872108961b3c53b8a450ac500ee26580f50a0600ec3e2835f0076132c07a8503040f1f14101c26d04d604263828081009e234a01dc209099614b4119803b03fe000c374403b8a5a132c084803a8317115c3c140ed8316140c29686370d4a080c0c580470d1a140c352823301da062c023868d0a061a94102c2330131080e0df868881db080c39c825301da1a1a101c0ed145221e4015835b016507fe52285630fcd07f612c86ae80c31964012806081a30bac068416b846a05aa0c0c5170301079e1c587e480ff082403f4073841601ca095c55b02550186176806080fb156c03e41e1901e2f1a003c209000d077e18a890683b7032c5c641d3879228420e8c493141106ee1068b18836f0c4c5d9418b888e062a0dac4550d1106364ce818c836302940d7c50b0ca215f442741ad86a20f9a07ac0f50f8202dc22387c48323114c3c1410781e206b207ac0f5161a03d4083826d0d8a09ac12a87030e6e04e4474830905e103d61338517020e06bc07a850b0c8e201429a84a303222c5c0a98a8716f106460d780f50322142c32487eb0a2e191c40285350ca215f43ee899511c20edc25284a90bd603e40d8809704d6041c0da8bd502720bc20dac19101ea142c328857d0c921f7428b8647100a26540d788e10fd60edc29a84a5095217ac07c81b1012e09ac08381b382b208c4009820b044106c64ce899b13b903e607c81df052d03d61358107016e03d439040a391d22bc4122817702fa194c3e880a310c906be0838447035d028e02e80a2835f09f405b87210e7208c4136826b0e0a02045f041918322065612a868e8323041c136826b031f1a34343868b046204e40c74107816e041c37487c508aa1f020c0c5190a3606020c6c5350a6e12a4572418189de0b12083c267020e1f0437480b708aa1f12083c18108961b3c135826d04aa041c368418b816e1a92072c26d0d8a09ac12a80e50e050606135871f0e0609b4362825501cb039439b417b8ab228820bac0f101420bea0adc55d14ed00660748018816f02dc522800082af1b2413586ac816f000405b812302ad029e37b8b1b014d055e05b814b0001048643081510a4e04842924151879a22120a5c12f0ab204c657e8b8b023504be2ac8a0e825714942938b0309160efc5b0412784ca1a1a091c55904ca098c5944121891e047e1df86bc82371bb429285271606123c1df8932816f02dc53e8000821b0e5c511410b827e234a05bc0b716650426119898b162502de08480b681cb23a407241098896252c136826b04aa258c083c0130606234a07fc7d101bd03ee47489f901c503de57889d081cb0c244de88d2819b082400140c38df61c7205fc26b0e0102de5868a0104d61c0a051c3cf01c5026606086a68093079c024815102c901260f3804900e9020e2fb865280fb149c1df88750a4901ee08a82a680e72eb40e583a90495013e09f81370ca5010652586e68027004c01bc139026a04f430d40138d9a04fc0a540018002004c370852d06b600d438d80370072032c16e403f846221e201cc2690d8100de00080130dc214b41ad80350e36075c37f401d835e078200dc3110061) (q (ReplayFast.packedGroup 6 0x210c4a580ff014a099c4c1829d12e21e640c0819303a20f040d6c0c5035a0e641ad829d014a201429b81c7110e2bfc182849b05620eec2058a750c25064e47481eb11ea196a07fc8430042140c28586490fd6191c40287230d5e145c0c98473091a12542908933075a03fc1d583e111c206b613d856c81ff031447480fe832723a40f588f50c85047e08f871e831f156c57e416b889e00820adc1ed105903fe27f864315e2092c02e81c301fd04ae01085030a16191c402851711c22abc095414b84da286a095c0210a06142c32388050a2e265432487dd0ca215f400083f11392267430c412397aa09ac42d402380461a7208fc55b0d5e06b4376407d8dca156c36681ad0d5500ee0a882a90a5620e408f40358a4a2c0c293848b023d008e01a8023003204ac35140358d4e099c353819500761a9c010826b031e05b2019c9430dd9008e010850300021a72010c0cd00420d6c28f80230a5a00cc3c9807d0402008c176802300661b1c0668021006a03961c4850480fb008401180330d8e00d41c9807d0e42039438281231505039601182ed00fb008c066807d03720a6c3df4033804600cc14c8023019a00841ad852d041209a43828b490676064c2808413086203b2019c023019a0a4401180330531028e0728a5c8067008c134870503ae0a6a010c0230f4e00643df80cd006a028c01987210412052c03e800109d2141c3dc82c110da21340ad80210d8d056e03e87b101fa0824134895d0e0a183424985eb052e194c076804f039a0c92019c0230f4e00643df80cd0a5a011c0d8803280432c7423082230042194a0a5c0cd00461e9c00c87bf006a028c296827b04fa1ce403e887b0f62000429d84e90a0e14bc3dc886d02961b1c58e828282970284529412387960b24474828915a21f4416a40cd80461f1415780230f8a09b4011826b02120d7a011c03515ae048c01a802301d20e54066852d02b6052c0b586cf006a0a4c541416b929e082451d817b015e18c20adcb4b1175052e05180cd006a008c074812306aa0e540ad816b02960a4c39c851d05c6077452785e1100a093c58b429386aa083c280829307ae2c2c294824108ce23a424e4293841e0a4c20a8009023202c452e81ca8527083c17b846f039505ae0b5812282f70d544a2415b84f609f439c820f0a020a4c122414b88961eba097c2650ffe1b02091c0cd004600d41c8814b025e0b92074c557112d03360118035072e156451f881d0246033205bc77d06da02361598b6e804700d41c8802302961c8c02380b70f5222ec428826512ea260c11480e8804700d41c8808d0296008c1aa8267146a09b442186af11d22c243214023806a0e4405182e5016e011c283871b0e3a03f41d98a3504da210c16086af11d2190c01182d3008a20b2086c8e90c7d023601a814b02b60434046826716621c7a046c39114aa0b04046884d16a1056e0a582670199052e495803481d323a4482831716f60902046c2d3059a023402583ff0e2d033601a8719003202dc38f85070e3a056c1ef4035819a00d41ad80e902f61c8428f852d02960bf43828b4904ca1e4a17ec0e902f60bb6131872082970d540a5403581d205ec3908047019a14b43d3803500320a4603e87be82f703a40dc80e90f021144373414b870e0f241b68a8b062214a2074c0e9111e03a4066817b01d2033445682ed02960a4422487a485b72a9458a875e8523006405b850704121edc54788b705221f9a0a5c237145a2c54514814b0dfa13e413486be8297006405b8507037e1eda097c019060e02da074c0cd0a5a052c09780e90d9e011c01a838b10be03340a5812f0a5a03a43678047006a0e2c13286ab05b62a0a074c14b019a0bf436f80e90e720e2c28282530d5503a61aa838b041603a217ec01914861b92097c559071e04bc3678047016e0bf436f414b819a2c4c453832102962c4c066830101450b9638c804705c90c06180855715be149c292848b063e02dc023871b178622c435743219626290c066431f83c21bf41348b9e860f011c5e243018e261de402380b681d32eb44a780e91571052e0a580cc85fb0d54503414b8246052a176c77900321dfa172c52d006a1c62171c24f0e3d05ee29682e3008e05ec01a42e38e3208d400c89250e3d0b6e1aa83d70982090429482db14c90b7613286c485b718ec2098bd685af082c3f642d591d224f2103c1b90e410336066820707450b264748b2d058b083c4828b64840f03343e28207055f099c3904207819a081a156c0af0cc5079e0238034819b03340f382ad111e1ba2156c1e714d50aae05580e283cf099c0f3429f892a1392142c0ab0cc5079e06681e702d61c8a0f3c2550e7209b4066852d071605ac42186af0a2a08a41c588e906aa0a140f3890505a90a161e5824186da1df415041ff815e003a0b5c38b12b503963be80b0819b033402380b70125033605180e5050a033438c87230e261c6c05b82ad076603f4274850706c21c7451a860d02a608d4107869a819b0a1429682410a0e235406687a302d607fa066c507003203343dd87c102d7054c5478a69097605aa120c241050b0a1438984510d9d0a164c082090466000c119828508a209b452480050d7223a44b3428588a209ac37b40e581ca056c072838f11aa1c6400c871e848302dc38c80b70f52033611b81590199) (ReplayFast.packedGroup 6 0x9b435785090e7209ec10782470a3e210c3268075018a241449980571246190c315857d113a025c00d894b08ae1c4c19f82b5008a05fa00dc0570086006a0bfc0d10061006e303813b003622020abc00f04f615442a38545097a0fb425b893304aa0d0c007827b0a12147c39c820f04da210c3b286af11d212540e480d10c8504b60078721025a111c586412d84aa003c28f827b0e16083c13688430eca091c3578905105a23a4062812b926607b43218343092a0486068859481f7099c007827b0a3e09b451a88430eca1abc107864d105a2414474805715e21f444998643079e0d0407d802d003e0c6c04ac1970129003e12a800f0e55020e2a3837b103901063738041046208940548082822f00644d641098a8e031e1d380c681eb05fc0c1800d0fa201d41e78b6681b323a4319801981522ee2007c26b04da09ec001800f0e121b2c49186330152042a007c20b04f6091400783f104d609b414a851f06b60064356892302ee014c36385f10c9e189c20383e10bba151c2b384d509ae017e31e813f01b1014e4a78a3b027e02ca00cc00f04d609ec00c805f0a12082c122817d12462bc41d983f10a3e03d4084813f0016089402985670a8e0f8420486210c461fac401850b09ce113c29082310eb50426491844f00260bc431840f58416020202fc20b048a05f44918af1010228ec329804f10ca017441680530f7e11243c0804517d5014e24a807c8033082c13d8245001e09ac00c8111022e04644a7822f0e0a00fe11886cd15d6110c1c0884d0e010066105801900ea09141f8851f06b6173430d81850a8a02a40298aef11de28ec071856710ee024426f4019841609140e0822f046608c403b8704801f09ac136820b04f6000c122800f0f6a1c24365892302fa05dc578863315b21f4402f400f841609ec122826b04da000c00786ad0d8205f40bb803f04160fac42985dd0aaa0fbc36288b708aa1aaa007c26b04da003c37f800712462794331813f044a08c441e400f84160914135826d0a3e000c1ad801902ee00fc3e8800e8033082c578824501ea00641f581c50bb903d642c83eb0a9207143e8408b90d6031a007c20b048a147c5788019124620b402b800f13ca198c071813f12260c3c0458594801f082c122817d001d020605489ac801f142410583eb10a617742aa83ef116e131c22a87f70606003a00cc20b0dfe006426583eb0a9201d407a846d0b9a08bc490800904620f3c1a0805903e601362018095071a013203fc44f0dd500fe1058245007e001c03f806d0101017e1e7805f1259041e015810f0c6503d62368a2480ff01fc3e34007800e1ec2036c55310a500fe51d81088077154444b40198e121bfc46d87028023265428b8798801f1aac3668af1120a038c02f899080070084281850b0ca215f408380210a06000400c8003001e1b1435882550d92156c090400f803200842818001001e000c008818f0e6e094438181d70042140c000801107a2147c0018914803b0f4401d40118006048c010850301ea003c036813903d6056401f801100ca0072036c021007e012e22786e8807f000c01ac2550e550046118814d02c9000e01085030002006400180110d8a156c01a402589161af2008c00f00060084281800100322bf42ad816b0dca2adc01f40038006055c00180210a0603d4007801102d61ba4562823100d90046007802104d6009404b80a90022186c02586cd0026047e118804880970084281850b04d6145c3398647100a012c29a812b094627c43804077889e1b32012c26b0042003c1058223089e004a00ec09b0449004622686f68007008428180f5001e142c328857d0bd6191c402800100320d6c0c480030d921aec3378517023e04fc0f2816b00221aac0968097004a067c0bb807500ee0d2c3b180e7017a060429a8297133a00720c0c6bb00420a0413f844d0fdd04b60b586ab06b6003c08f813f05e1047e31e80b3026e234a06cc1a900aa01d2025c0210a0606ba001c0210a0603d400780010096123424a80d902d6003c1058189002604b400140d991d2082c03289d10782031407f404b8042140c07a800f009605ac03e8189002623a431881eb03520364178404b91d20624010850301ea003c08f804b00fa004c31881eb0342165437a411f91d201f432d40ff81c2015c41f404b801e00842818001023e0a540c0809700fa23a415181590542079407f81a500ae012c22c8611068a0e34167418184ee008208fc517001e0084281850b0ca215f432388050a6a128c0c089710256047c17388e90c7e0b9c47482a7054610aa08fc0210a06000403e80210a06142c32388050a2e14d425181e5023e034c0d286f50696137a0c0c0210a06003c04b8001023f01f40f281cf01ff05dc11f86f480fb017409f8b90801f008428180010032003c132826902961c7c43386ec801f008428180010032003c4c281fd10960f440c4811f049e1cdc01dc55b1285003e0b580210a06142c32487dd0ca215f4323800107e200641ad80ff0a3e064c0528263053a25c403e803b0f221b14381818107a2003c0d689cc836309ec479400f8d8a23a4007860711e900ee2ad803b15fa1ab201dc55b092607ac295803b075a047433041938042140c00080190e3e156c09840ff82d60084281850b0c921f74328857d0c8e00041f8835b01ea))) (q (q (ReplayFast.packedGroup 6 0x1f44005805700d9006e019803f108623a400d894b08aa04ac38f401b807e210c145820f003500fe026803f041601e201fc033041614241ad803f102e0a2c3b28af1022226b42e680270a8a159c02280e311de0f6c4898185061603ba022c5cd020a01bc048808f030a2bbc26f403f90b203f414580cb0152011404b820b0066001c12281110232087401f82fb04d607540c7405981c2021406e404d84160164026807991d2045a026c20b00f201341e783c1014e088203cc20b05161d9457880f50b9a2422026c0a9041626b414583eb00f21f444c78853048a091c2aa818301a607cc110807506820132022c04500c9016610581d700b20f3c1e08221014e088c09e813505e9029e10580a901aa1d644d6405995820d6c10583eb00b201e43e881ad00e901e61468245038a152202cc3eb131e15541058131051a14fc42b87d100b2088403c820b015226b40c1841303f211c202cc34100b2038c05480a682630fac4c782450a92071423685cd00ea0884004834100b2029e0fc82bd0635014655d8222808b09ac30d4033814e04c4022803300a21ce4430825315be1aac0a5c44b0d8904c602280330a96149c1e380cb0a4a0144053873904a2077c22580f7939a24e42458702814f0114053803380a2011400386e700661b1c134870500a61efc076c1dd02e900ce02280510dce00cc22587be80b714a4234876480a3011402d8051049e029c39c40b385162472053c54b02410146022805b014e152c44b87e702621c6c38986af04d21bb456f80510e3d029e022805b0a96225c022805b0a96149c1e38525160a02cc0c489cd0892029a059c04500b602cc2a58527078e2d0c5e1871b03821c4c376871f01fa0ccc0ec880a81672a9458a82c70892184202dc045040e0994363824f0e72098c38288e902ae016c24b882d03d223d4174405b91d2219448582f480a71534414401b91d220b44828af1048e190c00d8932808b03b402989851086052c02d87c50d9202cc4a580f7041e0a2c326882d15e22414513804513a103de0c587c08167210c4c2814b0d92083c145882d15e2241451382470036274202dc053130a052c42180ed04ce1c8438f86af11d2083c145864d105a241457882471266190c00d894b08ae1c4c022c33f056a011402d405386b6014c3e28989129e28ec39c802b010202ca029c35b04da09ac12a873903a2020402986ac81db07b44c2884302960804364820f0516241451380ed01ed08060f689850296210c13386af11d204ae107828b0eca20b44828af10255010e021813b006107b60f687c50aa22624041873883db095439c81d10aa2020a0e8c25504061ce20e4c23715a505462938151091e0efc56c41af80ea215c546417f8bca200c2f187dd02fd06b61c685f282430a2c090408184120a2c122894f1476044404040838516020a0c7c09b0dd22b1410e41078dca08c40b78aa70611003e10482310f9d001e0038003001e1f2413d81070e4a0994131824f0d961c240fb873c831b111c3e14107800e000c13d818d041208cc4a78a3b020e08ba0c6c003000e033e10481f112761baa04ac25104a624d2003c007019e1424541827b012a033c2a58121841e06b2068c54d1285033e14a8095000e0294023826504c6093c43f827b0d8e1c1439c88e9058a20b40678653092e1efc22586e703d223d2067c54d0a8a250c25b8b1c812b001c04a820f10a10256007800704f6260c428897515e209141238a2702fa05dc02e89d100ea006c5ac8045067e0ad4068803101aa033c04a888280b70e4447f82cf07de0e0a00dc05b019e006a076c24502ee01d457881d103ca0d0c090406d868207a43b140338a9a149c29283c710e9001e003803300da2e6c0c6406d800e09ec03680ed0e42063c11d884b03da0a1a0c7c007031a00ca076c54b111203b2019c00704f601b442a871b052a06bc39081c917361abc3858269050e09142a6882f00661c744888873172a063a0f6c54d097a124c0f6854500de245a0e4c00704f601b40d7872103020a1a0d7c54b0359063e2a685470a8a0f8423683f912660eb40d540ed83822902003c209000d010622386c4800f09ec0368041000e111c016c1f1035a153459a400784f606b42a6854b10aa0a5400386c70f7e07c412982690dce1ce43828863124624143268781031e0ed440383fd07c20cac2a483ef058226b4076802d003e0b42020c06d0082111c13d820903e2060459a404184f608240d7854b03021efc225804080db01b40078723001e07220e7c4430f75072610481f1009501b600787c50e4609ec03681c90aa21f040e786c904a609a439d8707145a1ba4431892b0f05073e13d80cb0412253c51d8233138a01920e4c27b001e020c39141c789222b2a0e0c54b160a14942328932835b1514293891d160606b429241af8a8a149c5818525078e06b62328220832711b40e283ee831f0c7431541818a9a272c5be8545123a12dc110417f942e142a036c7b300da1f120abc3ed043103ee08280c8801f000c28f800f01f6235c39240fb84ce03ea02dc05b0c0e23d41868762825b0d0c0f6829e81f7095400780fb025a055c58685090e360ecc07e851f04f61ce4107826d10861d9412389050c9a248c35780c5126601d4321817f080e0ff445483e106561c4c2a482b5008a23fc1f7417f801e) (ReplayFast.packedGroup 6 0x14b45a4868b01d6082c01180f1117d0396011825301ca1a1a08ac1250041044e135825504da1a2c3478687021f06ec4a382d682131424011852d04ca1a1c131884517d21a2a083c3c316fd03ee16b868681eb121c20b40f1804208c40b6407d80fa1952077c8e90191037601087ab00061aa2060c0d90e1a030401580dd0da605040a280f101de02c2078c51f0162203c54c85a681df23a442840dd8056037406c870d018200ac37881470222044c058897507ae095c3938529049603144e740ed80561912060c0c101b21c3401580ed0de225d412b826f0e4e1acc1eb880f0c8a14a40878111022a044c0a782450ea20be421b874d167610ca076c02b01bb04cc32240bd87ae02f435940c181b21c340158141028a045408980b111d214043fc836b0182214206cc02b0c8a04dc08881150de202b4359807304ba1c9a069c38714c903260558644817b1a441d6862b0e9603cc4548743075a18ac3a583f907c21714517407b8dfa0f5c06580fd0a3e140c37c86f310e2191c327824f100a189c377852901ee0e641ab80c507560f841fc82ff077a18542b88519036214da016c0210de1002601680ad06aa0dcc1b78389036e01ec05e800905760bac44d40bd86aa00b40568373041202f40178222817b00b4056871080f700b4056837305ae2bac017807a8167048c3a986f104be1c9a04ac209135901161c48b08805b08241ea87ed06aa25141e283d704421404237802d0eca196c32282550e5100b61ea83c5001608243f68027015a0f2c1aa850108de1d9407d8355015a082445f87ed14760f541e283cb07ae002c013850108ce11ac23787650192023c048822909be0112003c119018e0932002c095000e001401680030dbe152c58285250a4e123c1e18990812b0014003802d0a960254053c235102102562a58003010a1afc12180030a9614945828527091e02cc3c4408585de1ff42924005800a1ba41af8005005a001c042894a8117083c474890504820f544b64085846605ca03fc13b00ba23d4544805f091a002a02fc3c5138500c602e8031093205f40cf4005805a223c0024035923a270a002c0030f521b7c01680070126000c38c823702720012016c0070dce00b402f872100061e9c5418355051619343b28aeb120a248c19d8529082a00d40cd819702a60bcc216807480bf1b9c0eb8006806b125c0de402d8f8a1b9c0dc82ae800f001c01686ab04d21b32016c007005a017c01a81bf046a29c4161838b06aa28bc2a085f71712082421888ca80bf00b401a8007102208cc5c44035800e000c35f82690df900b600382170d8d006e576883a800f000c00d802d0a960484003884a805b00b4001801b0dfa210c3668235041222fa016c4391086006c11a801d14e208240568abd0716232a00ec00304d61ea200dc6e70e0a06e417640078a4e0f5c16d86de8007000c00d80070e4a011c01687c70a1619442be889f0006006c003872511ae099436582630e1200b43e387b5003a0632016c0030036001c39282630e12235c56f87c30896006c00180070e4a235c1318709049e1cf413286cb0dd607dc416823511d208b40b1400f801e01fa003c0030036003c375844f0006006c003873d04aa1f2404a82530d961f1c0e48035153e017c37540078036001c001802d0d9603c405082690e1202143da808b0f8e05fc14b81d70dd6029c306857d02ba02f2053c95d09d208e2045c01b000600b436582690e1209b43e4800715be28b43e180ed0dd50216001801b005a1b2c13687c904d21c2443387c3010a15643e3845503ae1baa042c1510a4900b6001801b001e1bac227802c80f30d645d6402d8006006c3e3802d03921bac01a87c300bf115c4958784806b155c019c9cb0a4e27ac292402d8036000c10587c904d60364384401b805a00d400d81db03f9006e016803510c2006c019805310c2062402f82530d8a1154032405f90c2062439b8455009500d60198447003600b401a884b00be093c38f854d0926250c1ec83c7126612dc0f284dc80bf00b439540358066111c01a404b8dde075c3684035803600b40198035089e041a01ac54d16fa14941e3848b01ee0944542402d805a006c01980350096111c02f404b841e0a2c123854d021100d60198447041e0a2c578802d003600d407b820f05162bc40c0852900960f644828220806b062401a402d8066111c016406d841e07c2032c6ab03ae1ab2016c0330036083c145802c80bf0b7438f404d84d2098c3574035806a012e38f82630e0500d65be854d038e0f1c29280f70916098c499401b803600d401f873b04a61b2201fc26d04aa1ac201ac01b130600cc01a87230d9209a4383828b10f600fc37484550f82073c145820b0972022a01fc1d70e4500d6019800704da09ac2f886af0d5a194432785eb0c4e0a2c326892316aa1aac01a89610d820a5c22a8409039a1b141f085dd0a8e135402f4035806609b413586ad16aa1aac01a84550d8900d614588da8037006c01a89850246032c019804b041204e41188ab5044a01940a6816900e900d601a801b8066006c0238267009a006c10a8033007e252c1338975041e0a2c3268905105a2bc451387d100160f3c1f581ad16d500fe00d8267008e00cc01f804d8f662fb428540458ace151201fc01b04ce25d4107828b0c9a24144168af1144e)) (q (ReplayFast.packedGroup 6 0x1a545ae86910d66027c00f804500c2172c05e4061843607ec0e540458d2a047409486590da6021c36b806106e213fc0e54029800201fc02287530d221d5407788710ca215f401483d7112a1aca014c097008a142403f875301de2d2429485270de2159412b826f0996124439386b3139e0524031802900bd025e022850900fe1d4c0778b490a52149c378856504de10dc26a86b302ea032203dc8710ca215f444a4045808e0004072850b0ca215f4022807b0d96027c44e407b808a142410a81e713062e24131826504b22d241e18831041e072a022c26300fe01ec07280470a16093c39d870700061ea447480970156017402f812f00160d540d680450f0506b6127873b08a611043cf412f80061ea405583d50572236203dc0e50006142403d87ab07ae098c5a4870880f7098c0f383d70a122d2400080e503ce000c284807b0996159440740e58d5210dc072407f84ce042c28f844f01de1b4c1388851088e01fa085c51f13050006000874a802b02bc08540018002005400081af025e09b436081ad04ce1c6c09f82d680b3016441f41ad825e23a4331412f80021bfc135874a813b054c3fc819a800300043d8874b004222ac097871b102606ba01cc159000900063a580010e6606b401c812f0e3602b412986c0800306b4097871b0f66000437f8509041600e4156892303360a2c1e18b48807304bc38d809d0003000401c812f0e3600240d6400183121424097871b0f661ed428180010f420944399803905ae02b41eb880f0ffe04c458041bd828e150a05bc1d3016d04be097874a8373054c0a2412f835e1ecc13186ff04ca093c09786c10e66123c24b83d711d20a140708b72836319244518af2835b06b43d041af8f421d2c0d6c0030d3d022e18b808a833705e447481ca83270e241c240d38c8a02c632a809585d20bcc17a819b0cb602540698864812b000c3af819b0cb60a941508509004218cc04a819307ae02c451c419b84aa066a069c09501a5025e0d680d3035e000c3af86510afa025a0d7c0030ebe0a9415382e905e60bd43978253175a23aa04bc711012e13e41a3863c835b196c0d682670c8506b632d80030ebe0a94150826d0c7a02b41b883890c2209ac12a8a7f0fda1164009419b85ea0ba417988eb054a0a9c575419385d20bcc17a8193041208820c9c0d310ba194a069c6430c8a099428f864500061d7c15082f516f6064c06986628327011c32280030ebe142c328857d0a3e227417a8097013e2dec38840b5884a064a015c0b500550396072802a82c30584015419794be00aa0c7c84d00550636549802a83171284015418191ce00aa0bfc591005505ee436802a82eb27c40154173908200aa0b6c42511f505a646f802a82ab05540154163858200aa0aec4bb0055056e25f802a82af12d40154153882200aa0a8c15300550536217802a828f12e4015413d885200aa096c42508290436207802a818f109426440c38006008a029c5450a8e014c2e680c70491014e10980c7048d00ae09e87a300561c7406187bb0e9a099412786c30e6a051c02987ad079214a424b848f12be043407040538d42030c3dd805300561c743a6800304ca1e8c1eb86c280a7014c3dc86a1025a1d34001878e8187147c061405380a61f2a061c02b0185051e131870080c70314031412d825a05320a2c2110a0104b6096873500561c74127874c825b04b4380802b0e3a098c3a6412d821a1b0c3a6802b02590436055810c80a71d341f8802b0e3a011c37d826504c61b0c38084930ffe1e8c00080530f7904c6175805f018a009c03140bf815e0892015c74d0262082405f80af0c7e00ac118882a817f05143d680bf084e1eea05fc74d0412051c05f4145828a00ae371802b089e1ee20a2c74d028a08241f8802b0f72140c00087a3046222fc13c41458f7a1d3409e87a302a200243618269028a1c020a8c0090d860824134825304461c0439a843102f21d92015c02b029b04f43d1402b8466082410e821f005605ec31f4147828a088a098c1310f45051609f81370c7d050602e82aa827b1d34098c0030d4104b6132871c8257112c00f412586de0dcc16584e4824711342248117803e1d4207fc02906260afa070c0c501c203fc02e8770811b0adc0464113806a1bc2084c3f1164e26cc2ac854f16ed036629680d881eb15642a580ee81b30e2c1c780ee816b12e4563403d807a265a03fc07f0e9d00d6247833c803f036405a8113003e03643a7857310a2260c084838f071603bc0d7812d00ae0a2c01a80f4822b08d4369407f8de2208403f411381b2143a05ac7e90e19007e08980d90fd2007c05a411381b20e2c40e870d003e03642b9885113062f94084c0d90ae625d200fc02b129e007c3a9870d01b215ca00fc0d90fd2007c28f89750e1903be0f38754803f1d3c015801f01de1b4c06c850c81df08d4419407f91d203bc03f864481b3036454a874f152e2a642a885571466278438681e7130603bc474864500ba017c07a83d5118503d64988695091a056c0d240d9952e2a6428b8ae10de20424119894f01b204743a483b301ea2f7a084c70d0e9e155c4ba40d9929e036451d41078692138a078c8e90d1503ae1aa8501041a0902072c02101ca042434640e58046039408986a681cb045401180e50d1e03ac083840f06aa2eb2075c0210a12) (ReplayFast.packedGroup 6 0x14241328263049e1b1439b880f0ffe083c07b81cd05162bc2068c0030d45033e35180030f49032e347868701e203e2064c0fb0d3902fe261863d027e02fa049c7c90aae11243e140338066155c01480cf0e49020601481cc80e30534291405392de009e01386fd00a609ac3a440538e921ea402980270dfa09a406440538e9201c401386fd00a60944398405380421eac3d3802700a6020435f405381960a2c0294085827208c40a881eb02c901e60c381a4804f009c39880790f52021435f82530e9101fe12a873080f3009c4f4873080df058c1d040278e92009c3d5802100de1ea44148071888e1e92013c8ed00e21ea4013839f0a4d01c63a4806f84da016e05b86be804f1ea42928b03091e1e2200cc2630e31005e0628af1107e009c00c86fd04d6098c3d4871900b6036c03f801701bd016e3d486fd049601bc02d818500e2149c29482f9086e05d202dc0e70e32092c13d818309f228a402d87ab10e208c432886df0bd60fda02dc0cb00b5009e00c86fd04a21cc413187190416092c03c818309f2088c013816f0285016e21b805a80f3006437e82510e6209ac3d482630e32082c12581c3030a01c408c8529063201e43c4407f833a037c1ec878880330064107828b05122b7403a807f016e1c6203fc5090126015c04282ef0052019c0e68101033900663988b8104aa1c643d48019015213e4494813702e208c403f40198c6a1d7c1048018819b15340f0405b8f52016c3d486bf04160f1c1ec878902b6065c145837f0a9103260f086be817b14243a480210f56024c2a587490126098c05cc2650dfa021435f40b791d2082c00c875e8113022403a4059818a0162051c1c5031a019a04bc3a7039501161aa8044802f005c27c40918d66170429340878e1a08d40534001800229ca035c0210ea10036006800b0161019e006800b01a50186008806100ce01ac369407f8a3e2452035c0a90c8a04dc227894f0ea101a61d4850080cf075c0084061802202a41ad800300461954354813700c21a9c0b880d110ba02e43514061800602a432a88e90329004634580030de100260d78163037e0b32000c07f00221e5404b871500021e643a280cd0f3a09b400486ba802300043cc82e105be0b64035806900ce004402385030e2a1e7400489f304da1d12008c0a3002213f427d8389016e0dc40308715086210dc0a94061871213ec1b684fd010e018408681630122240c11040b78022111c3c88437071205840b1817b07420232008c011014711343ba4011888e1e4421b80110f3a051c0bf401180020042048c39f074a0db2008c011093e199a031c355142501861aa80a3010e1dd4022c1630325000602280870e2a018c03080010f2a051440e40018e8a018c05e8791133e00040a680c902261e740d689f68003018c3a28001035a1e7408980630002071c05e899f0f2201141aa809108821dd2048c0b70916148a000c063017a267c0308045010e1c5400081c9012201fc282810280c31d1403181c100c10326031818d03a102f621d804480c71d1405e806300421e7401c869880c7018c4398044817b1b6c0228443088a10fc3ca877501d21e42022c0c90eea028c38a80bd0f2a08243a280450f0e0d540b4843102de04a205ec0bd0f3a03243ba80a30e2a2c1442e854b0fce149436d807f0786042422b848b0f2102f60648775089a02f2064c0c901b21c52064c74502e603243c383890a5a058c1aa87f50d32074c057818f0129074e52e836f039605320b9c74500c205cc3ce40eb82c203aa0b9c38902c60d540c782090fea05cc1208431073e02341b841d1838a0422098c3c5026102de09780b6839f0fc42b0410587e204120e6c3f10ac9072e1f883268003101400041c9880200020e3c3e9000107161df800083830e1c00041bf871a00020d7c345000106b61f58000831b0f34000414f87960002080c101000105361e480008293156c00041458ab20002097c3930001036604b879501b204a622786da805315342ad80288227030c3c34109801a002c2fe40d981b2000404b8795008e1d1428580638c9e189c03140d9810e028c3ba80970f2a011c06c88710c8e20144ca851d02a21cb41078163071a03bc437818f021a17f40c6822081df058c0a640d9821201fa051c097089a1e52031c0630d31025e34c80970e8a000c4608786812f142406c80a3012d03961cb8000814f2a4428885590051021e04380a681b31e542a980bd0f39029e053807e819301143a240a7886e1e543cc80a7147e000205ec0210e89029e21b87950f320fc446080a38a9600a203fc07f0d31025e3cc808784ce1d1203fc78700061d12031c0fd134901863c3804580061a6201ac7ff05de2552014c029006a037401087c7008a099c131824f04ca235c54d87390d961ffc1eb82ef11d2123c56c863301560382022c029006a008406e82650d96203c46b403580521d4400f844b006a00a43a8801f0996158c07780a70da500d60148751003e03bc01a825704de1ce435983d702561b4c0a780c9118500d63aa80290ea2007c077803507ae01141ab80d90482051421a8152808b03bc08987fe806b1bc407780290ea21d5410a8259008a00d41e1835701b2028a022c0ef0a520f4c1e18b5d0d2a011415481a5004e072c1098644808b00a43a880ef0eaa036429483c307a6)))) (q (q (ReplayFast.packedGroup 6 0x116435c4073827e147c0c58b7b0a5100fe36480250d6600fc03e86bf002a18f2012c6b3017201cc012826b0d91009611886ab03aa00cc36385f10ca217ac012827b052e1a1c03e86bf011600cc363845901fa03bc35c402584621aac0be887b00661b1c012807d0d7e022c22c86b901de025c02240bf841a054c03e88010d7d02e6039814b04621aaa057c1b30302022a049c0330d8e140c29b83e100fa011435f407380fa1afc05f86b300e605f2045c0af012a2afa039c07d0d7e082c514821d0d0e02bc04a8109022201ca041c2f3033a066403a40258a9a06f45be852516060e7c0124033806601f435f40338106204404586c90a12152c019407d80fa1aca045c10b01f6009c13586b28107020c11980fb1306152c09081fc81071424019c6cb00421aca015c0ab015a1c941bb8632800f001c28484cb003e008401986cb0056099407d402b846600aa019c02b0466001c28484cb003e008401988d701f501c60ca80b08057132c00f802b000e142401080dd14e21e140498810807705ec0a2817302c9001e265801f0076001c069802b84ce09ac01380fa800f142400387390996007c01d8988800f00ec265801f0aa20a2c015820f11fa151c041818f00e2001c5b4407185160e2c045403b8076132c00f855100e2036c05c4071819a000c03840b98996007c2a88081017208cc02640b98996007c2a880b912c60204086804c8233000c087410d90f222cc51440b98996007c2a8810f021a000c08982570171043601d855101b720441aa838b01b608ac113822907a623f411040d38d4e000c3d44007800e04b204cc0390dc9018621b8447010a033a013ca3100c2034c04c80270006046203ec0030d0d018628f80d30132009c0018a3b00c201f204cc23301a6142404c80dd146102662a58a310132034c00182050f5101f603e86a681a708cc09480d3015e0434112417582ea088c08682a482070c4418a836c8023040c00840b7816e00420cfc9ef002102fe05f801080f301e40084085810a004200ac0150021027604e80108337066c0084035806a0042045c08b002106763038010833323c40084181830200420c5c18b0021065e540801082830504008418991720042070c0e1002102ce0c480b2806300c40084043808600420cac8f50021013e027801083270624425418f8312210a0c6c18912e9061e4748010830b1e5c0084183924600420bfcab3002105f60c4886081af035c008417b83ca00420bcc905002105de326801082eb18d4008405780ae004202ac055002105ce0be801082e3123c008405d80ba00420b4c1790021059e0d3801082cb068c0084161892e00420adc1a1002105560d48010828b12340084143892a004209fc493002104ee09d8010826704cc0084137826e0042086c13f002103460f5801080b30f1c02c40cf819e1d3a01cc74f00721efc068871f0d46000c3d28231154e07fc08641318e3e03443a7410d956e089201cc74f0a12043401c86a2824f05dc008411b833e004208cc10f0d4d016e02d80108227009c38c410f8d220324352810f0a96032c354410f91ee1fa434640cb80461a42064c0c90d2101de29680768193008c35480c90d1a043c347828b04c600440658126821f2704064c199019206d435140cb85de046a064c0230d521534038868704d20206414801080fb044c343407196fa1534576887c8047043c353807100460d6c01085090a5a01f40c4826304a209a4346868f0d0e032440780ad02621ffc0e6848b0922019a03ec10f0d4e01c40108509004614b400880810d1e093c129868d0d0e0f5c0dd807d039a149a03ec49300f90206008810f0d4e01c40108509004614b4040868d0416032c0cd83c30a4e14a424981cc8197008c008808101961a32040c10f0d4e01c40108509004614b404082650231043e011851f04d60954136884500221a3c343810f0d19032e00a865480e3050c00880710d4e008c12a826d108a1a3c06586870d1a23a40a780150e21050e0b380718046050c351814900e2122c2488067028a070406d4145804605340a186a3029201c4245849100ce0d5c09c812f037209020a1c447004104e621b80208253130c0084119901e1a1a089c26d0d21030610e80c1043d04363e18021003d04260a982a6800b00143444101889a1c4a07dc1010e1a0e2c07d87188207079435b41018a121c340108725108e1c8c34681010e46095439c80030e321c8c13686af0116210a080c70d0a120084392828b146503ee001868c81f3075c00840f787c6296a078c4cb10421372074c35503820dba04fc3730ed20ca41114077871203a2016c1c114c9004603b80f10e0e004437e86f10d1600b404f880f0052111c381409f805a011c28586510afa1ab404f834681e31bc41338076816b02d412240ef829a04bc1ba4077802201dc37640df82aa054c0774077805a1bf403b8231154e037c0b740e982c6072c3fa402d805a004437e402d805a1c1c38280e90466082445f86ad04da1bc2074c02d10861bc2016c0e90dda1bc428f802d00221bf4132880f0d5903a628f802d00221bf4409870481bf02bc30d40db87860d5c115402d8e0a00b454d40d98d4a1d4401080050f8d034613180d10f4a099c3e080d9029a1c0c132824f0d8a1cdc294882d01ee040402b8af881b3099c3e080d10f4a) (q (ReplayFast.packedGroup 6 0x113c225802e8183002c346405380a601d2058c20904620302057c51f10a102a604e84410109005600a82530e75005600c80150306025204fc0a90161009e352802701a9027600f8750811703143214053813a014a040c089010101de00580770ea6122c014852480ef096c138818b0e4d01be104800b009a01bc04f800b041e1c2c0458003006204fc1298076813f083c0c9408b841e2612029c127048900b6016805300161c8a029c02d00a6002c027407781c214a2031c1c100c50196070852680a700b4029802100ca01be223813080a7005c01180210a1201bc02983c3086e01da037c02110e219442be80fd00de09a4070406f94f21f5a029c52901ea022a016c0af00de00b404f404b8a5204fc0638526805b0084016844f04d2094c025402d80de02bc00b80210a1209a400a800d0576014c04580c7029a00b2045c00d0a4a295c0b8806680a702bc00b806f04d20034010813f0a520f0c02980670116062c0d9816c813f005c019820901c214a41aa809e820700cc0b740fb841a03ea080c0f9046208241348033043d03ee09a822280df02bc010806f00ca03ae2278447013101be00b8139071203ac037807681eb04fc06340e9806603a2066c0330056033204dc15901362b0c553808a81d300ac3eb40af8042005c21b844f0dd202bc05bc03301362b0a057c25304d202bc39d4093812602da06ac00b0099033e06580030c961d4a053c74f00ca1d4a02fc5a7003f03d4067801f0062168405380fb0e1a214450c80f501d2033c00f803100be02ac1b6864501ba025c06a87591261017e50c8851031a017c05582a481eb03a407d870d014e007c0188851031a017c32282b701cb048c3a140e381561912062c213018902d600c80b5001d03160b48053018a092a067c01f071600c2007c019001d029e07d870d014e04ac08a406386aa040c0314087819e038a00fc01f02561b4a00fc0870e86112400f408781f61c340728087046a21440c68019159a060c03a817f0c89021e07d808681cb03ec386835b01ca1d4c07a889681cb039400f80fb0e1a0ecc23f85170a42197c32e86910b96182405288c7083e27fa072c0e515c503ee00f82330c1503be054864481d310d400f40e3814624c202bc8e5163d009602b802480bb017401240d581aa0092055c0ab004902a6054802481c30f5c01240dd87aa0092067c3d9004903160628024818f14b40e640c38a5a073a05ec52d018d003e2a4800e816f1514007409d851a003a049c28f001d023e0a3800e81131534007407f8a96003a02fc2130139016e28b853480ab07bc08340538426066a00dc0070035010e02a8042809f0404026403b804e013a00bc0c3002d00c600b8748805f1a9400386a28023014c007400d87a6067a005c00b04c608541328025049e00440b88161001a0f1c036872b030e2d3c07040118ffe01b2005c265004a21441338263030e034c02d865b00ba017c10a8355002205041b980e9005e0ae4082800b011e00ec0c3805b0cb601740a087c100fe046c0188127011101fe46187c50cb604ec22a894a8023098c428826701a60d6c132877702e600940c3805b0cb60d5402e805f042a024c583813b06e201fc00887c081270d5402e8167028a1f0403f8b0908921e0a03fc38b071206443e2405b8156196a00ec017003a016a036c017003a01b2038c119002d01b608c80d280b7000c3534047833a015409d8154803b005c0018b0e802f00743d38017001e011c2a580bd0225011e3d4826b008d007622380cf008e005c007869d003a15341318112808f011c34e4053851605e2023c0470f4e009c05e80fa808f005c007805b0f5201b4032854d027e03f40898053008e142c295864f075a189c1fc83e111d901b622380ce80b701fc133805b0e310066145800e802f005c1338019002e147c01085090a5a044c2af84cb039e037403f4017802e00660368018802f024c36f80e3002e099401240178f52024c36f8109002e06740c4401781de1cc43d480b70e32042c00b818701261b7c033817100e1005e0778731002e0082085c0ef041e1cc2036c0ef0e62024c03686de821304cc09d80b080e309940ce8071004903be128823b17021c6404980f90dbd038e07c8718812714b4049405b84da016a06ec0cf0e3202dc012806504da1ea205dc389008a058c1f083fb01760cac48740db89fe05d2066c36f146e05d205fcaf1004902e60718024812702e40038093162102e622780930ea102b628181e281470f1c0124097878a0092049c16b001d01f60a7826d004901ce069875280cb052403281c50a4d01960a4806500ce028c0d5406582922bb202cc6d300061b7a026c0fb0e4101064ef8750806b001c04c4033815a0092009c6e90d12004c10486d3000609b436f87ed0049004e009826b0da500162848033000a1b4a019c509001e00843694031815600c2015c14f0049003e007872500661d54354826300061eac0078725004a235c0078725049e00ac39e820f00b200d2019c00f0e4a09943aa400f801e1f1c3aa80dd006600fe01280ad147500ce3aa87c704d2009a012c0330d8e10dc3598025009a00cc36386b3004a1abc03e86bf049e1ac413386c900e60102012c0bf004a019405c803f004a01f435f8073010200cc36385f10c8e201435986b10a9a1b2c13e851d0126) (ReplayFast.packedGroup 5 0xc017800c800700340018275001d000e003800500d60044012800315f5004600682750022012401880e90039012600e800d0a3e00941ad800300be0164024823102a2015c0594049800a001c21b806a8087001401680a6805f09ac3a74011805e09d4006c011001a001401689de802300740088005005a02c40184011800a0d6c00b800d0022277a01cc0a101e60ed443886510c92193c2be87dd0c4e08f2008c00506b6005c008801c805f00bc007c00f001a1424018803904d6010201cc103003900be002800f0a2e121c056800c801f0074002802d001a003c017816f13bd00be077815f0da6116406f8742804b032c002401d803a09d4012826f0039009e03d86a6803b0074013826b0e19009e00e8025800a00b4386401d84e20034227800f01320014016875300ee00a4048400f886e00360028021022d001600e80e5003a07d40028039003a0034007826f0e1a0094002801d172e0122012c26f04621c3200ec00f04d2003200cc75700a20dca008c23102de2d4c55380ec801f004400c800f000a03ac044844d0e8610dc0478055012601d200cc00f000a006408080708033004400780eb00da02240324011800a027400880190006040401840198d4a2aac58a809e8023035404e400f801a00140ac800f04d6034c00580b70e45003e002800d031a1c340598231003217dc5cb80ef04490036002801d004a009c00e8005005e03e403680c100de132c00681db003200440c18177048e019c1d38069001e02d409e8082805f00740028159005e111c06c402f80fe2c0c292852702e2028c0334027803a00140fa8025810200e200ec01d004e00940058723000a000c04d8030804f009400e80030062001413680f9130a01bc00580c500a601cc04a80111266022c15c8042803b1a9c0128005004e013401780610039009e2238026809b002c346803704da00cc1784027804e00960028753009a07d407c8039013a1d4c386827310a210dc091818b0e860094046c0dd012e019a012c011041e01cc0298931011a00940a18a2a809b0274002803101ae0184386403f823e1d0a00dc0fb0c89005607c870c800b005400d80ab00b2001404c8089007d001600284470dcd00fe52b85251606165a00dc44f0156005404e80030062112c01f804d00361efa026c00b009a00fc40940ab821e0052039c019017d00fe03f80890f7d005600a86d3001600ee00986ce802b00ec3a9803f04d200fc01d80c70ea601cc00580150e4500fe01d875300e60f74005803f0e4500ee07a826d018e03d4227803a812b02ac04a403b84d6000c018800b009a00cc01d881681eb007c02040c78d12))) (q (q (ReplayFast.packedGroup 4 0x140c006803100060044068819709462b241f0800f0066036c00c8125036606dc03c400f808a1c4a006c00506b6005c00f800d02b200141ad8017008100361ad8009001a111c0074009800a007400b809d003a00c42278005004a002400e80170e1a000c06b4025800a007400b80248013001400e80170012000c3698231006e089455380ee8013001400e801700121c3413980248013001400e80170012009622380a68013000c002801d002e113c369803700620ee428f80cf04c211cc23f872701322084054815502b61d0c07f812702e606bc00480bd09bd00760028007089e001400384470039008605c805d0c890076010812f0086007400186d300161b3c13680cc8043007402180990da6002c03e86cf000607041aa8a6500c609040db813702f6055200ec005006a01ac0218099086e0544001808501a2070400e800b015e09cc0c0802b030a191200ec1c102a2000c38682550e16060403e81850c8500460a28157032d003e007800d000a026400b80030da6035c386844d000600dc0028017007d003e0188005002e003c36980030029003e00280170da6001400b800d0006208404c80050ea6032c09f8029014a21c401c80f1036214ac043811d08da056a006c005002e0272001c003001a132c075400d800a001e010809c8007) (ReplayFast.packedGroup 3 0x39c0048005019621c432786270ca215f40068031089a02ec3a14013886e113c01d8005001e008c00488710c9e189c328857d01fa003401881010176013a007c003002a277a000c001001611cc000801108fe08540988437000600244ef8509000a030c0cb815d13be000c428818100ea011c3224001886e113c008847f0132000c0008085002500060048017000a008c07e85030a1619442be89b50c8e2014008847f0132121423d84730a12030c00186cf032e003c251805b01ee00f40004017802211fc239800d0062000c4ef870d104200cc01b801b00ba0552008c005005a1d4a007c00d0062000c008808d000a)) (q (ReplayFast.packedGroup 2 0x1c0018005000209b40164003801e000c0648009000a140c28586510afa22540004003800200140048273004d0006002800700021cfc006803100161c3c080844f0da9000600680310012000c00285090002038402540018026002c21b89df002600040028011001a00c4001864b10a20eb40c080e30042) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h52 h58 h64 h75 h91 h96 h107 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),Z2482,Z3690⟩,⟨(R u7 Z341 7),Z1563,(R u50 Z2765 50),Z3931⟩,⟨Z799,(R u37 Z1908 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4012⟩,⟨Z1064,(R u107 (R u75 Z2211 75) 107),Z3352,Z4111⟩⟩,⟨⟨(R u65 Z64 65),(R Z1338 u122 122),(R u50 Z2560 50),Z3759⟩,⟨Z453,(R u101 (R u65 Z1692 65) 101),(R Z2805 u114 114),(R Z3955 u76 76)⟩,⟨(R u50 Z868 50),(R u37 (R u7 Z1974 7) 37),(R (R Z3179 u58 58) u64 64),Z4031⟩,⟨(R Z1124 u94 94),(R u101 Z2307 101),Z3437,Z4133⟩⟩,⟨⟨Z164,Z1487,(R u52 Z2655 52),Z3833⟩,⟨(R Z620 u5 5),(R u107 Z1799 107),Z2850,Z3973⟩,⟨(R Z912 u114 114),Z2052,Z3247,(R Z4066 u96 96)⟩,⟨(R u71 Z1167 71),Z2359,Z3550,Z4163⟩⟩,⟨⟨(R Z295 u69 69),(R u30 Z1510 30),(R u37 Z2716 37),Z3880⟩,⟨(R Z703 u94 94),(R u37 Z1880 37),Z2909,Z3992⟩,⟨Z1001,(R (R Z2138 u44 44) u58 58),(R Z3313 u96 96),Z4089⟩,⟨Z1205,Z2382,Z3614,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 (R u91 Z1265 91) 121),Z2487,Z3710⟩,⟨(R u71 Z365 71),(R u91 Z1590 91),(R u50 Z2772 50),(R Z3940 u76 76)⟩,⟨(R u1 Z817 1),Z1931,Z3052,Z4016⟩,⟨Z1076,(R u107 Z2251 107),Z3380,Z4115⟩⟩,⟨⟨(R u65 Z68 65),(R u91 (R u75 Z1373 75) 91),Z2633,Z3763⟩,⟨Z483,Z1712,Z2815,(R Z3959 u76 76)⟩,⟨(R u50 Z879 50),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4052⟩,⟨(R Z1128 u94 94),(R u101 Z2320 101),Z3446,Z4138⟩⟩,⟨⟨Z186,(R (R Z1497 u94 94) u125 125),(R u52 (R u50 Z2659 50) 52),Z3859⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z1840 u44 44),Z2858,Z3978⟩,⟨(R Z916 u114 114),Z2056,(R (R Z3263 u123 123) u125 125),(R Z4070 u96 96)⟩,⟨(R u71 Z1174 71),Z2367,Z3569,Z4167⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1514 30),(R u101 Z2736 101),Z3885⟩,⟨Z764,(R u101 Z1890 101),(R u57 Z2921 57),Z3997⟩,⟨(R Z1020 u116 116),(R (R Z2143 u44 44) u58 58),Z3318,Z4096⟩,⟨Z1220,(R u107 Z2409 107),Z3618,Z1220⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1276 91) 121),(R u121 Z2529 121),Z3735⟩,⟨(R u71 Z369 71),(R (R Z1603 u79 79) u96 96),Z2793,(R (R Z3945 u76 76) u96 96)⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4021⟩,⟨Z1099,(R u107 Z2257 107),Z3386,Z4124⟩⟩,⟨⟨Z87,(R u91 Z1422 91),(R (R Z2645 u116 116) u123 123),Z3801⟩,⟨(R (R Z487 u73 73) u76 76),(R u50 Z1732 50),Z2824,Z3964⟩,⟨Z885,Z2026,Z3231,Z4056⟩,⟨(R u7 Z1143 7),Z2340,Z3509,Z4150⟩⟩,⟨⟨(R Z270 u5 5),(R u30 Z1502 30),(R u52 (R u50 Z2663 50) 52),Z3864⟩,⟨Z682,(R Z1867 u116 116),(R u52 Z2878 52),Z3983⟩,⟨(R u91 Z948 91),(R u57 Z2070 57),Z3295,(R Z4076 u96 96)⟩,⟨Z1187,Z2371,Z3595,Z1187⟩⟩,⟨⟨(R u71 Z322 71),(R u30 Z1518 30),(R Z2748 u125 125),Z3899⟩,⟨Z770,(R u101 Z1896 101),(R u57 Z2925 57),(R Z4002 u96 96)⟩,⟨Z1024,(R Z2167 u122 122),Z3324,Z4100⟩,⟨(R Z1229 u96 96),Z2435,Z3661,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u30 Z1305 30),(R u50 Z2551 50),Z3754⟩,⟨Z444,Z1659,(R Z2800 u114 114),(R Z3949 u76 76)⟩,⟨(R u65 Z856 65),(R u101 Z1941 101),(R u57 Z3116 57),Z4025⟩,⟨Z1108,Z2276,Z3432,Z4128⟩⟩,⟨⟨Z155,(R (R Z1446 u76 76) u96 96),(R u52 (R u50 Z2651 50) 52),Z3824⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1756,Z2837,Z3968⟩,⟨Z901,Z2034,(R Z3235 u64 64),Z4062⟩,⟨(R u71 Z1158 71),Z2348,Z3528,Z4159⟩⟩,⟨⟨Z288,(R u30 Z1506 30),(R u52 Z2667 52),Z3874⟩,⟨Z696,(R u37 Z1873 37),Z2899,Z3987⟩,⟨Z970,(R u121 (R u107 Z2102 107) 121),Z3302,Z4083⟩,⟨Z1197,Z2375,Z3603,Z1197⟩⟩,⟨⟨(R u7 Z335 7),(R u30 Z1525 30),Z2757,Z3912⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),(R (R u57 Z2929 57) u58 58),Z4006⟩,⟨Z1054,(R u107 (R u75 Z2200 75) 107),Z3333,Z4105⟩,⟨(R Z1234 u96 96),(R (R Z2458 u44 44) u64 64),Z3670,(R Z1234 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1253 57),Z2483,Z3696⟩,⟨(R u7 Z344 7),Z1568,Z2767,Z3933⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R u37 Z1909 37),(R u57 Z3000 57),Z4013⟩,⟨Z1067,(R u107 (R u75 Z2214 75) 107),Z3359,Z4112⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1339 u94 94) u122 122),(R (R u50 Z2566 50) u58 58),Z3760⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),Z2806,(R Z3956 u76 76)⟩,⟨(R u50 Z871 50),(R u101 (R u71 Z1988 71) 101),(R (R Z3205 u122 122) u125 125),Z4032⟩,⟨Z1125,(R u101 Z2311 101),Z3439,Z4135⟩⟩,⟨⟨Z179,(R Z1494 u94 94),(R u52 Z2656 52),Z3835⟩,⟨(R Z621 u5 5),(R Z1814 u67 67),Z2855,Z3975⟩,⟨(R Z913 u114 114),Z2053,(R (R Z3258 u123 123) u125 125),(R Z4067 u96 96)⟩,⟨(R u71 Z1169 71),Z2361,Z3560,Z4164⟩⟩,⟨⟨(R Z296 u69 69),(R u30 Z1511 30),Z2722,Z3881⟩,⟨(R Z704 u94 94),(R u37 Z1883 37),(R Z2910 u116 116),Z3994⟩,⟨Z1017,(R (R Z2140 u44 44) u58 58),(R Z3314 u96 96),Z4090⟩,⟨Z1209,Z2385,Z3615,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),(R u57 (R u50 Z2493 50) 57),Z3713⟩,⟨(R u71 Z366 71),(R u91 Z1592 91),Z2781,(R Z3941 u76 76)⟩,⟨(R u1 Z819 1),(R u101 Z1933 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4018⟩,⟨(R u30 Z1087 30),(R u107 Z2252 107),Z3382,Z4118⟩⟩,⟨⟨(R u65 Z69 65),(R u91 (R u75 Z1375 75) 91),(R (R Z2641 u116 116) u123 123),Z3764⟩,⟨Z484,Z1723,Z2817,Z3960⟩,⟨(R u50 Z880 50),Z2011,(R (R Z3210 u94 94) u122 122),Z4053⟩,⟨Z1129,(R Z2325 u125 125),Z3452,Z4139⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z1498 u94 94) u125 125),(R u52 (R u50 Z2660 50) 52),Z3860⟩,⟨Z652,Z1855,Z2859,Z3979⟩,⟨Z917,Z2057,Z3291,(R Z4072 u96 96)⟩,⟨(R u71 Z1175 71),Z2368,Z3570,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z316 7),(R u30 Z1515 30),(R u101 Z2738 101),Z3886⟩,⟨Z765,(R u101 Z1891 101),(R u57 Z2922 57),Z3998⟩,⟨(R Z1021 u116 116),Z2150,Z3319,Z4097⟩,⟨Z1221,(R u107 Z2414 107),Z3619,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1279 121),(R u121 Z2532 121),Z3745⟩,⟨(R u71 Z370 71),(R u30 Z1608 30),Z2794,(R Z3946 u76 76)⟩,⟨(R u65 Z845 65),(R u101 Z1938 101),(R (R Z3101 u122 122) u123 123),Z4022⟩,⟨Z1103,Z2260,Z3388,Z4125⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1424 91),(R Z2646 u123 123),Z3803⟩,⟨(R (R Z488 u73 73) u76 76),Z1749,Z2829,(R Z3965 u96 96)⟩,⟨Z891,Z2028,(R Z3232 u64 64),Z4058⟩,⟨(R u7 Z1145 7),Z2341,Z3512,Z4151⟩⟩,⟨⟨Z284,(R u30 Z1503 30),(R u52 Z2664 52),Z3866⟩,⟨Z683,(R Z1868 u116 116),(R Z2883 u64 64),(R Z3984 u96 96)⟩,⟨(R u91 Z952 91),(R u57 Z2074 57),Z3296,(R Z4077 u96 96)⟩,⟨Z1191,Z2372,Z3599,Z1191⟩⟩,⟨⟨(R u71 Z332 71),(R u30 Z1519 30),Z2753,Z3901⟩,⟨Z771,(R u101 Z1898 101),(R u57 Z2926 57),Z4003⟩,⟨Z1030,(R Z2168 u122 122),Z3325,Z4102⟩,⟨(R Z1230 u96 96),Z2437,Z3663,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),(R u52 (R u50 Z2553 50) 52),Z3756⟩,⟨Z450,(R u37 (R u1 Z1666 1) 37),(R Z2801 u114 114),(R Z3950 u76 76)⟩,⟨Z859,Z1957,(R u57 Z3117 57),Z4027⟩,⟨Z1109,(R u37 Z2278 37),Z3433,Z4129⟩⟩,⟨⟨Z158,Z1447,(R u52 Z2652 52),Z3825⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z1761 u114 114),Z2839,Z3969⟩,⟨Z902,Z2048,(R Z3236 u64 64),Z4063⟩,⟨(R u71 Z1161 71),Z2353,Z3530,Z4160⟩⟩,⟨⟨Z289,(R u30 Z1507 30),Z2700,Z3875⟩,⟨(R Z699 u94 94),(R u37 Z1874 37),(R Z2906 u116 116),Z3988⟩,⟨Z982,Z2117,Z3304,Z4084⟩,⟨Z1199,Z2376,Z3604,Z1199⟩⟩,⟨⟨(R u7 Z338 7),Z1553,(R u50 Z2758 50),Z3915⟩,⟨Z776,Z1905,(R u121 Z2942 121),Z4007⟩,⟨Z1056,(R u107 (R u75 Z2203 75) 107),Z3337,Z4107⟩,⟨Z1235,(R (R Z2460 u44 44) u64 64),Z3672,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z1254 57),Z2484,Z3707⟩,⟨(R u71 Z362 71),Z1569,(R u50 Z2770 50),Z3935⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u37 Z1910 37),(R u57 Z3001 57),Z4014⟩,⟨(R Z1072 u69 69),(R (R u107 Z2217 107) u123 123),Z3372,Z4113⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1340 u94 94) u122 122),Z2594,Z3761⟩,⟨Z456,(R u101 (R u65 Z1703 65) 101),Z2808,(R Z3957 u76 76)⟩,⟨(R u50 Z873 50),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4033⟩,⟨(R Z1126 u94 94),(R u101 Z2313 101),Z3443,Z4136⟩⟩,⟨⟨Z180,(R (R Z1495 u94 94) u125 125),(R u52 Z2657 52),Z3854⟩,⟨Z635,Z1831,Z2856,Z3976⟩,⟨(R Z914 u114 114),Z2054,(R (R Z3259 u123 123) u125 125),(R Z4068 u96 96)⟩,⟨(R u71 Z1171 71),Z2362,Z3563,Z4165⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1512 30),(R u101 Z2729 101),Z3882⟩,⟨(R u7 Z713 7),(R u37 (R Z1888 u5 5) 37),(R Z2911 u116 116),Z3995⟩,⟨(R Z1018 u116 116),(R (R Z2141 u44 44) u58 58),(R Z3315 u96 96),Z4094⟩,⟨Z1212,Z2392,Z3616,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1270 121),(R u57 (R u50 Z2497 50) 57),Z3715⟩,⟨(R u71 Z367 71),Z1594,Z2783,(R Z3942 u76 76)⟩,⟨(R u1 Z821 1),(R u101 Z1934 101),Z3097,(R Z4019 u96 96)⟩,⟨(R u30 Z1090 30),(R u107 Z2254 107),Z3384,Z4119⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u75 Z1384 75) 91),(R (R Z2642 u116 116) u123 123),Z3776⟩,⟨Z485,(R u50 Z1726 50),Z2819,Z3961⟩,⟨(R u50 Z882 50),Z2022,Z3211,Z4054⟩,⟨(R u7 Z1137 7),Z2329,Z3458,Z4148⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R Z1499 u125 125),(R u52 (R u50 Z2661 50) 52),Z3861⟩,⟨Z674,(R Z1865 u116 116),(R u52 Z2866 52),Z3980⟩,⟨(R u91 Z945 91),Z2061,Z3292,(R Z4074 u96 96)⟩,⟨Z1182,Z2369,Z3589,Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1516 30),(R u101 Z2742 101),(R Z3895 u76 76)⟩,⟨Z768,(R u101 Z1892 101),(R u57 Z2923 57),Z3999⟩,⟨(R Z1022 u116 116),(R Z2164 u122 122),Z3321,Z4098⟩,⟨Z1224,(R u107 Z2420 107),Z3620,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1288,(R Z2537 u114 114),Z3746⟩,⟨Z386,(R u30 Z1609 30),Z2795,(R Z3947 u76 76)⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4023⟩,⟨Z1105,Z2263,Z3390,Z4126⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1429 91),(R u52 (R u50 Z2648 50) 52),Z3820⟩,⟨(R (R Z490 u73 73) u76 76),Z1751,Z2833,Z3966⟩,⟨Z892,Z2029,(R Z3233 u64 64),Z4060⟩,⟨(R u7 Z1146 7),Z2342,Z3521,Z4152⟩⟩,⟨⟨Z285,(R u30 Z1504 30),(R u52 Z2665 52),Z3868⟩,⟨Z685,(R Z1869 u116 116),Z2887,Z3985⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2093 107) 121),Z3298,(R Z4078 u96 96)⟩,⟨Z1193,Z2373,Z3601,Z1193⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u30 Z1520 30),(R u50 Z2754 50),Z3903⟩,⟨Z772,(R u101 Z1899 101),(R u57 Z2927 57),Z4004⟩,⟨(R Z1044 u5 5),(R Z2169 u122 122),Z3327,Z4103⟩,⟨(R Z1232 u96 96),Z2439,Z3665,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1336 u94 94) u122 122),(R u52 (R u50 Z2554 50) 52),Z3757⟩,⟨Z451,(R u37 (R u1 Z1677 1) 37),(R Z2802 u114 114),(R Z3951 u76 76)⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57),Z4029⟩,⟨Z1112,Z2299,Z3434,Z4130⟩⟩,⟨⟨Z159,(R u30 Z1449 30),(R u52 Z2653 52),Z3829⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1762 u114 114),Z2841,Z3970⟩,⟨Z904,Z2049,Z3245,Z4064⟩,⟨(R u71 Z1163 71),Z2354,Z3534,Z4161⟩⟩,⟨⟨Z290,(R u30 Z1508 30),(R u37 Z2703 37),Z3876⟩,⟨(R Z701 u94 94),(R u37 Z1876 37),(R Z2907 u116 116),Z3989⟩,⟨(R u52 Z989 52),Z2124,Z3307,Z4085⟩,⟨Z1200,Z2377,Z3610,Z1200⟩⟩,⟨⟨(R u7 Z339 7),Z1557,(R u50 Z2760 50),Z3921⟩,⟨Z777,(R u37 Z1906 37),(R u121 Z2943 121),Z4008⟩,⟨Z1058,(R u107 (R u75 Z2205 75) 107),Z3339,Z4109⟩,⟨(R u57 Z1242 57),(R (R Z2461 u44 44) u64 64),Z3675,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1256 u27 27),Z2486,Z3708⟩,⟨(R u71 Z363 71),(R Z1574 u27 27),(R u50 Z2771 50),(R Z3939 u76 76)⟩,⟨Z811,(R u37 Z1912 37),(R u57 Z3010 57),Z4015⟩,⟨(R Z1075 u69 69),(R u107 Z2250 107),Z3373,Z4114⟩⟩,⟨⟨(R u65 Z67 65),(R u91 (R u75 Z1370 75) 91),Z2632,Z3762⟩,⟨Z461,(R u101 (R u65 Z1704 65) 101),Z2811,(R Z3958 u76 76)⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4050 u96 96)⟩,⟨(R Z1127 u94 94),(R u101 Z2317 101),Z3445,Z4137⟩⟩,⟨⟨Z183,(R (R Z1496 u94 94) u125 125),(R u52 (R u50 Z2658 50) 52),Z3858⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u52 Z1837 52),Z2857,Z3977⟩,⟨(R Z915 u114 114),Z2055,(R (R Z3260 u123 123) u125 125),(R Z4069 u96 96)⟩,⟨(R u71 Z1172 71),Z2365,Z3564,Z4166⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1513 30),(R u101 Z2732 101),Z3883⟩,⟨Z758,(R u101 Z1889 101),(R u57 Z2919 57),Z3996⟩,⟨(R Z1019 u116 116),(R Z2142 u58 58),(R Z3316 u96 96),Z4095⟩,⟨Z1215,(R Z2404 u43 43),Z3617,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u121 (R u91 Z1274 91) 121),(R u121 Z2525 121),Z3733⟩,⟨(R u71 Z368 71),(R u91 Z1597 91),Z2788,(R Z3944 u76 76)⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4020⟩,⟨(R u30 Z1091 30),(R u107 Z2255 107),Z3385,Z4123⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 Z1389 91) u123 123),(R (R Z2644 u116 116) u123 123),Z3778⟩,⟨Z486,(R u50 Z1729 50),Z2821,Z3962⟩,⟨(R u50 Z884 50),Z2025,Z3230,Z4055⟩,⟨(R u7 Z1139 7),Z2330,Z3495,Z4149⟩⟩,⟨⟨(R Z269 u5 5),(R u30 Z1501 30),(R u52 (R u50 Z2662 50) 52),Z3863⟩,⟨Z679,Z1866,Z2869,Z3981⟩,⟨Z947,Z2064,Z3293,(R Z4075 u96 96)⟩,⟨Z1184,Z2370,Z3591,Z1184⟩⟩,⟨⟨(R u71 Z321 71),(R u30 Z1517 30),(R u101 Z2745 101),Z3897⟩,⟨Z769,(R u101 Z1895 101),(R u57 Z2924 57),Z4001⟩,⟨Z1023,(R Z2166 u122 122),Z3322,Z4099⟩,⟨Z1227,(R Z2432 u79 79),Z3656,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u30 Z1293 30),(R u52 (R u50 Z2545 50) 52),Z3753⟩,⟨Z440,(R (R Z1631 u28 28) u64 64),Z2799,(R Z3948 u76 76)⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),(R u57 Z3106 57),Z4024⟩,⟨Z1106,Z2266,Z3415,Z4127⟩⟩,⟨⟨Z141,Z1435,(R u52 (R u50 Z2649 50) 52),Z3823⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1753,Z2834,Z3967⟩,⟨Z895,Z2031,(R Z3234 u64 64),Z4061⟩,⟨(R u7 Z1149 7),Z2346,Z3522,Z4158⟩⟩,⟨⟨Z287,(R u30 Z1505 30),(R u52 Z2666 52),Z3873⟩,⟨Z687,(R Z1870 u116 116),Z2894,Z3986⟩,⟨(R Z966 u67 67),(R u121 Z2096 121),Z3301,Z4080⟩,⟨Z1196,Z2374,Z3602,Z1196⟩⟩,⟨⟨Z334,(R u30 Z1524 30),Z2755,(R Z3909 u96 96)⟩,⟨Z774,(R u101 Z1901 101),(R u57 Z2928 57),Z4005⟩,⟨Z1051,(R u107 Z2198 107),Z3328,Z4104⟩,⟨(R Z1233 u96 96),(R (R Z2456 u44 44) u64 64),Z3666,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1337 u94 94) u122 122),(R u52 (R u50 Z2557 50) 52),Z3758⟩,⟨Z452,(R u37 (R u1 Z1678 1) 37),(R Z2804 u114 114),(R Z3953 u76 76)⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z3158,Z4030⟩,⟨(R Z1123 u94 94),(R u101 Z2304 101),Z3436,Z4131⟩⟩,⟨⟨Z161,Z1473,(R u52 Z2654 52),Z3830⟩,⟨Z599,(R Z1763 u114 114),Z2843,Z3971⟩,⟨Z907,Z2050,Z3246,(R Z4065 u96 96)⟩,⟨(R u71 Z1165 71),Z2358,Z3545,Z4162⟩⟩,⟨⟨Z293,(R u30 Z1509 30),(R u37 Z2712 37),Z3879⟩,⟨(R Z702 u94 94),(R u37 Z1879 37),(R Z2908 u116 116),Z3990⟩,⟨(R Z991 u28 28),Z2135,(R Z3312 u96 96),Z4086⟩,⟨Z1202,Z2380,Z3613,Z1202⟩⟩,⟨⟨(R u7 Z340 7),Z1562,(R u50 Z2764 50),Z3925⟩,⟨Z778,(R u37 Z1907 37),(R u121 Z2944 121),Z4010⟩,⟨Z1060,(R u107 (R u75 Z2209 75) 107),Z3351,Z4110⟩,⟨(R u57 Z1244 57),Z2475,Z3689,(R u57 Z1244 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
