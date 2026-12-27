import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 26941055131685) (lf 9298167940976811278492) (lf 3522861)) (node (lf 1812111379) (lf 34638441930791) (lf 1612349146315407398) (lf 3441009)) (node (lf 32437673631771) (lf 6778560517) (lf 132507192090799) (lf 14362673192)) (node (lf 11476983971) (lf 121510599237829) (lf 14020102025498824900700) (lf 139653278580836))) (node (node (lf 11074183301) (lf 11745452199) (lf 1843297) (lf 3391803)) (node (lf 29139004497941) (lf 12819325083) (lf 131957033566376) (lf 3473789)) (node (lf 121506572181645) (lf 1794253) (lf 132506789224625) (lf 13087719478)) (node (lf 55528894275589) (lf 123709622509721) (lf 3227907) (lf 55528894275589))) (node (node (lf 1677860873) (lf 132503030849709) (lf 1013431976714764496) (lf 3539277)) (node (lf 117108257235077) (lf 34638576148511) (lf 68726792478765) (lf 1695879)) (node (lf 12819095707) (lf 13758931085) (lf 679987) (lf 2031808)) (node (lf 1368103) (lf 104576584825608357357961242) (lf 3244303) (lf 1368103))) (node (node (lf 1302673) (lf 3557187603) (lf 107598382910851810972958756) (lf 3490145)) (node (lf 7896026205551422750854) (lf 9371806279240076607646) (lf 132507057823949) (lf 92369446043676)) (node (lf 106113677910169) (lf 132506252353741) (lf 16712007896) (lf 2031823)) (node (lf 128104447385737) (lf 51132995575837) (lf 3391773) (lf 128104447385737)))) (node (node (node (lf 1204359) (lf 11068532859376786292772) (lf 69825498701915) (lf 3391797)) (node (lf 10134659219) (lf 11437233557518980268054) (lf 7047258153) (lf 3359091)) (node (lf 10404369013426501148690) (lf 954875284410613892) (lf 62129856946225) (lf 139649252048936)) (node (lf 29139809902627) (lf 120960776315028) (lf 14093889002893577404478) (lf 17047683198))) (node (node (lf 188423) (lf 16040452263) (lf 106390194929471084095537184) (lf 3350935)) (node (lf 46732801155093) (lf 12953542813) (lf 7449960491) (lf 3383707)) (node (lf 4228128799) (lf 1053962173398220994) (lf 1085498367919390896) (lf 125356540198966)) (node (lf 125905692565667) (lf 136903762026649) (lf 3293443) (lf 125905692565667))) (node (node (lf 92919001391241) (lf 132503030833321) (lf 1013431976446263456) (lf 3375445)) (node (lf 7822230220957683957892) (lf 69823216672815) (lf 68727060930637) (lf 16107044871)) (node (lf 8191210140627843104918) (lf 909391) (lf 8389566517) (lf 1753283)) (node (lf 3691323431) (lf 1810525) (lf 3490065) (lf 3691323431))) (node (node (lf 1187857) (lf 3959840803) (lf 130307766132901) (lf 3424613)) (node (lf 84628054252200188107210760) (lf 565315) (lf 139104127590605) (lf 14362574876)) (node (lf 106113677893777) (lf 6107603027) (lf 8389615675) (lf 138552693194836)) (node (lf 1044928033423917192) (lf 139103322218715) (lf 3178785) (lf 1044928033423917192)))) (node (node (node (lf 873787397950718084) (lf 8707655931444491223180) (lf 140202833862875) (lf 3522869)) (node (lf 1220629) (lf 31339772813337) (lf 7584161893) (lf 3252619)) (node (lf 120409073901723) (lf 7047012421) (lf 111225898279995991730552880) (lf 139649520484396)) (node (lf 29140078370853) (lf 1777753) (lf 140203773386943) (lf 29140078370853))) (node (node (lf 1237127) (lf 62125695688749) (lf 123710025212113) (lf 3490121)) (node (lf 86321931657363) (lf 12953493661) (lf 16040943787) (lf 3539327)) (node (lf 4228112407) (lf 7315628109) (lf 958563) (lf 12886425658)) (node (lf 125905692598437) (lf 1117015867454554264) (lf 3457285) (lf 125905692598437))) (node (node (lf 24740957921293) (lf 106114751733905) (lf 6778806307) (lf 3490133)) (node (lf 10256524826167014998022) (lf 106115691405487) (lf 68726792429613) (lf 16912449543)) (node (lf 18143888220177) (lf 1958095) (lf 2089209) (lf 2031683)) (node (lf 96218610196643) (lf 68725718605909) (lf 3326231) (lf 96218610196643))) (node (node (lf 5436088337) (lf 11363716797751741530148) (lf 1062977070777794724) (lf 3359079)) (node (lf 119307817394313) (lf 1614019) (lf 7584211051) (lf 138548935098396)) (node (lf 123708011454617) (lf 48933972369477) (lf 8255266875) (lf 2031830)) (node (lf 32438747504683) (lf 123709890928845) (lf 3211559) (lf 32438747504683)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 122610245099679) (lf 3473719)) (node (lf 29139004465171) (lf 34638576050203) (lf 136905372803301) (lf 3375485)) (node (lf 10478164982626875818004) (lf 7046995977) (lf 132507192107185) (lf 16644472884)) (node (lf 55528894308389) (lf 123709622509781) (lf 70927023743073) (lf 55528894308389))) (node (node (lf 1140924421) (lf 62125695672337) (lf 123709890961617) (lf 3293515)) (node (lf 117110136283283) (lf 16980123805) (lf 68727060930667) (lf 12080021511)) (node (lf 10805829783) (lf 14832771277) (lf 1007699) (lf 1753280)) (node (lf 125905692565637) (lf 6241869851) (lf 3547567) (lf 125905692565637))) (node (node (lf 918820095555379332) (lf 8855234388183685070992) (lf 59930162520101) (lf 3277151)) (node (lf 118208171548823) (lf 106115691372703) (lf 139104396091627) (lf 125354526933016)) (node (lf 10625473221738958618640) (lf 62128917192781) (lf 2089143) (lf 1753295)) (node (lf 89464347826474012186542088) (lf 68725987057741) (lf 3522841) (lf 89464347826474012186542088))) (node (node (lf 11879456905) (lf 11363716797751741415444) (lf 1612349146718289990) (lf 3539307)) (node (lf 972861642219094152) (lf 6778626117) (lf 69826572574767) (lf 12886278184)) (node (lf 2617548835) (lf 102762974726248130400632852) (lf 14020102025499227619436) (lf 138553498501216)) (node (lf 102816082649251) (lf 139103053717709) (lf 3457321) (lf 102816082649251))))) (node (node (node (node (lf 1204357) (lf 59926672416811) (lf 9298154428528259072156) (lf 3178801)) (node (lf 5570207763) (lf 34638307581975) (lf 1908841) (lf 3457393)) (node (lf 32437539397651) (lf 55530505150469) (lf 140203907735727) (lf 125355600674856)) (node (lf 93469629776035) (lf 121510599237781) (lf 16980476124) (lf 16644964464))) (node (node (lf 13221666949) (lf 12819226795) (lf 53332690051161) (lf 3440955)) (node (lf 46731190542357) (lf 104466155389082) (lf 136355080077480) (lf 3506557)) (node (lf 14832345237) (lf 1925325) (lf 1085498367919587536) (lf 13893025846)) (node (lf 88255274378863047984037892) (lf 136903762043033) (lf 3252619) (lf 88255274378863047984037892))) (node (node (lf 2751602697) (lf 106114751783081) (lf 8302034753247350751392) (lf 3227987)) (node (lf 117110136316053) (lf 69823216705591) (lf 68727060930661) (lf 1753095)) (node (lf 12819095703) (lf 15906611405) (lf 13651140117477859147826) (lf 16913006716)) (node (lf 30239321546787) (lf 14967087323) (lf 3260687) (lf 30239321546787))) (node (node (lf 1433745) (lf 3959873587) (lf 107598678058756990325784612) (lf 3514795)) (node (lf 1253401) (lf 12953575601) (lf 132507057823917) (lf 100066027552796)) (node (lf 123708011454623) (lf 132506252353681) (lf 8523849851) (lf 14363033684)) (node (lf 792726454291169416) (lf 68725718556701) (lf 3490077) (lf 792726454291169416)))) (node (node (node (lf 1335443) (lf 11068532857727317475340) (lf 69825498701855) (lf 3424565)) (node (lf 10403094675) (lf 11437260579666835849238) (lf 925801) (lf 3391859)) (node (lf 120407194837147) (lf 1026932878448541828) (lf 70926084202545) (lf 14362705964)) (node (lf 29140078338083) (lf 118761551593620) (lf 14093889002893577273406) (lf 139654889193596))) (node (node (lf 319495) (lf 16040583343) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 29139004465157) (lf 16980123835) (lf 109412288176133265261609002) (lf 3408255)) (node (lf 6375612447) (lf 5436448837) (lf 1085498367650955440) (lf 131953610063926)) (node (lf 125906229436579) (lf 136904298930329) (lf 3326211) (lf 125906229436579))) (node (node (lf 684626317392527492) (lf 106114751766673) (lf 1013430876934635680) (lf 3391829)) (node (lf 1237015) (lf 69823216672799) (lf 68727060930605) (lf 16107233392)) (node (lf 1318945) (lf 1712335) (lf 7852564565) (lf 15302418532)) (node (lf 3691307043) (lf 53332555817045) (lf 3211543) (lf 3691307043))) (node (node (lf 3288473613) (lf 3959840787) (lf 128108474179749) (lf 3457381)) (node (lf 84628054252200188107194376) (lf 581699) (lf 130307497500845) (lf 125354795368476)) (node (lf 123708011454621) (lf 5704933395) (lf 8523833451) (lf 15034138720)) (node (lf 1044931881915957384) (lf 123709890977949) (lf 3277089) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 1433647) (lf 140202833862871) (lf 3359031)) (node (lf 15944596496403) (lf 31339772715033) (lf 62129454227497) (lf 3449251)) (node (lf 1286173) (lf 4765294601) (lf 111225898279994892218925104) (lf 100067638165556)) (node (lf 24741763391493) (lf 6510288981) (lf 140203706269886) (lf 24741763391493))) (node (node (lf 1368199) (lf 62125695688745) (lf 123710025212065) (lf 3195211)) (node (lf 99516071190675) (lf 16980123829) (lf 130857723322538) (lf 10200743943)) (node (lf 6375596055) (lf 7315496973) (lf 958547) (lf 12482797626)) (node (lf 99517145063557) (lf 1794139) (lf 3482023) (lf 99517145063557))) (node (node (lf 24740957888517) (lf 132504104607913) (lf 876643) (lf 3539285)) (node (lf 87421443301523) (lf 106115691405471) (lf 59930162339885) (lf 92369177608216)) (node (lf 53328528777241) (lf 1712209) (lf 2040023) (lf 2031811)) (node (lf 819750800901554310) (lf 68725718605853) (lf 3375385) (lf 819750800901554310))) (node (node (lf 5436219409) (lf 11363716797751741530132) (lf 127558718357668) (lf 3457383)) (node (lf 720660063086346376) (lf 1630403) (lf 69826572574827) (lf 139648446742556)) (node (lf 123708011454609) (lf 51132995624981) (lf 8255135803) (lf 16913186940)) (node (lf 32438613270563) (lf 139103322218709) (lf 3227943) (lf 32438613270563)))) (node (node (node (lf 13221568645) (lf 7449600047) (lf 9371954918371161129118) (lf 3506487)) (node (lf 46731190509587) (lf 11585104751532957909034) (lf 132506789388457) (lf 3391869)) (node (lf 10478164980977407000588) (lf 12101532535098593296392) (lf 132507057856721) (lf 139650057355316)) (node (lf 29140078338053) (lf 136903762043093) (lf 70926889525345) (lf 29140078338053))) (node (node (lf 1677795333) (lf 62125695639569) (lf 123709890961569) (lf 3342667)) (node (lf 86321931657349) (lf 1135009372759752860) (lf 62129722712109) (lf 12214255623)) (node (lf 12819112095) (lf 15906513101) (lf 1007667) (lf 15033958496)) (node (lf 125906229436549) (lf 6376087635) (lf 3383707) (lf 125906229436549))) (node (node (lf 918828891648401540) (lf 3691421747) (lf 59930162274341) (lf 3318163)) (node (lf 118209782161559) (lf 140200686117047) (lf 132507057873069) (lf 131951596797976)) (node (lf 10625756950164884652048) (lf 7584096337) (lf 1761463) (lf 15302516836)) (node (lf 89464347826477860678582280) (lf 53332555702301) (lf 3162395) (lf 89464347826477860678582280))) (node (node (lf 14026940553) (lf 12148056213) (lf 1612349146718289958) (lf 3285391)) (node (lf 972865490711134344) (lf 5167947781) (lf 8523735147) (lf 11274838056)) (node (lf 2886000675) (lf 102762974708232082422267924) (lf 14020102025499227619420) (lf 131956697071716)) (node (lf 129204361715875) (lf 121510330736797) (lf 3506473) (lf 129204361715875))))) (node (node (node (node (lf 1335429) (lf 24741897609229) (lf 9298167940976408625308) (lf 3309873)) (node (lf 1812127763) (lf 11437260579666835947558) (lf 7584161893) (lf 3482023)) (node (lf 50031738724379) (lf 125908377247941) (lf 1144045712696787118) (lf 16644374568)) (node (lf 1351717) (lf 119311307415701) (lf 2089087) (lf 138554572243056))) (node (node (lf 13221798021) (lf 16040452267) (lf 53332690051153) (lf 3522875)) (node (lf 29138736029701) (lf 12953542837) (lf 1925227) (lf 3539325)) (node (lf 14832345229) (lf 1925315) (lf 1085498367919587504) (lf 116560447045686)) (node (lf 99517145063587) (lf 136904298930389) (lf 3260675) (lf 99517145063587))) (node (node (lf 2751668233) (lf 132504104607919) (lf 1013431976714764448) (lf 3277139)) (node (lf 117110136283269) (lf 69823216705583) (lf 62129722662989) (lf 1753223)) (node (lf 14966579351) (lf 14832738445) (lf 8389566565) (lf 14227767363)) (node (lf 2751782947) (lf 14832853147) (lf 3293455) (lf 2751782947))) (node (node (lf 1433759) (lf 3691405347) (lf 107598678076771388835266596) (lf 3375461)) (node (lf 84628054252200188107210772) (lf 12953575585) (lf 139104396091597) (lf 102265050841116)) (node (lf 106113677893785) (lf 1008921229322190992) (lf 8389615723) (lf 125358553464916)) (node (lf 1044931881915957412) (lf 68725718491165) (lf 3522845) (lf 1044931881915957412)))) (node (node (node (lf 1597587) (lf 11068532859376786243596) (lf 12913153249393756454942) (lf 3473717)) (node (lf 10403111059) (lf 11437260579116744491030) (lf 7584161833) (lf 3424627)) (node (lf 120407060603027) (lf 113263053914246) (lf 111225898279995991999184976) (lf 16644407340)) (node (lf 55528357404707) (lf 990910679573102740) (lf 14093889002892771967038) (lf 55528357404707))) (node (node (lf 581639) (lf 1450033) (lf 106390194929469984315408416) (lf 3408201)) (node (lf 46732801187861) (lf 12550840477) (lf 16040960235) (lf 3441023)) (node (lf 2080595991) (lf 7315529805) (lf 1085497268139327664) (lf 16644489270)) (node (lf 99517413531813) (lf 1008925627905638552) (lf 3350935) (lf 99517413531813))) (node (node (lf 756683911430455428) (lf 132504104607917) (lf 827491) (lf 3424597)) (node (lf 30238247673875) (lf 11732412989545260630046) (lf 62129722466349) (lf 2031623)) (node (lf 18144022470681) (lf 1695943) (lf 7852564533) (lf 16107044931)) (node (lf 3691372583) (lf 68725987057755) (lf 3227927) (lf 3691372583))) (node (node (lf 2214731785) (lf 1482805) (lf 129757943210180) (lf 3506533)) (node (lf 88520954929301) (lf 680003) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 106113677861009) (lf 12470404363979179180050) (lf 8523833435) (lf 15302574180)) (node (lf 1044931881915941000) (lf 139103053766869) (lf 3359011) (lf 1044931881915941000)))) (node (node (node (lf 78582687194285503361908741) (lf 3288719399) (lf 123710025162911) (lf 3408183)) (node (lf 29138736029715) (lf 31339638497305) (lf 7047258153) (lf 3187075)) (node (lf 15944730714125) (lf 5973352519) (lf 132507192107241) (lf 14362771508)) (node (lf 55528357437477) (lf 5973385241) (lf 70927023841393) (lf 55528357437477))) (node (node (lf 1630343) (lf 26941055115281) (lf 123710025179345) (lf 3244363)) (node (lf 117108257235091) (lf 12953428125) (lf 1941613) (lf 11274616839)) (node (lf 6375858207) (lf 100344827939109294114897932) (lf 958515) (lf 14362820666)) (node (lf 125906229469349) (lf 6376104027) (lf 3514795) (lf 125906229469349))) (node (node (lf 42333143932933) (lf 132503030800529) (lf 811043) (lf 3359067)) (node (lf 118207768879251) (lf 140200686117051) (lf 68726792233005) (lf 100065759117336)) (node (lf 53328528777233) (lf 6510223437) (lf 2039991) (lf 16912449603)) (node (lf 1384489) (lf 68725987057749) (lf 3408153) (lf 1384489))) (node (node (lf 82209907429036952849055752) (lf 93091568007182266614972436) (lf 129757741613220) (lf 3391851)) (node (lf 7969714099905612644488) (lf 1613893) (lf 8523751535) (lf 98967321215016)) (node (lf 8264866511433774596240) (lf 102762974726248130400632900) (lf 2072701) (lf 17047404670)) (node (lf 58827831877675) (lf 123709890928797) (lf 3375401) (lf 58827831877675)))) (node (node (node (lf 10000375941) (lf 11879702695) (lf 9371954918370892693662) (lf 3522871)) (node (lf 46732801122323) (lf 11585104751532957909018) (lf 136904835899561) (lf 3416479)) (node (lf 10478164982626875768844) (lf 12101532535098593280008) (lf 132507057856689) (lf 102266795671606)) (node (lf 55528894341157) (lf 119311441764505) (lf 3162371) (lf 55528894341157))) (node (node (lf 2751537157) (lf 11215841098488869093392) (lf 123709890896033) (lf 3440973)) (node (lf 117108525703317) (lf 1564735) (lf 68726792478821) (lf 12214919222)) (node (lf 14966595743) (lf 14832738501) (lf 811091) (lf 15302393956)) (node (lf 6641602578041397330052) (lf 6376087579) (lf 3162383) (lf 6641602578041397330052))) (node (node (lf 918828892453707908) (lf 3959857203) (lf 107598678076773038304280644) (lf 3375457)) (node (lf 6715326495144419672198) (lf 140200686117039) (lf 139104127639781) (lf 16644243480)) (node (lf 10625756950164884619280) (lf 6510223377) (lf 139654621479094) (lf 16107823216)) (node (lf 89464347826477860678565896) (lf 68725987057693) (lf 3244315) (lf 89464347826477860678565896))) (node (node (lf 7674638256168252833928) (lf 12148048020) (lf 1612345847780524070) (lf 3375473)) (node (lf 972865490711117960) (lf 6778691653) (lf 8523735087) (lf 13087604776)) (node (lf 87650737709102135901454371) (lf 102762974726246480931749908) (lf 14020102025499227553884) (lf 16644866148)) (node (lf 129205167055019) (lf 139103053717661) (lf 3309867) (lf 129205167055019))))) (node (node (node (node (lf 1597573) (lf 59926672416805) (lf 1826911) (lf 3375413)) (node (lf 5570224147) (lf 11437260579666835947542) (lf 860261) (lf 3539313)) (node (lf 10404368998033204142098) (lf 125908377182341) (lf 1974385) (lf 138549740404776)) (node (lf 24741763391523) (lf 120960776315076) (lf 14093889002893577404510) (lf 16913465468))) (node (node (lf 73735) (lf 12819226791) (lf 106390194929471084095537232) (lf 3277119)) (node (lf 46730922074117) (lf 12953542829) (lf 7315742763) (lf 3359103)) (node (lf 8117288054694580748428) (lf 1925339) (lf 8892402629997261095088) (lf 14362787894)) (node (lf 125905424130211) (lf 123709622493337) (lf 3285391) (lf 125905424130211))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 1013431976714698912) (lf 3342675)) (node (lf 6641530511650192507012) (lf 69823216705567) (lf 62129722662957) (lf 15301927012)) (node (lf 14966841503) (lf 778319) (lf 8389566549) (lf 1753155)) (node (lf 30239724216359) (lf 122060556427418) (lf 3326223) (lf 30239724216359))) (node (node (lf 927837191354318982) (lf 3691405331) (lf 107598678076773038304034852) (lf 3391845)) (node (lf 84628054252196339615170568) (lf 106115624206496) (lf 132507057627309) (lf 12886179868)) (node (lf 123705863938201) (lf 1080978823360118928) (lf 8389615707) (lf 16644735060)) (node (lf 8560081976655523119240) (lf 123709890978005) (lf 3522847) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 15906218125) (lf 123710025195735) (lf 3506485)) (node (lf 84672462880915) (lf 31339772813353) (lf 860201) (lf 3539315)) (node (lf 102815008776339) (lf 5436399685) (lf 111225898279995991999184944) (lf 138550008840236)) (node (lf 55528894275619) (lf 999917878962077846) (lf 14093884496544365527102) (lf 55528894275619))) (node (node (lf 1122439) (lf 26941189365801) (lf 123710025212121) (lf 3424585)) (node (lf 46732801122309) (lf 12953493677) (lf 15906726059) (lf 3473791)) (node (lf 6375596059) (lf 6241755205) (lf 1007733) (lf 138550679928886)) (node (lf 95119098552453) (lf 1117012018962530456) (lf 3449251) (lf 95119098552453))) (node (node (lf 24740152582149) (lf 132503030833297) (lf 7181475939) (lf 3473749)) (node (lf 30238650343447) (lf 106115691405495) (lf 68726792429645) (lf 2031751)) (node (lf 53328528793625) (lf 1827023) (lf 7852433461) (lf 16107724912)) (node (lf 88858040197222780681601030) (lf 53332555816989) (lf 3277079) (lf 88858040197222780681601030))) (node (node (lf 3288604689) (lf 11363446580124630417428) (lf 129757943210148) (lf 3539301)) (node (lf 119307280490633) (lf 811075) (lf 1957999) (lf 16644276252)) (node (lf 123705863905425) (lf 1744981) (lf 8523833403) (lf 16107880560)) (node (lf 1400875) (lf 121510733455517) (lf 3178789) (lf 1400875)))) (node (node (node (lf 10000343173) (lf 7449468971) (lf 140202833862815) (lf 3424567)) (node (lf 46730922074131) (lf 1531963) (lf 7584161833) (lf 3219847)) (node (lf 51129237069845) (lf 5973254153) (lf 132507192107217) (lf 125356405981236)) (node (lf 29139809902597) (lf 6510288921) (lf 70927023841377) (lf 29139809902597))) (node (node (lf 1122313) (lf 62125695672361) (lf 123710025113761) (lf 3260747)) (node (lf 117108525670547) (lf 16980123821) (lf 62129722712165) (lf 11275395112)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 1007715) (lf 16644522042)) (node (lf 125905424130181) (lf 6241869907) (lf 3522821) (lf 125905424130181))) (node (node (lf 42334217805837) (lf 132504104607889) (lf 1876069) (lf 3244383)) (node (lf 100615985504407) (lf 106115691372719) (lf 132507057873125) (lf 14362542104)) (node (lf 53328528744465) (lf 7583965261) (lf 2089175) (lf 1753167)) (node (lf 89464347826477860678582308) (lf 53332555767837) (lf 3490073) (lf 89464347826477860678582308))) (node (node (lf 10805715081) (lf 11363716796102272647188) (lf 1062977070777794724) (lf 3441003)) (node (lf 972865490711134356) (lf 5704884293) (lf 7584210991) (lf 100066832859176)) (node (lf 1335331) (lf 102762089264516544363790356) (lf 114852675792889672658419804) (lf 16644833376)) (node (lf 10994736874783114616866) (lf 139103322218701) (lf 3408169) (lf 10994736874783114616866)))) (node (node (node (lf 13221601413) (lf 16040468655) (lf 9371950412022486253726) (lf 3359035)) (node (lf 15944596496389) (lf 11585104749883086422042) (lf 136905372803241) (lf 3441021)) (node (lf 14832345243) (lf 12175328519692063703106) (lf 132507057660081) (lf 12214362166)) (node (lf 55528357404677) (lf 136904298930391) (lf 3195139) (lf 55528357404677))) (node (node (lf 22541666230281) (lf 11216124826914795126800) (lf 123709622460577) (lf 3457357)) (node (lf 99516071190661) (lf 34638576148527) (lf 59930565189677) (lf 1597575)) (node (lf 10671579287) (lf 15906480325) (lf 811059) (lf 16107700336)) (node (lf 8412490009117514285188) (lf 6107586587) (lf 3211535) (lf 8412490009117514285188))) (node (node (lf 9961593105864873607174) (lf 3557187619) (lf 107598678076773038304280612) (lf 3408225)) (node (lf 7896026205551489900678) (lf 140200686117023) (lf 139104396091621) (lf 138548666662936)) (node (lf 106113677910173) (lf 7583965201) (lf 16712016089) (lf 2031695)) (node (lf 128104447402121) (lf 68725718556749) (lf 3326235) (lf 128104447402121))) (node (node (lf 1543675923) (lf 1499191) (lf 1612349146718060582) (lf 3408241)) (node (lf 1269787) (lf 5704818693) (lf 140203907735787) (lf 116559507521576)) (node (lf 11208532131) (lf 102762974726248130400518164) (lf 14020088513050675347548) (lf 138553766936676)) (node (lf 1417261) (lf 9298167940976811344028) (lf 3457325) (lf 1417261))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23e069810f011d17be12d82868b3b096c14241a38b3a168c2f78635099e068a20fc569083d004636580108c871b3c323462b8d7a1912314c6c50c850d36363862a86531adc31441818d820ca2019c03303010bce1a682f286531afc194400f801e0ca2003c00706510036006832880231d3c00846478ea60042322c7210021190e3a480108c571d2c00846298dfa0042178c2f1002116ae31485aa8bbf18a42ef45d18c52174218fc65b063d017e32d805e8003196c00045a58cf616921a5c691069517ce34885f28b9b1a442e645e38d2e178a2cfc6970b3d176e34a85da826f18ac09b40158c560052300c62b0c0118f6349863c8c5f1a4c31746398d3a18e22f3c69d0bcd188634e862080eb198c03a46318cc618c22dbc6850b6d16a634285a88c831a14341463f8d0a19ca1e0c6a9078105f6354817c8a871a3c2a1463d8d1a150a31cc68b0a8512ae33b84aa8bdb19e425545e78cea12aa1e0c65507810d2e321834a8b93191c1a545c58c8a0d2a19ac63d0669170632083348b6f18fc19a431f8c720c7a0bec5ed02f904de2f3813680eb172403a405f8b8a017a2d8c5c100bd00562db80148b5316c400a40018b5200022d2c5a5000116ae2d580008a0b00a441b424b80c2092a20fc5490ff9106e2a5881c881b15143d4436d8a921f521b3c5490f410d9613187ee839f00ac0e7434b85da0db2184c3470819034601480d0809b0bc4184402f805e0132025c02f009508861a5836681c30d2c1b240318062038206ec03101b9037e01880de830308840c041d38066074a1a7c34f08350c2e178830a883b0d3c20f4351869e1072186c3510a090bce179830c8f6f00c43db468989ea1fe2313c83b0af5170e2e1805e8c4b0f8c3fd42cd8c4e0b322cfc59f0001187e31586248b431aa430f424f8d521a22120c24f0482019a057c0af068b041c00085a10bb90076024879101fa0d1400e805c8f9b1f3413948658a0614a2417c82f0af516f619c83430a51056602f81590b7a1a542f4447189c611c2431c06300c20b823fdc549015a1fea430c5630af5189e313805e8b8719ec2e1481584b6205242fc1130805217613a85f98bf2075a238c1b108e1216e06d80f68c17158c30540c98042032242cc2d905ae019a42bc2a90dc516be41f85af04e121560ce81910e05214e12d87aa848709441214791809201f2202c3230f210ffe202832107fd1fee139860b8c161fec2bd485184ba09da2cec6950b3a0002427c0cd01cd21362728582909709cc424c7af06f1211e24f8560908b0f742bd463b8c760c7a3f6c5350fd9210e075860904e5205e2a788169083096c144483f8a8a14ec29f857f107b19ac22f483b8a720de241cc25b101920de06780cd0f3920d60cc883384b609d2409c2fd10251f362a083788bf31f342fc48318a8e15fc417c7f106f120b62bc882b8f7a144a1bfc49d08e508f611e837f00bd20a6335845c8fa7054c216466b8fa619aa2ecc545098615e22dcc5b90bb116fe2df805e904f182407548258f3209da411c2bd05cd16ce2d985f89043035404746358c6a0c7a40fc6670bed207617e849108cd206e056881987ae0e4c17e8376902f02a41bd4637860a11d22d3c31f0b4e18da2ebc6630bad16be305860d0b5e16cc34f866b0afe14dc22f481583920a12409c44d08b9092e031824b05c20b9a408c45f0a6e15e23ebc5450fad203e0e4848f03b120362a48270901705b412882e68c4f170c33d8626901312740db81e8900f06dc18384728f631ec430f46a78d4e1aa4303480589ae11b2401c0c10715200612b824500cd1ffe2b185788ffb097413b87a30af11fee349869e8ff3113423d47f78ade0a6a3fac53b0b151cee38c81990ef9059e0b281670e751fce114821f03d51fc634f864d8d2619323f7c2c3050d1fb629d857a8fd7089c0f5463389ea14322f1c633063d16d62da85e28b7706d413e42d38b76187c14e42d185a20b4a3f4c16501e51f9e3dc86988fcb0b7416f806682ff07ac0bf81ec8fc71ebc1bd47e18a9e15243b447df8f5e09da3eec7190a9e1d9a2f0c69d0bc11f6e26f846e8fb30cfc19e85828faf158c26885788fab15a42bd47d38d0a1a823e8c79908c50b4e16980668f9f19ac342864e8f9b16cc30645e58b7217922ffc6850bfd090e12180668f9719fc333c69d0ccd1f261f1857e8cd31a4c33447c784a614923e2c49d0ac11f0e2c3865d8f7219723e0c79f0be9184e161858a8ba7039430986a90ba51efe02f831f0b7e1a5c31946618cc619823dec69b0cfd1eee3dc867c8c3b16e430e47b98d521a9a3dbc13f011a03723dac6ad0c2f1a4c30b47b38a62072423d46118b721842304c6090d3a17523d8c6a90d311ebe328860e8f5b02d41c446898d12150a2e3c25302c20b9a2d6c05f0b5a171a3d5c19104e11ea60ce8270830306040e947a78932138c23747a5833209c23d1c78f0d3d19462da86508f430974139469b8d3a1a6a338c6a90ce11e7e3548612837f000c00581be8f3b000402f859f0d2e16fa2d1c0010b43168c2d0479b88be1e6630687978d0a19aa3cac25b04e5192e34e864a8f27000418f85a10d2218d23c8c32708051e3e2d7860a8c0715a42bc425586c6095429545338d3a18221bfc5bd0d2a180a192c32500210dde1bb853306fd1e360e684f708f50d661ac83db0859) (q (ReplayFast.packedGroup 6 0x232646480308eeb15442a987749203166c2be48ff8cd615fa47ec061009200c407d48f98a9a0c040d0846280ef03dc07c8077005d14d619b822084f31134243845e84df09bc29a827891bf23e43b8855b11bd0dee17e837a91f70a5438c48f98aaa237a47ac4c711ea1f2c31948f78cc210aa47ac54d033a131c47248df91be1c4e38c82910e591bd6394871305261bd2394c291052a1bda38bc7030e2e0a3c39448df8aa6238219fc49d0f8a06d42dd88df08e611bc1c2833e91bf008c239479d8fce1bf2278c0c504f910fe00b827c84ab0be4180879282ff0bf42a5846280331a4424f855104a615842aa801902fe1494295833b01c207ae031825482ff07ac296843f00c608a40bf443f861a0c8c070825580f6238a0f5c4ad0a2e0c3446f806302ff1fcc3ce81e48033094c0bf81e503d60064025806304aa0d8c18684ad0a5905fe12988df087e0d8c173822703a60014025817e895713c40fa84aa904b131c0ce882511c922062bf869f0c9a19a444048f3833a09da409c54b102523c62a283d5102619ac2be433d87160e2419e830a91d3130c44288e88b03079400c81ea835f06bc0f6457d8b0214bc2be46278c4e20ba477c1b703d923b62a284c311111cc62a28730905f151c417473189861cc447446278a82153c313827691d70b0c37e48e98a8a130c47248e790ea16fc205858a91cb1134242845e91c707ac0bf81d291c31c9c148871491bf14b42958229095a0c3246dc4f50d3219c446d48dd84c60b0c14648db889a121423d48d98ab61dc246bc0a5007603aa46ac02f01f5234e07b801701f5189e307878f0ca21a7c3134275872a125413a48458ac62112468c76109ba13a433d44e58ec2139426c867a919f088c11381829097153c42543cf879e102421448cd86b6109a43dc44f10f5232e41e87d6916b0f4c45a48c981fa04e407c48c7813209ca462c0990b3d057e0b4815e9187094c0f240d381a603ca0afc15f00cd230611681ea917f05e4138439b87360e222b2c565098215e245ec1e503d61e7600c804a8e6319ac3ff46e58dca1cc20e3c1c703861e720dcc24d09c611b4237852d03720cdc026465d8b16197421447ef8fde1622132c265051122ee3f386c09173059405e80f6916f0f3445ac5670af522ce2bd857906620f3431a48b18392203c189847c909315dc3de863290570f7441585808f9b02a442486a50d3e184432687cc909302a43f6857b0d1a14e4424427585fa09d2457c5950ffd22b625c85650af113e627c84f30f7d07a600d802503d122ae1ad848b0c6520b6261849110591a2624286888a87030c13e445b8a86093c30886490d3209dc1be845b0afd10ae1ad842a8ba7174c2f7489f913e11b2454c0fb01fa022401848a58ad62292453c4f50d8216342b586a8914b15b43df48a381820e2c00d80f8914315b42c345238a7a119210fc49908da0cdc2968523043e0c323a5c1990e95227e012804c913b0d6c24b85108f4b096c3d246338b3218ca349c2370d25226e3e7837484eb02a413a413d827a107244cc24f0c0d225e1d48560912b054c0724893867a11da448c7b50d811cde35e87368fb7126c3ed47e38c7a1a7a336c289050a169409885cf01a109d62a58295033219b429f853d0fc609d2336c54b033219b206ec13901b9223e1c38389111b008c185426584ca099c2cf46e585621b92445c5870f771eec28648898ffe1ef4287488789de11e23d5c7ab032218342d9880e910b1e5c3508578910715e43de850c8e471344391488188ba14f41ba487f853a021414d829d094e041c2ef863a8f871f0c21342c18202053408c42bf85820afc2d8486d820a21b231cc69f0c9a0dda135c26b06d618e243ec44f08b91bb613180cf0dd921ee31a84510b4520de2f18875106e1efa302c2c30b1108fe302823e90f313cc2c4486f825a0a72176c2ed05d20dd2073c0e710de1efa3aec04101d51d6e083829c8ddb0b04143434d869a004626f84e90eba003c003800d00210d363bd875b09ca003c003834c8dd71bb426f86ea90ef0974346487585960b242df487390d2098c38f43cb879610a2438c029004e03a21dac3b5061121be17682e906f50ed61b483b506f121b61b483cb08120f02095c1290256162a435c349068e161a434c2ed05de093a433c56f058a20de27c85889043101c40ec4f50b0d12de25b844f08bd1ff61b483cb06f11fee07f8407078d1fbe3dd850e8e4b1554392466d88c619bc33686110ca209d42a088168f43137c2c147538c1a16cc34940e78052009c073474f8c7e18323a5c44d0912117a3a4c66f08c51c8e0ca845e8c571c8c0078007001a18aa390c7cb0a1d1bf62b786c08d97155436a46c786ba0d5435446c189ea162235fc5530ee51af62a987348d6f05040a383c68cf7001c33d46a98812102c3df4693808a1a4a34ec1f308aa05f234bc23500a2083234ac2ff0b511a4e24b81dc869b00341a646918aa61ce2347c36b06f11a362a780a904e51a2e254800180021a162fe81f68d071964184413f857e04fa33dc00f001a190a33cc1f10f3919de17f83768ceb08dc28946738386061c0ec466388e611bc19fc33f00990966030825880eb01441ae8074827f098c0e38284811b04fc04680308cb7096c2f782730cab14cc30a464785e60e3a322c0b51041043e12f82610b45) (ReplayFast.packedGroup 6 0x772074c12901d10bee01d82fb06390d1e1ab835f068d1386270852c92ef15242a6877e8c1318243ca497581421e52087c10f04e602544b5477b89a21c760ce827882fb07140be4333823a0ccc2bf441b833a106a1a6c25b04ba1c72008c011069a13643bd48998ad222624b9c36906f1061e0c381c50d3925c61eb811892df21ec231426984d207cc3fb489f83a2060a00fc341003d11be44f846e9133097444c836692db066c137496b8b46043c0c5880c92d30a1414381cd03961412232c53f08c901ae035811c910b152442280a11109259e2b185d88feb15bc080840b0fea0a72413c0a1104d25962b0838108d9209e413826e89ab1354260863a92c70f441b4882e870b0674465431b84fa0e1423940b7816e0e22013c02d004e0c6a05bc387004602dc17848cb8a8a1344465489b81821eb432140c1860e03041c646558f4a195440a4873817e06ec13e4733805a00ac23e47218e6615bc439412d8f721e7c097812d0fea0a1a00ac09f0029122611b84888b93121c44d44f9836e1722255c4bb09550d1e1a384f8802b0c0400a448989121c8244dc54b11351f2e24587ca90f70bbc43d48118a8a2042255c571095523d624288f48ff312243fc48458b2e211231fc48f0c7d24462a289108bd314f41be426184c209ca1f0c3e100ae046a2edc1070bb617a2346c25b0d19087e191821e83b701140ed48858f4609ba3a4c52b0a5a1364186401580a6067c01d80150e910876248888483d308740f449618d3e257e334881292bb012407e48858a8e0bf42618885122111e6247870485d70bac17784788117022c151495b89ea1214474495989ea2222390c195098e1c8243fc87f0e090ca60da8328803f007c026495789c614b22c6c2fd0b1a15da41dc52f10750896112830c92ab086423d495389de149a4a8c49108b923061b5824e866315b4204858a865f0cbc19884608b9300142e4480983822302059c0b304f9172624e8808881b10343d187d68b5716ac2e4494f818624f2004c009129d24f613e81b512791b1e06588dc8b1b1a7c334864d0a460dd21a4c1f50d8d0d1e1a483470b19253e06a86468c17152430549458f461e52233c94504f91186230853108cd25363aa856310d1252e2a48786914b1ce42a9874089f313e4452858892930dac068468f8a9e027434747f983921fe24a3c1c90ec106ae0d581bb0c85249605687948a6f193c29b8924865306ec0d58328928325043b34945867a00941c548c7833a09ba3cdc54d0a7614dc3cd486b90d6098446347ed87ba1fb2391c44d09121c8a1e5c409079517c62cf85f1039d250e1b787dc9137113417e889b08c525062a5877c921b1dc41d4876290d721ac4868270927f02cc05f8642919b166446648178a92205a43fc1a50366190a437c86f10fd24f613e81b306791c3e38782b50de1200e183880292770aa439b4939808e0cf241ec83d0af124de0b6816100cd24d607e838b00360cf2273c70d09ce136c179493389c2135c1794931836e069c321492d87aa1d9c1ce892c925f0e4c3b1492d87920f741c480bd0ddd24ae3cc846492530c142394629800e00340078628860b0c1c1828181001a003c1784927871e1dc2275c30509d611da40bc81104e11f3e40987cf0eb103a609880e88eb30e5440b42438eb2090a0afc75902bd001e3ac8006801b1d64006400f8eb2003a42cc75910b11f963ac87e484831d6412048018eb22002168c75905a1019e3ac80668f371e6c13848f780360c2a446c8f70c1d008e1c3802307111f661c383890fb22232492c79708b9248e3d1868c8c17182c13849218926117a40fc81f08c51de63c38779073e1dca40bc2fd102d1f2e40987cb0a1921261ad848b07aa151c2b1859b1091247e26483e50af924762658578921b243413748919122205248dc4c904651fc62a382fd09860dd43f8857692330644137490f83920a2a3b0c263121d1d663ac8760902b0a3c40a491780fe0a22461c49b036a230a429c28f10a51d662a9875891cb0d6c28647218e422392408c60d0f1e1e5c34f8810922b0a3c39646098c120392489c0a90db918de3be878309861e1a0d4c1a909d618da24bc497092a1dea488c4c308cd243e16182848fdb1524299869b0fda09ca486c0ab021d08ee01780f4846708ec11986a88e4313d4390433b8a560cec292490b87aa0dda484c58b0436161a01fc157007e03a2169c0ff05a523ce268888185fa2202478c5530e4d22c626b846e90d7065c0c485a28c7f0a3c0cc854d089a096c0e482890c2a186433385b30c7e22c4231474f891211340e488350e9e11f210fc4e1043d1eae14787aa8e9715343a547a5851e1e9241ac54d106920de4358836914f1664453445b8a8e116a440c547110122c624788b08f57096c3d5425585d20952363c3470d8d23b624388f089f30d2427c45d38522174a416c5451059071e01581c68f9b151c3e648898b2a2222354c3470d5123a62ca88ec82ab1514474407582aa01d2398c5950e6121b62a488f28f4b15343d247238a8a1c8a41ac28f106915ce2b9886c8d3b09a434e4813890e204a47dc55511b119ee47d87048023137400842f38ec219ea047c0b5011d00d601a82f2920f088c11584b29013011c404821d83da08740e94905849e1992481c1b304f9228e1d480030aa6155406080471146))) (q (q (ReplayFast.packedGroup 6 0x268e024816f01f506be02381ae904b0d8c22546278ac6189a38dc25d1049007600e844a8de305c41d380fc82ff1134243817e8dcb206c378441f8e321cdc3c38637083d10a61c6853500f603f2156c6e5054a0ab2038c0710851109e0fa81f10f7d01c603884268d0705c417345a78b4e1a0a388c199032a1c6c15787108f131dd43c449a187e6160a069c02f01a5264e40082e31325058e0b18415089101a603489688f770fdc2c146fd89ea1eec37e424384860b9a4cfc103020a1e4a4cec1310ecd090612085289337058c0b9806693330d8c2244505839201144c481db0ce6064c11782350a091f062cb89988f331e643bd42858392098c14989890f820a124ccc3dd0c15261e030898688cf030c2334929916224a2049c103012604623a9c0a10ea51d5e2cc889c8e17154c38546798eae19e2087c757021d13563ab84d48f271d5c3c9496f8eae25ba4b4c75712d121ee3ab887a859b1d5c16641598eae056211ec757047909563ab825491cf1d5c47348a78eae229a0e3c757038d21be3ab886e857f1d5c15f48758eae21d23dfc7570f7d039e3ab80e6863f1d5c18f45a78eae169a2f1c7570bc518ee3ab863a8b5b1d5c2d645c38eae170a2dfc7570b7d017e3ab805e8c6b1d5c31a45b18eae16c20d1c757034514163ab85049227244c3b341bd86c2112a005c003001606f24cbc4ef0c0916a6029803d0b511cd63b0873484b3019412c40c78226031a3a9c2950ea513de27b82310a2126560b180669327105c2c949918b2e1dd24b3c0c30752119a220c36107e211024abc3630fc9184e14a86128af315a42bc48958ade255a097c56f025d182614886088be300ac2f8441b898e106a0b6c16d11291ea62a488ee8ed715343d4468d85221a32238c59512cd108624d8470876310841d84175884205d2200c42108010eb621083ac81c31084070434f88420d3a1a8c42106a10ffe21083fe889311243b5444388861daa223c4470ed51116222876a888311043b5444b88961daa0b7c16f0ed505ce0b9876a82c7058c3b5440f881e1daa1f5c3eb0ed50fa61f4876a87cf0f9c3b5443b88761daa0b8c1710ed50e661cc876a87430e843b54435886a1daa21ec43d0ed510e621c876a86c70d8c3b54437886e1daa219c4330ed510c6218876a882b10543b54417882e1daa208c4110ed5104e209876a86c30d843b543f187e21daa1fbc3f70ed50fd61fa876a885f10bc3b543a7874e1daa1f9c3f30ed50eae1d5876a873f0e7c3b543a5874a1daa0b5c16b0ed5224e1a188928ebf0a9c39b47578eae1d7a4c7c2c3126d1d5e2a987568eef0d541ec842c8ed71dac3bb453f8986124c0cc853e931b0bf41be853d11a5262e34d864b07c614ea3e8c2630fa125760b6895c8ef715243bd4905889a241413c41fd83fa019a425c0ad07c6212a4c4c045101d180e2a486028f9315243e4498781ae205a3f7c563091a132c11b84f50b2a1fba4c2c293128d23ce1f188f28cf309a433c41d7846e075a49bc2ab0e6d1dae2a9876a8ea7064411b875312311c762a6871c913f152442241f983f2227a44ac2510f211b163c180ed0db502de36280b690b31b1449b42438d8a090a0afc6c502bd0bc636282f0864b1b1419246478d8a191a406c6c510b11f9636287e484831b1412048018d8a2002168c6c505a1019e36280668257102c09584288fe3028444a410f8ac6043a367c50305ba164a2cdc3e30a8e02b429c82770c1e1e3c328869f0a7720ec2bf45398a761504418437587aa166c2a3849105fa130c1ba85390a7a203229bc2a50e6d0dd617e854b0726166c1ea87f10a6e0dd2362c6cf0aa61b124b9c253093614b21e8c3d112e5055e0ab842c9307152438c4981828a205a4b6c143102d24762b4891c92c708ac1864951899622ba009c56f002524f61ea87d491ff159c4b148ef84ba09c246ac02101e5209e02388ee8ceb0e741c4456584ba0a7a087c565021e02944b64613872e0114413446b899619d20a6c56f0c250396067814d01c9009613e838b004a11ac19e47f582a204723d8c2c70fe915e614e87b10af10c7601b831c91a71514261895084c30254130483d84ba15bc127482987ba166c2fc479b8a8a1e6c39146798ade0a743fb8101020619e2076c0ed0ec61954098481791a6235232ac3a90aa615542b084990036030c32a87268f37134447f46558752154c2b084990eda195438a474f851e1d3a32ac6550e01006e19e838b0006006a3b1c5530edd05e606180f681db03b4098c5530ec503b61d48553108e1dba03fc289050a04c4068401392ae004c16183650ec21fdc2c4807f02f21a2a05cc0b912790376076808901b906060c0800f000e003417883868a7f151440b879b0a7e20f2302c56f0c09075e0c881d6903f113417e854b092a207c40747d18ad2093a33bc5970819029e053867683b7123c0ed474f906a18343cb85b3092a06642a6844d0e9e203c18984628dcf15343e88276855b0ab437347e38fc615fa406c8290aed006e00d80f88bf3132c2be458b8322096c14781c90bf22032097c2c7053a04bc2c5497f840e14422c6c54709a216323d4c25d0f51255e162829b042e1622459c321064e13b2312c25b0c4915962b288b29193126c4ab41e9803607a207cc8c901f125f6335846092f706d424d81ec826704cc2f749798332) (ReplayFast.packedGroup 6 0xf542a385770d3216843dc87270e0218a4247858b0e2a0ac41ff85f3134d03fe0768499112e154410f846f09ae15841d587e30aaa154c07f80e100c6018411f835105c20aa415083ff078e18a207fc55101da12642aa85610756087c44b846f09ae06e43ba85530fc604c4458852b029605942778963044a1ba407f8715054a1cdc35f85970a8e211439386990f72181207fc26d0a9e02b415d82a301fe25c42da86a3108a1afa078c25303d622c4295885901e21fca076c551121e09fc076849f0d22211c129858d075608fc42c825311c622c402480e10646258c19d458d81da211c1d58253093e243c13f858d05ce03c43f987f68b1b03b442383ab04a6127c487827f04561fda202c1bf0e2903b607684038aa61db2076c63f0e6e1014201890f0b1a1c540df86bf0a0e13443ba82c30b2e23b4076458d8c7e1cdc20286910806243c28389770d7e163410c87750586165c076893d0d4a1a7c308864d0f4a206c370458d833a141c2b487750586165c07683d50726163231fc4050d22100c487855105520a9c31f8131054a195438a87810e121e2c38886770de5195613f82a50e2a096c42a86550efe1c5c2cb88ca8cab195438386e10cef0e4c2cdc4d10b35195612d828f0f4a183c32886770dc918fe34882a7080a243c13f83a9112e154c241896700361c54048825b12ee215413b860d0f2e1db4226845f09a21afa202c691121e101432a877505860aac35e44058aa610143b645bd85661c52202c6910262154c48782b30e2a1c040cc828f0c7e1d3c40f80cb01221fa2201c6910756243c13f855102e215842908683057a19544e0836310c6112422582a905560f0c202840312c616f24e0c3ab0ac21484341817112da243c13f8817137e154c01849bf800600bc044496d80c225b2290c1711002148435c8448935311342cb89b0934f0a9435e490f8aaa23c23f6c0a10fd9232624c849f0e051fa605680370fd21ba22e2c0ad08b1020e04185c4916326a4173486980322362324c49b1161026e1b5809b06f10bb6434864905d922ce30287268ebf1514231470b85261d7a0dfc2af0d2102ce0df80b2835f06bc38541ff83fe269a00ec1ff00390906120870a84b307fc12c400b83fe002a427c1ff116506fe0ff81be8f4f2324385442188421c2a339c7a70e1513ae275870a835306a438541b983721c2a125c24b0e1501760ff805c841f083c38544ed83fe13b2123c2470e15016e0ff805a8423084438542bb83fe0aea26dc4db0e150926124870a835b06b438540e9839201144c4850503b619cc0c9890f046a08bc2d180e90b61025e04b884e92930e8422246398c7215fa22cc54f0ad20f8c1bb86530c9a184434f845910a102be05082910a92196a04ec09d015d24261d58449088a0ce41104459921211643e449098c9a1a7c324818f0342153c2b4825d0f92093c25e84cf12111d8e02287aa8c271d8c3c141fb82a6184a0e8c1d103f6060a178c39d070e1eb401182f090f3063c0d08000826704d4099466d85e20e2a2b5c56b10f114361b489490ba218ea0cbc25b032e0624138408981f6022407e42af855e1c2a0cbc25b04e21e540cb850c847f2164173405f80be08fa1e5c69b07951436286866c82eb018c0328174937b1ef436e49bb881e1112289c2390a2526e630a8533124926be24d846e8bd709744d744e389c61c2a0aec5c30bd605724c0c3a108cd125624a877c92ab15142b184d10afd21be1fb82f28f83096c3e043d98f1e1a7c30385a10f3e096c2cb856305860db4301836507b221ba465c3d50c1506c60d8870a8fef14ac19d81eb83d603823dec5530dad11ae265846b0f7a15f2255c45309551c6638a87188f6b098c16187f684cb15bc16189470f6a163a0e3c2cb10ea071c13247158aa61c52126c24d0e151d7e022881e87f30fe442642a7854e1c2a35cc06102c226022b6c70b05861d7a15ac59f10e901ce26185450ad20754226848500e6176434c86a10ce21ee4320877509ea16244338733058e08f210cc2b50e1501ce242844d098615a43ba859509ea0e143ce88cb12b6236c44186b904320b0c163818d00e6073e2b681ce922f154c37442b7856e1c2a450c4bf09a6178a204c409114124261b583690f25086e10d8954918315bc14e8269133d19ee136867b0db922fe38986dc8ff70ae445247d3872e1b72367c8d90e59144e1af85128be7098c161856f053a1fec0a645f187ba1f4a09bc399071104b6067812d081604da2b6c5f30b61143e3db86468027004c3d4450d84ce245a11ec50f047a1432223c267118108f6039823c8797247c45a886b115a18d2130c6cf1336111a12fc399070d056613085f104be22fa038c4090ada0f2c4848071025605624dbc1c9108126d622b84a08fb30fb43ec470d87e61f62385c70b0e191f8e26f8499043e11ba1a5c08706951e762ca879c80a7014c02883bf84c619e21dcc2c30a6d0ede1db829d07720efc3f143b78c46168431e8699076e15fa2f6c4fb03ea17b430f87f691b7236c23849b38efa113417e89ae932b26b44ca82e69363121c1c249af833a1b9a4d6c17305cd26ae21d82e68f3b1e7448e49a98a5614b42568962934f0b9c0b582ba91e70e54479471b8a9a1c6a0b7c4bb0f7d048620883e9088d00760b7804900fa03f400e81210895269608281010f7d)) (q (ReplayFast.packedGroup 6 0x14d4225407382ca00941368789017a165437f87c50eca01cc226873713620a9a0b2c08d03aa04c4017c5530aaa15840b880110942200c0b280b5005e03ec01880610d722422017c02f00c201ec225844907ce10720b2c1710de20e2401783e700c201ec20e8448804b158438a899d0186009205ec0110c25023600881310c2602342aa85610aa6120c3c4899109ea158c39386910e8e1c04361835b017a2074445816509961012046c9910f1202342b083ad093a1cf20b2c28f0d621aac30e81e9136e05cc06588b8817b123427a8991073602f448086a10c82239205ec3dd073e1094211817305ea18cc05e81650d0203f4317831c87371b0c3a389910996132425c81bf04661c542a48341108a05cc05e886107920e221a0c48d09ea1a84320835b0a21023600889910f1223ec30984f5011a0d0426581bf0e2a0e6c34c87b90aa622cc1e5c2a70e6d0e6e2a488608683004430989010022184c07cc6a10c8222aa046c8fb07920f741cf87ad02e602f40b288b90736257407c808d008e049c10c834100b50eb62a2844d0986158c455867f0cce1a6c469857705ea0e7e1e483dd071a0dfe05e8172816f02dc0b94351843205ca0cbc6990d4a1e7c3088196861f0fa44dd430b887a14aa0f3c22903cd0b4e3fd817285430fd40b94275814205ca10fc35b08d507a62a48533079505ae0b58173922e1bba074c1731331025e0228293012e03a20dcc5450b2a12220bac4b9123505a624e85550f8a0e941bf8663000a07a20afc25b081904f61b084e081ff0e641f3888e81db096c42b834c803302a41f183770f5e1a32008c55301da1b5c3ba801101da04f407f855302be1c540b4817500321c020bac2950332221437441698d2200443ba80ff089a04f42cb815f0e2a26c410c415f8d220ac4008813d02be0f7448b415f802203fc0df84d10d22154c22684870a8a1dd409e85970ac615dc34c869f0d4619c433486610e4611740af815302e9057e348855301fe11342438775002204f42cb8397085a1c04187849f04a6155444387f681ff155407f855306a203fc2a988c90eea004409e87150a7215243b6815f0dd2211405089450e4d057e2b0813d01da0eb438086910aa2087c0768253100e1fdc0f588b102be05a402587f281ff154c0228011027a1a443b680ff03720f7437482b10e2a15243d58726837303fc09e80ed0d2212642b083ad0eea00440dc87150e4e0c6c14981850e4e07244c485f50f3e0a9439a41b983aa165c0fd872903221ba430582a9069903fe3ba8011027a06fc33987150a72061444280ff0dd104f60dc81310aa60e942b084990eda06e409885510aa60e942b08499027a0fd41e488470aaa1dd40088275037e1c5438086e901421d3c39342758ac61e6c380413d870e008c185832106c2110409e844a837300443ba85630d2209d42b0839f03720b4c19d8715090e0a8219dc4d105fa151c054819d05da1d642a0853d125621b2176c19d09a2194c32786110f2e119443642d383720bf434882750ac20e7c1ca8011037e03fc38a82a701521cdc361874708b21ba20dcc27506de1a4416981b909dd0b4e13a8561073e1db417682750ac20e7c24782d306761c52169c2ed091e09d42b0839f07fe1c04348855504da14e40548551043e09d41b7846f09ae158400887750ac615d416942ed8d2209d42b0839f06de00443ba85630aea1544176826d01520ffc2778555043e11bc26b85390abe0b4e129858d0dc618ac154816b07d61cdc1a681ff11620d9c15e84350c0e0b4c1e3458d8d22094c136853904ea15841cf8775002215d407685510d1a181c3cf86e905521cd40ff81c110c622f22afc5470e4e1d8c380453981da006437a44ef84ea15841cf876c87ff09d42b0839f0eda00441f180a904da0e541b787750ac615442aa821f08de12d43e4853911c2248a176c71507fe028c17643ff8d2209d438a8561073e05d2176c2750ac20e7c176835188060cee19f870085db00441f185510aaa0e542a3836f0eea158c3b6821f08de12d429c883113160bb41b586150baa17dc3618727052603a213ac4990806127c241839500221a4417e833b04ea02a437d86b506a203fc15386e108b21cda1a8c0a9089a0bf40ce84d10dce15043e7433b890600443ba85630d221c540df8553054323cc0bac2b10dd1004635f86910676211c0ba8457002203b44de85550aa61c3415b813106a20a84380433b80220e7c19d870101da00621a8c19d0b790cee2aa817500220e94098839f01da26f413a8715037e0654150c70b0e4d05d60088551080612642a98561074a1f8c3b940f1844e0b9a008c0f100221afc20185510fc500462a987730aa603c4008856109321db2008c0f102ea0a842838691057203b400882b70b06137c37583510db1004607885070aa60fb41c0801106750d46159871503f706440fd433b8abe11b43b642a18e0623243d084df12c903c607882a10d7e04c42a9870102eb1a440768551093e094c2aa82b907f207ac45881750e910a86078855306de03b41d688470e0108fe3b5873681e303b43de85530d2203c438a822585661dca07fc2190d2103c62a981990d7e1fec0fd86e881db1a4407684990aa2225c3f186bf01fe08b42a880ed093215542b083ab043e03c444b846f09ae12d40dc87750aa61f8c09885970ac6) (ReplayFast.packedGroup 6 0x37436e800b0f0e15a42d0879f05fa09b422b87510f1e1a7c0be873b11b21c1439680e9033a094c06f40e98a8a0f7c267857e81bf1e3c34f860f0ca205c412e85690a8a0b9c10c82bd02e60a742f783e3015a1f24080837d097a143206ec2fd0022002c3c3833b072a1d0446c872d00320d42005c01100160fa43d088a5056e0acc06e80df137a1df438c8767033a0324074873710ee05f6306879702fd037e06f8139874203ee008877081d30aac45240df801622940b88011061e1dc206ec00b07d21e8406e83a70fb10376452800b05560ae40b989a1096a0fa415982b700221e844de877d0e321cdc050854d033a214430687970e39032600882590cf501b60f981f50f25002e008800b0e81014609c80dd026e037a005c0110016120c272806d04a614b41b082f31342121c028877c80db004423c800b857205cc13084d905661c644d080110ece02b407d800b11b21c14396825b056e26cc028c4d9064626ba005c391022613641598719134200443b387dd03aa09d43be82b700a20bd423a800b01920e5418b87ab137a1dc4396817110b5014626c82b30e3226840088767015a0adc0c887dd05561cdc428860d0b66183c32885b50c0e168412e858307921b343a884a501d21e241be853d06d20dac3b885a900a219e40be82c5058e0f843df40518322004411a8051023a01b40ee855b122905f608085a10e3209740c880110d9a1d4433c82c5053216c40be85a284eb13641598719134200443b380ad0fba03a43c4819905561cdc42886070c1a1e5c226883d06e2118a07dc0fb126d09ae30385a10f6903ee159826109b2268400887670e321f7405680fb0efa0adc1358851030a06443ed870484d713642c183c901d21e2400886070c1e1e7c328837705ea20143b8849b0ab61c143968915128d03ee13084d913420adc38c825d00221d9c056819d01f5098600882f307ee213212cc8690e25092e22784bf08bd091614d829d03e22692119c1f51181048615c82750f2903a600880e902421044272412182422294130895704650486074801107d21392074c0e900220964452824b02e20044074812110de2294122824b00221e8413084171002019c294852d0b22202c251424b81d20044125825986c2160c1f482f28497229400889a101d209144cd812110de0044130844b08260eba122c24510c908ce2c985170b0503a627f84d90b0603a421c823281d313fc1258593114a03a43f2424b89fe13641258529082e2004452424b89b210c42c1423389b214a400889930e81087605e870483af075c380421385861e720ebc5530e0905d6400868282cf0ca413e4131833a166a07dc2fd0a9a09dc373860f0a7a19441bd407b815a231a00dc0110036184a017c61110a1009618f85fc803700bc03d801b004a00bc07d873702620adc34841318e3602b40b9855305721ce207dc02f0aa60aac39c407b8e2a0acc452402f805e009435f8375003500be0128011075615844da878900360094017871501f61d0c03d82a70e6e09742b783ab0ac2120c0b887550da2152c00888fb048e1cbc12582e70ada113427a89090e1e0bf42038147015a163c03386e70d621aac10981a1031e187c333826b0f6a204c253800081f71e2401284710d3e130c012895f003501ee01287890d7e006c0178715033a158c2ca821c805f152c452802f075605c42a9877309ea158424181bf054a23a439b822d10461e72017c599037e131c1ad84f50f95009600d80110f1200941d183ab00f606fc309802f114a0acc03dc025074600443b7807b0e2a009407d88a507561e2400d854f07460adc27a82370eae1a1c30888530aaa1c9a07dc07b00361c542a7802507460eac3c4877307aa13d42cc839110c21a8435187470d86190433088ab0eae05d4466407b8e2a00941d1876d07561e2400886130b32006c2a788a507460dbc27a870111f6127427c872704b6198c0c281b100f60aac39b88b30d6202d63088277015a01e203dc3ab074600be3b984cb109100960088613004a00bc03d8402811b0ac40b9407b8f1213d42ca856300360044245807b07920f8c0b981670d221f142aa8553089611141a984070d721074445832109960884153824a80f71a443c485950036151c2b1807b080e2074355869b0af501ee0b885530aaa0044484844900c201ec4544089927605ca017c01b004a1e2420187c50aa600bc008876e805f0dbc49783d51322151c2b18701109213d41ad84c909721f0c3a386c304660d042bd40258f121afc01286910aaa154c39380bd0eda1f140174079857205ca017c2b70b3213d43808237113a19f43dc8605126d009645286bf0aaa154c01287c50ed900960b88011056e00bc03c8031011200944df407980ca050c12c8994805f05c440b80fb004b018c03c89950556218a00dc1310752009409883a9003600bc07187890d2202d42b085550aa6120c393828f011a13d415b81658392075c2fa85f70ce214cc3d98852811b004439f86c5131e1e1200dc1310d2202340088613016a0adc15585530e6e1c041d485530aaa1f1400d80910e361db205ac02f0d7d02361d48024805f00bc1d1890c805f00bc4524073826a08f2017c789011a02f42ca8563002205c4012854900e615542a9802f11461f1419e80b511fa2424203881d0d561a6c2bd83c9070e)))) (q (q (ReplayFast.packedGroup 6 0x2c00888bf0e821a0c17983d1017205b4024820f03da13b40db805c81731c6400886cd0ea2002c3c3822b02e2145c1688067028e11241c883a702e6138c39b87670efa0bf42e24021802203ec05c88bf0166002c1a180210e82094c34184b50f0e1cb417987191306096c1f383d10ece02b407985630f921a9434f86110cd209dc409877d0936209c0c2866281e7002c16a80f102e60d8c107816c8173002c1a180b30042031405c80f3114a0abc2768183893604962a188270cc503ce00583430166008406280b904921474276887308e6150c02640c5836a13b40d640b9804203ec059834300162294129807d087a14ac24d820280fb094c00582e7055e13b424d81b5118609fc113800503a5019600883a905ba03c40cb899b06c60ebc224402181f602cc1a1800b00220c9c26d802100ca22fc4528253011a017442f80b9087610e44d58399070614ac13e81e1075a01f407840b98166004407d8065114a094c45f8021095e136c1a182a10172017419281a504fe060c0e8851b03be26544cd807d0892051c033406586860c9c26b84db018a147428d8065114a00c6005808d00620e9c42f406581660d0c1e4800b00222294341817100ca0e9c42f81250f22011c078c2df05ba019a032c171089200740a38064818b02cc26b84db064e0d0c1e4800b00222294129868302e214ac1b1843905a200c40b9812301ee050c032c06705ba011e3c3877d0e322554335877a80630234233885e804300443a080f10a3a0c9c07d80b30686002c008802102d605c442f88bf018a240a010c00501f602cc173806503a600c4023802103c6050c46a403181f60c9c0598343001600440184065864e03ec0598343001600440328227004200c645f808d036613c442f40218006011c0f1802101fa03cc1d0803081e3001407d80b3114a094c2958581087a03c40e9427f8a5607b41b1804a82f30e7c1d4411f82e20b6c40682d906c60e8c22440d78686002c157808d10be0c9c1e2884f058a21cc02e817902ea035c08f417982e2203417182d706c601f4234844901de09f208fc171029205d2059c0110e820044382800b07de0d0c0b8811f04fe0a3c38c8321011a04e41e1842f0646217c0bc80b3028a2604018413982e20d0c00581390646217c1d380c3126904e600580110f0e0a9439b856902e21c1425a83c907ce1d9c2a3857f0d321e7c09c84490a3e0d8c17388170276032c03382dd0392237208fc17100221cb408f880d06c60fd422483f787421dc21fac11f05b60b641d1c3c30ab60eaa08fc171001600443c3834307921a0c0ba824d0a3e035c08f83c307460c8c2b1879b0ef9047e2248149074e047c1e2885e87df00441f7870505261cb407dc55b01f50fbe00886dc85af203416b82e306c60c3429543e1802202343a0420389da0aba03ac4d307b6015c17c85b680730b0c2b786070c1e18342d087970f6a0a74134824b03e2040c080810504aa1184269820312de0f8401c807487db096c13b43eb833a02b43ef881887c316fc3df88a110f90f7e1bf867485770dfc150838c80e713d434c86a10ce21ee4320878d103a01cc36042ad923a20a41564113822610020b9c11305750176089805c80b3044c02c4127824e05ca1e8c3eb02e504960928172817702ec0b94123824605ca1e3c3fd02e502c60588172876f0fec0b9411f823e05ca085c10b02e50436086817285c3161417043ad8b0a15721a7c585069d0c362c2830c8757161420e43a98b261e221d1c4170f110b7e16f878885bb0b743c442d585aa1e2216dc2db0f110e7e2818788832f155c3c44097872a025a0b2c28f032d053e1478164825b053c096439b8ace0eda1c4c5710bd90df62478504813b02b404e437b833a21e21bac5470a750dc62a3898c8433153c10c4361852225d21a0c5490f2904ee09d896c867b0a4c4c4433b8a9e2492199c549113109d614a8274865b151c1e840a7872a029a195c2490f4d0ca600884e6819309b40644323802224ca190c1bf04b1006e2a8801a863b13742594217842e1a2a18bc3e506650c3e36680110d910bb636e80110db50ac63a880110e9908ce13182c30d3e188c15782b112aa1ed40b983e504650b162ac8788805300a401588410d750ae6019821085530cac196846085330284169427581422462135c7190e5a1c4c3ca425784c6014c3fa867881a7200412b80d284c30f9c1c44259855e1d0211fc3c912a908664dc876084131e7c4c241f787da1e820f9c20d0412015c21341dd892e004424a407781aa01da0bfc3ef02e5004e12d801306cd05f6207850f078d03a604880a1054204da012c29b053a07dc082802481bf09ac3d440db833a1e6441c407b802201ec30380db015a05cc3a08219055208fa06ec40f1291036e303801100161e1c1b387370ee2036c36e833b054e1d0206dc40f0022002c3c385450742191c06d87950e5901ee00882fd00161e1c36687510f3e037436e80df07920fac1e18173015a01ec07487890e820a9c39b845907221dc432380cb01b60d9439640e98022155c3b8407b815a1514268819d00f60bb4306837d0f2e148a06fc01101ba1b7406f8737114a05c40748131855205ca074c01100161e1c074840f0ee103a6222839102620a9a06fc0110e820974008800b0f0e151406f876b04e602b41a840df8022) (q (ReplayFast.packedGroup 6 0x11340368487002a05d400e801101261d9c18782b1114a134400486cf054a1cdc13182c304660e24334845d05ea0be446087710b42097c34c823e812701b40ba80570ac6025c26880a301070f8400e406d914a004436e801d0012004403680b30ecd01b600e808d00ae05d404b84d107c625844aa403980da1ed2004c613012e05d402b859700721f5c35285e50d321ee42d0854500120bb41ee815300220c3c15888a5003a1b3c06b82a50e6e0b0c049833100a609a408e809f0b4a113404187d081af05d404b805700720024176856309a2028a02bc8a5003a00c615981d28013002400d878280130044367803900ae074c0ba8597012e15141ee85630af61a7c33486a50c021a642d084d1114a007418782b1001206540ee869708c220fc125853702ea00c404b40098072015c0e981750b2e025c2a283dd0ac615ec34c87b9114a00740ba8597012e134400880d70ece030c1528737029a1dc4203839d001221fc13e40d782ea165c476809680af2294159801c8073007404688a4805f13ec2f3401d817a00e438c80db003a07543c181750ac6025c268854d061e0ac445287230f3600bc33783dd07c61cdc308876704ea214c36e818302e20e9c06b404782da223a00ec09701b600e4367821d0f0615d445281bd012e1c640ba856304b6015c3b382530aea00740ba857507ba011a02bc4d1015a1f243d1886c807302f401c402f812e06742a6874b00ae00bc3374057813202ac12e81750ade025c0ce874b0cca19bc2d081870c0204542d1869703e219e416385b080731c640e98175114a03f4155873704ba15bc04b8783089a1d9c00580db0a9a0c3c15886cf11b20b0c01c82ed117e028409081530cb6181c30785a1107a16d43da8053053a07d408e810507b60d2c31a403982ea1b3c16187830e32097404b844d0016036c0ce854d061e0ac4243803907da0244055805709a612fc46086230cd2118c17a81b30715015e0ba856f012e11341c482790cca19a42d0829d1182045c17c805681fb074c05e80970f06002c38c819701b71c6445280bd0c261b3c46c82d303a6078c0b582030ece036c15088bf074e0dfc0b6838d11ee03f206dc0db012d080e0ba88a50e320b4c0e98563012e134405e86cf04b604c439b809705fa1c640ce854d02ea11340238487120a0dcc2f541e38e320b4c0e981751352025a0f0c1050b55077e0e4844d04b6124c0cc854d106a2174303860d0ce21e5c3fc85091241074e3c380110f09020604083c083a3098c15f8968837b1c64367878711b222fc06d4197833a15341eb83eb0a82065a0d9c39d0ee106b600d870480af015c1aa8334822b082c08a829e834b141c04b807b0f0e0d6c2a2882a81771fac47140b1817602c43214197872617220c1c72d00221caa0bcc2b71149028e2a280a307c60e5417e863882eb1dd4032416d87e206f2078c60f0c1a19443cb80f082731f2434f864d0cd20dc2092c2a102d60e9c1bf82bb08961bc419b88f681f70d4445240f1812e152c0ee82fd0bd21d7a06ec22700cd035e4c382cf02e900761d3801c818b0f8c1ca87cc814f0fa40b880dc812f100c3be407586aa01d203dc78309221df2034c01b0f0d0176002852480630b0c1df830304890076341817305a20d8c00e400f85860912003c17300ba0b441b1816c800b00443a080050e32003c008800706461df419482a5011a1cdc03482e50061001600580110f0e001c191877d0a8a0ca400284b50792067424385ae801f002c008800706460ca41e48741001e011a032c1970ee1001e00883e70ece001400384e30efa229403d8021855e1c62003c32700160d0c27688a50022002c3c38005096a0f2419183c307ce0f443b380970e32008400782c500ca1cb40038138812f151c056807d0f1e1a7c2bf87710ac6065a03ec7950d9d01a600580110f0e15a43a88005096a0f242838545089a121c3cd857f0e0a236434c8253000e1cb43cf82e705da098c15e80f1002a01a2018c43302f2266a007c011001e001c046803107860f9c06b81390e5900c6007800703ae0f240058096800f0abc1a1800b04a6023403e885f0062135c003407d80160c9c42780c50305003e0028343096a0f24008850700fa26741f3800f0ac61b3419182ed0efa0bcc46c83290a8a113424384a50e5a0a942bf87370d321a7c16182630f3e1684334828704d20e6c22e80cd04a9025e00887870022158c191877d0f360ca203ec021096a0f2400580110a0e02e407d84e300fa04943c387510d9a0c8c176870507a2028c05387710c2a17542fb80970ab61cb2092c253093606d44bd843f04fd01f607d84d70906123c010834300221c1446c8253061601f207dc01101f6121c3be40fb817212d41e4800b00221e1c3be8563110102e6283839505d902ce1d38466801f002c0088786800f0f9c1d380c3000e003c006866c814f192c34d8374804300443a0801101f61cb41a184ad05e60f9c4ce83d10786002c01084ed0a3214541e480a70dba04e40628124814f004415287370ee2065c25a800b00221e1c2b480a30a8e15fc34f864d0d4a179434c85a10d9a1d4416180a704ad00860088258800b008428a85190166002c1a184ad017203140f2822901f6004417983e703a60014190866309d903ce114830c8173008428b8519095a145407d80b30686) (ReplayFast.packedGroup 6 0x17c15b801d02ea0a3c000809703321f040e986df0142077a02fc8a500120adc04b80bd090a05d40008599089a0074004806d00be024c2b1889f098601ca036c0bd003a01ec35f405580261c6400488a50102096c04b854d02ea007400080090ac6165c44f86990d4a1e7c2d087b90c220d84049806d0dba015439b82c3112a1ed4302814d053a12a43b884070206028c1ce86470156032c10b817b051902be00481bf0e2a1c7c12d80970a9a05d417782e90eaa253433288d2813f236c4ad86a503420854308815881271b3400d86b280d71cb400d86d480bf01a436f4001800200564ce88a50012005402f82b70d7d017e0048015037e1c540ba88a5012e158c05e84c306a202b41f18138802b2294004808100120c8438c86cd0ea2025c0ba8563002a1b3c12d801d015a0f8c17e844d090e116c373836906d6063c0d0805f097a068a02fc9610f91015600482a71149007600480fa802b00241908719114a025c2a5873b054e1cdc1a880ad07c603c44284013914a00241574001914a00241a88001003605c41d380130012020400e8783049a024c04b80130012000400d8081074e0abc38c8171003a060c3d286070b421e7c12d891502ea158c2a687510e76077400a8055079216bc25e82a70e6e0b0c06f8761027e05ec0124055812e1e9430387b90b421e7c12d81750ac600242228407054e1cdc16180df0ec204fc2c7817b0952009200ac4cf002900760ba8009055e006c39d8731012d00060048021000200241a84001812e004c0cc81dd02ea00042b1854500120074158830f05da0a54050804504de181c307860d0b4216d42d9879712f2076410a82a70e6e01541f283d3089a09e40e288f9097a267c18f86850ac90156160805f02a201aa00ec0970026066400081d502ea130c2ca88110a7e1e9433d82950d9500060048081080a0024040801100aa15541d280010039015615b8784800326f4050801303ba0a5404b854d001205d402a883504b6181c30686110f3e16843cb8029013e1cdc390800080ab0adc3974001812e06642a684b702ea15bc14a800905860d943b087b5027e03340e18001004a1314181832f055201542e0404785120a2c13381c68027004c37c8013035a011a051c85102060dea023c0130da6002415b8707008e1c1447d82af074a1c5437b807b003b0a840b5801d089501ee04b854d02ea0d843d184708027004c00d8741008e141c009801b00f60e9c0048175012e04944a782b70c6e1d4436686cf0f0e1c6412d85450ac6165423886990d3e16843dc8669013e1cdc16187b510ce15e42b58103020a0dec20f801508be02ac43d409f80120a9a009c0090026229415b86bf0f0d004e023800902ea025c2618595114a23ec1578719002622fc15386bd069a180c24284f511b6256c34c86a1005608542d087b90c8204bc11e401391f6002402381750b2a025c23886990d4a184415387190f3e00a43dc85a102ea025c2a28009069a1cdc390827300261b540508350808f011c10e40938d06203408f8824808f02f43a08613017a024c3b883a702e205b4004824905ce0a9c47d817501fe0ca41798047013e191c48380d905c1027e0048175028e10c4170822b0481024e0048093017a1b3c46c82af061e0ac438c86dd0e260dbc04b8487089a096c0ba85630a8a00241a882a70106028439b86070c1a0ccc161879f0b421e5c057859d053a23e406681cb03c1024e30980bd00161e1a041c97506a1020615b878680af00240bc401d870e0cdc4474009812e00240ba801d0372015a00ec175114a002404b808100ae15142b18595089a121400e86710f721ccc34486c1103a086c09a82a50e6e05544ad8213031a08e40e74057914a020402b8553044902060ba809700121c640ce87310e32015c4528009012e006c4de808105a60aac050871b0e6d020635f805680eb0a44036c01b1379015e041800902ea025c0dc800902ea020c2ca8563012e1514283807b0d9a1d4445284c70d9e015c04682a50ffe1cdc34c869f0586098c2d087b90cd215e414d82690ad604bc44a8103020a0d1c12a882d0402244202bc07501061c1436788d9001205d42ca809700da141c03d88a5098e1c6402b819d04b60e9c408886d012224e4378407581061b3c00481750b2a158c04b85450aea141c03d86cd0ea22294263835b01021c6404682ad054a069434c86a111061cdc11c85a100ea13cc131800e810300241ad81750b2a158c04b8545098e06741c2825b0ffe2044416853d089e114434c869f10da08c411c87b90cd2239c23082f906021aa42f1859f079a0202041c06d0f0e0024283807b0d9a1d440ba88a5012e131c36788d905661c64041854d033a096c1f98079012622fc138860d0f2e118417a825f0ee1024e1f988a504b6141c0b883a70556112c2228737080e024c13b80910851024e161856f0c0e18342d087b90bfe014c0a6858f0a160832041c00906b605d404b88f50e3101b63b380830d9a1d4403686ce81071e1c45282b3114a1b3c4a087670012025c38c819d0836096c05a866e80db05d42b18009012e16542ec86990f721514226815512b61b04223818d033e08e415a4057801205d42ca80970e3222fc0af401d812e00240ba8545098e1a6445740098012184a00ac54507ca0be44be857e8013020c04b80570a8a))) (q (q (ReplayFast.packedGroup 6 0x1cb412d88bf0dba1d44366800106a200cc3b3891301721a34303860f0c1a1e7c2d086510bfe0cb4098873705860d9401786ed053a09a4066810702220d142ef804f00de066c26a820c8067184c02b80330ee102de4c189510d4a1844135409d82b623aa04dc56306c2181c3c7879f0f721a7c40e813300e1023e126805f00ae03fc1a888fb029a06bc09e836303ca016415c407380e6059c02581e7061901c645a88ad123e169a036c31508fd015627a8563099603b445783530d32110c3dc8820808305443ae40078016015c003403985420f7a019c3990542111405b840f01260482017c7190d9e096c46c88bf0dba1d4436681030c12210c30380cd008200ec3cf81d112d2168c141818b0d39007e3f6865f0be1000603280331286007c38c80010ee2156c3a88393056e009c32586210a6617841ad859909ea1b34396825b00f202b41eb827701360ddc1bc883b0ffa066c0c582f70a7a1f0c01c85a30f26102c2ee84bb005e0424102811a804f122c2cc862d0cbe19fc3558026800300cc38c801f11b20aac39b80790e5a000438289150329009e27a840906b622ac013851109ee133425d8239114e1efc35481290855007e01989430f0e1c642b18597003e13d4245835b01da236439685970ac60d442b688bb113d007e01987870e32250c00f87710ab60f542cb88610d4a18441c9878300aa1a7c326868f0d46198434c87b90ce216842b187510d9a1cb4429870500ae094c03680ad0c4e23fc417890b030a066c0c5853d05ee07943c981c109f61204188847a80db096c071812b00e204c439b82c304d20a7404e8345033609da00fc0330f0e1c644a1806d0ee2156c3a886cd06de007c39681490e0901b63c1803307261e1c1ea85970e32015636e80c90f99007e309805704a6053407e805f03ca007c15c404386ba055a019c8d9006601b438c80550d9a1d44396870504b6245403c82ab056e1cdc0c882c3128e185430c85330c4216cc48c880f0156010c33c4055800213d42cc86cd0ea21d9c396848b06b60adc12d8771031e0aac39b82c30ade23ac37e86b10d5e133425d861f0c82003c11c85108003184c02b80550002094c296833903d501b6019806d0e321b74382807903f60ada036c8bf0066023c38c86cd0ea21b743b3872d072e02840a9806d09ea16641ad848b056e02942978531016a18cc28884f7099a12ec11c82070d52223413740b58cfa1a1c33887b90b7211ec2c482830fe10296245835b0b3213d412d815301420e5c3ca86091086181c307860d019e01043dc86610c8210241ac863309ee05ba036c397006a184c02b80550002094c0bc83f9055601b429687370702038416180610ba60d3c0658926812b25fc455408f80f200ce019808f01c6025436687510f0e1c6439687051306227c0e48164812b023c01987870e321cb43828351051e096c2cb81910c1624b43b8408f8066023c45f87870dba029438c408f8f0e1b7438c872d0e0a260c02287ab06a100ce3b38719129604b401984f50b321e1c3968563113e0d6c245869901da1ee42b686c0806704b404a87190c26015c12987870e5a165c44f86990f7200cc0b9873700be053409c860503d6254a019c771073a00cc092808f01aa19143d68647078a0d3a019c61304a6015c0b381ed03ca012401982d1016a045c08983c5054502d61ce82f1070e07e405a80d900cd04b638c894b025a0d4409887370f0e084c396412d812a1c64309805704a61e1c396859702621cdc09683c9076e05fc1b681eb027e1a6429387b9132d04b61ef83ac81db132c4414095917e1c6404a87870dba02960508160812b22fc38c894b01da0d443c3872d01121b743a886cd058602941ec8095020502962cb83310fce22da04ac095014a0b0c2cb856307b2043c4b586990d4a17742d0812d0eb506560e4821880db015403641878a8e1b3c15282130e6d040e36e88d904d5034613181c90ad2151c1ee859710c20b0c34c86a50f3e16843dc81870ae6180446e87b1053a225408180d10b96173c2e8859f0b8613540c9869682c3227c352861106821cb20adc6a706cd05261ea81c901c6165c2b181650af500fe14981c90d321a943cf85b9007e011a088c5db02b501de03b87ba800f094c09e8683023e001a06cc6b702c2036420c81110291063e1e383de831b0e640be405780ae184a0bdc1910d2500063d0800082f307dc0004175863a00020b6c973000105a60b4800082cf1924000415f82ce000209ec13d0001056618d800082ab16ec000414d8362000209fc323000104e62758000825f1f14000412592620002090c9290001047e4138000823b21cc00041179126000208ac97b000103fe195800081fb108400040fb88de0002078c89b00010306060800081bf06ac00040db8cc6000206bc803000102d618280008167230c00040af83520002051c8d10001027e19f8000812f13740004093834e0002040c1b7000101ee0dd800080ef13a40004073860e0002036c46d000101ae23b800080bf138c00040578936000202ac4df0001007624e8000802b06d4000401387921f52004c39d00ed000600488a5056e00043a882b111f602ba000c8fb002a05d4000809700261c6402a806b0306237c2cc80570e5e14fc04b854d003a00040ba889f013e221202ac0130e32229400480550036) (ReplayFast.packedGroup 6 0x1e2cb800d000a0f7400380118002075c00a8057023a036c0618154801b165c00283dd001a001e00580070bf1003600280bd0c26002c0eb818305da1d4436681530fa60f742cb8563000200d400a82a500ae02cc0e087370ee20b0c32e8407001a2374065838f02b20ec2006c1530b2e158c1ee82c30cba098c30a861b0c2e188433086ad0f6a22541a485f080170abc0004005811a000600080050ee9001e26580f8800b001400d8000800b26f4000855500021c54002807511e10016009800700021c54005800509ea003400880790ea60a6400e86ff0dee1ad437d83950676096c303860f0c1a1e7c2d085d700820aac35e82c312d2014c0cd803b0d29007600085530e4e001c27a801300020014005800d0022154c09783910e2a01e414c8169030a09bc303860f0bae0104245867105d61e7c014860d0bfe01dc00e80fb012e12d404080e50c520aac1d986bd00461cd40f9804b1011004e00380010e2a002c00284f5001a004403c875300ee0e941f989a1025e025c0c0818d0e01004624580010e2a004414a817b032217d42fb86710a66155414a872f0ee61ecc41980a901d21da2008c0010e0e1de4097400d8016001c24584f50002001438a85750ac615242ca84cb12a203b44ac86990d4a0d7c11682310ce21ee4308881d0d820af409a800d06c207fc14b82cd005a00ac23f400d82d60b9a005c9bd00020adc35f8001000a003438a800b0aaa1ca2006c14d02d1002e003859500021c540058351000a0adc3f080c50e8a00cc392400b937a000400283a506a204bc2aa82b7000e1c5435f87290aa61c9c2a487470065001e05e8000800b00042aa80010e2a00442a987270ede13d42cc8005000e0d6c24586d70e8e1b0c1cb88df01420294013852f0a6214cc05a809504dd001e00280010022154c3b785990e2a1b5c3a386c3072e237c01385330d36001c03c8772800f15240874005800200442a9876f0b321c541a8835b0dae0e5c46f801f056e1dca000c06511b2000400687190e5a001c27a848b0016053c000800d02e21cb438c8005000e002c009878700ee141c38282ab07ee008c1108771055601dc0b880a705e6058c12182e10456088c0ba402384a226b400cc06300c20b82009c719091613d407186cd0ac6260c2ca8951099603b434c869f11120d7c1ab86710f72193411886c10b0e0b2c0ae85c30cb2004c3b38625015a0ed4140806c80271b342ca856312a21a643dc86c110ea0b2c27a85870d4a179434f825b0ea20e9c02a83c907e20f9c17984a5106e0eec1de863d0232115405588c4801713d4002872d01c61d4436682b70f0e252c2b18595001624540e481e911221aac165858702ca01c2005c2b70f0e16544a5825b00161d9c1f188610d321ee415388eb0e6d002e382814d048e0adc3c385950ac613d43a883a7054e1cdc16186050d621aac30e861f0d361ed445688af0026247c0f784b5018203c41088177015e009402c81cd0d8e268a003c0010e320034002872d04b605c407187510d9a1e0c00587871296158c00c80070e0a11e448a81c90b16214c3d58235045e181c307878f006e00f43cf85b50d3e1dc402388150742032c16580f50b6205742d680910b9a0c5c03f8085010e046412783d308a618ea00cc0050f06002c3c3894b0e5a1d44366808f0e0a24541e5856304b6251c16186150a6618841a0886b11de1ed414e80ab0132195c0c48217020204141848264800b1cb403c8787129600141a882130111001600c81710f060d44011870500ae094c341811f027a02ec026804900b60014058812301de024c22281e5028e0372002c2530d0602ec024813d026205c401781250072049c00283d100ba05b4179850108720b840a180f6807305040868067027e08ac3e3402f80d60794002813f044e049c08582e0804701e44a5872d10a6181c3cf8131122a251c39b401980f2252c3c38171074e00e41bf82a104c2030400c85950916008a00cc1710f06111422583ab06c6051c0a285c70475003646c86dd0e32000401a872d117e00343c3800b056e01e414c878305561cdc00c87dd07e62684051818d0ee10066161856f091613d412d87510d9a01f432d86070c1e1e3c3b880cb019e03342d087b90c6212ac14e82690b1e041420383090b4e0e3c32b835707220bec2d1400d8dba00343828045130622fc39687190f560a9c04187370412181a006c9830e321cb412d88bf0dba1d440008035001a052c0b58361014200cc303860f0c261e7c33885d70ee200bc02780510ece02e400c884b01d6235c30480410a7a0c641898969050611f2028c39900a20e3a027c40f086e04fc0b6402f800a10f40b6400d930622fc39686dd0e321d44000800d0b2a00cc0178913013a02dc1e540338b2a026a017c48b0ee20a842ca8399004701541a8400d9306158c2ba87190e5a096c45f86dd0ea2184c01783610142181c307878f0f3e175c328869f0ee200343b380b900321f2419680e500820bd417f82f701fa25a426082c901cd0036309800100ae00cc0b9800107320034168836302da0014225400d80020e64129813d006a003400283e700ba05b4179843109620e3c3db82a2801b0e6409b844b088a008c063836302fa105404581fd001900ce309825300ae053402f80fd01fe1f1c1b18072805f184c4c185630e32)) (q (ReplayFast.packedGroup 4 0x9b400381c9137a0084149823703b617d43cf89850a6d00261598000800f000415980030002075c04f8786800b000c01880008007000c478872c8007000c0028001064200041dc87ee800b000c0ea80070002001400d8171054a1e0c004807b04f6037c069868300320fdc4df4009800e001400d83f70002001400385430006006c0ea8783001202fc06d893f054a148434188cf02760b82004c27d00010016001800103060bb400582a50019000e0008003003600440eb80150a8609640c387668007001400385630002000c2ca81d7002a0a940b487370e5a1b343a8826311d6122c35886ab0d5e187c34d86410f6a247c15784cb03ea144c0074003800e000430981d7002a015c0b380b304a60454079827f0006005c0af40078b2e001c247800507ba002c10f8007000a004c158830f0306006c00580e303aa00041528737001203443b340098ee20004061839d0a86035c00480de8027001c2478597000a0f74009835b08d6002a009c00507ba001c2cb800b05620c3c0c182ed03920a4c1cb8013067a076c1be8193040e00fc2be4013872e0a4c1ee848f0b2e158c2fa85f70bf619c43dc869b0bae198409588450f6613ec27e83dd0b2e054c43880430eee0f3c3df400d8526072439b89850586185430c82850c4216cc3da820103b5) (ReplayFast.packedGroup 1 0x45280010aaa1dc42ad800180021dd403280018006000400480688003000c000800505661cba002c0050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h43 h51 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1077,Z2379,Z3534⟩,⟨(R u1 Z392 1),Z1346,(R (R u51 Z2620 51) u59 59),Z3828⟩,⟨Z602,(R u36 Z1728 36),Z2836,(R Z3991 u43 43)⟩,⟨(R u65 Z849 65),Z2154,(R Z3184 u30 30),Z4157⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1167 71),Z2435,Z3591⟩,⟨Z452,(R u94 Z1476 94),(R (R Z2696 u100 100) u115 115),Z3877⟩,⟨Z696,(R u101 Z1891 101),Z2904,Z4037⟩,⟨Z884,Z2256,Z3321,Z884⟩⟩,⟨⟨(R u36 Z159 36),Z1212,(R Z2482 u128 128),Z3679⟩,⟨Z481,Z1565,Z2762,Z3920⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),(R u57 Z2928 57),(R (R Z4076 u32 32) u60 60)⟩,⟨Z917,Z2299,Z3385,Z917⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),Z2564,Z3762⟩,⟨Z545,Z1605,Z2791,Z3960⟩,⟨Z790,Z2051,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4127 u60 60)⟩,⟨Z1012,Z2347,Z3452,Z1012⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1098 u30 30),Z2385,Z3564⟩,⟨(R u65 Z415 65),(R Z1365 u59 59),(R u51 Z2651 51),Z3833⟩,⟨(R Z625 u5 5),(R Z1760 u100 100),Z2863,Z3998⟩,⟨Z866,(R (R Z2166 u105 105) u122 122),(R Z3233 u59 59),(R Z4166 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),Z2458,Z3613⟩,⟨Z456,(R u94 Z1529 94),(R u37 Z2716 37),Z3881⟩,⟨(R u7 Z713 7),(R u101 (R Z1904 u69 69) 101),(R Z2909 u128 128),Z4044⟩,⟨Z897,Z2265,Z3325,Z897⟩⟩,⟨⟨Z184,Z1221,(R Z2486 u128 128),Z3707⟩,⟨Z491,Z1571,Z2767,Z3931⟩,⟨Z754,(R u37 (R u7 Z1974 7) 37),(R u57 Z2953 57),(R Z4088 u43 43)⟩,⟨(R u51 Z926 51),Z2329,Z3397,(R u51 Z926 51)⟩⟩,⟨⟨Z334,(R u57 Z1253 57),Z2580,Z3778⟩,⟨Z571,(R u37 (R u1 Z1666 1) 37),Z2796,(R Z3972 u43 43)⟩,⟨Z798,(R u57 Z2070 57),(R u57 Z3112 57),Z4138⟩,⟨(R Z1020 u92 92),Z2358,Z3469,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1125,Z2411,Z3570⟩,⟨Z440,Z1397,(R u36 Z2659 36),Z3854⟩,⟨Z641,(R u36 Z1821 36),Z2884,Z4016⟩,⟨Z875,Z2223,Z3257,Z875⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1186,Z2463,Z3658⟩,⟨Z467,(R u94 Z1538 94),(R u101 Z2742 101),Z3886⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),(R u57 Z2916 57),(R Z4050 u32 32)⟩,⟨Z903,(R Z2275 u100 100),Z3334,Z903⟩⟩,⟨⟨Z261,Z1225,(R u57 Z2497 57),Z3713⟩,⟨(R Z515 u43 43),Z1581,Z2771,Z3935⟩,⟨Z769,(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3026 121) 123),(R Z4097 u60 60)⟩,⟨Z944,Z2335,Z3430,Z944⟩⟩,⟨⟨(R u7 Z343 7),(R Z1310 u30 30),(R Z2590 u113 113),Z3784⟩,⟨Z590,(R u101 (R u65 Z1692 65) 101),(R u51 Z2807 51),Z3978⟩,⟨Z803,Z2119,(R u57 Z3123 57),(R (R Z4144 u43 43) u60 60)⟩,⟨Z1025,Z2366,Z3500,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1146 7),Z2421,Z3577⟩,⟨Z446,Z1461,Z2684,Z3873⟩,⟨(R Z675 u30 30),(R u36 Z1834 36),Z2889,(R Z4031 u60 60)⟩,⟨Z879,Z2250,Z3272,Z879⟩⟩,⟨⟨(R u36 Z154 36),Z1198,Z2472,Z3668⟩,⟨Z476,(R u94 Z1542 94),Z2755,Z3903⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),(R u57 Z2924 57),(R (R Z4071 u32 32) u43 43)⟩,⟨Z909,(R u37 Z2285 37),Z3339,Z909⟩⟩,⟨⟨(R Z295 u69 69),Z1231,Z2548,Z3754⟩,⟨Z526,Z1585,Z2781,Z3954⟩,⟨(R Z779 u32 32),Z2025,(R u123 (R u121 Z3038 121) 123),(R Z4117 u43 43)⟩,⟨Z994,Z2343,Z3439,Z994⟩⟩,⟨⟨(R u71 Z366 71),(R Z1314 u30 30),(R (R u51 Z2615 51) u59 59),Z3809⟩,⟨(R Z596 u92 92),(R u36 Z1724 36),Z2815,(R Z3984 u32 32)⟩,⟨(R u1 Z814 1),Z2140,(R Z3180 u30 30),Z4151⟩,⟨Z1060,Z2372,Z3512,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1080,Z2380,Z3545⟩,⟨(R u1 Z396 1),Z1358,Z2647,Z3829⟩,⟨Z605,Z1731,Z2841,Z3993⟩,⟨(R (R Z859 u89 89) u113 113),Z2156,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4162 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1169 71),Z2436,Z3593⟩,⟨Z453,(R (R Z1499 u89 89) u125 125),(R (R Z2697 u100 100) u115 115),Z3878⟩,⟨(R u94 Z697 94),(R u101 Z1892 101),(R Z2906 u128 128),Z4040⟩,⟨Z887,Z2259,Z3322,Z887⟩⟩,⟨⟨(R u36 Z160 36),Z1213,Z2483,Z3701⟩,⟨Z482,Z1566,Z2764,(R Z3923 u43 43)⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),(R (R u57 Z2929 57) u59 59),(R Z4077 u32 32)⟩,⟨Z919,(R u101 Z2304 101),Z3386,Z919⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),Z2565,Z3763⟩,⟨Z546,(R u94 Z1634 94),Z2792,Z3963⟩,⟨Z794,Z2057,(R u57 Z3106 57),(R Z4132 u43 43)⟩,⟨(R Z1017 u92 92),Z2348,Z3456,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1101 u30 30),Z2392,Z3566⟩,⟨(R u65 Z418 65),(R Z1366 u59 59),(R u51 (R u36 Z2653 36) 51),Z3835⟩,⟨Z629,(R Z1761 u100 100),Z2868,(R Z4009 u43 43)⟩,⟨Z869,(R (R Z2167 u105 105) u122 122),(R Z3234 u59 59),Z4167⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),Z2460,Z3620⟩,⟨Z457,(R u94 Z1530 94),Z2722,Z3882⟩,⟨(R u7 Z714 7),(R u37 Z1906 37),(R Z2910 u128 128),Z4046⟩,⟨Z899,Z2268,Z3327,Z899⟩⟩,⟨⟨(R Z189 u100 100),Z1222,(R Z2487 u128 128),Z3708⟩,⟨Z493,Z1572,Z2768,Z3932⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),(R u57 Z2954 57),Z4092⟩,⟨(R u51 Z932 51),Z2330,Z3424,(R u51 Z932 51)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1254 57),Z2583,Z3780⟩,⟨Z572,(R u37 (R u1 Z1672 1) 37),Z2798,Z3974⟩,⟨Z800,(R u57 Z2074 57),(R u57 Z3116 57),(R Z4140 u43 43)⟩,⟨(R Z1021 u92 92),Z2359,Z3472,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1129,Z2414,Z3572⟩,⟨Z441,Z1402,Z2660,Z3861⟩,⟨Z652,(R u36 Z1822 36),Z2885,Z4017⟩,⟨Z876,(R u36 Z2234 36),(R (R Z3261 u125 125) u128 128),Z876⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1189,Z2465,Z3663⟩,⟨Z469,(R u94 Z1539 94),(R (R Z2748 u113 113) u125 125),Z3895⟩,⟨(R u7 Z723 7),(R u37 Z1915 37),(R u57 Z2917 57),Z4051⟩,⟨Z904,Z2276,Z3335,Z904⟩⟩,⟨⟨Z264,Z1226,(R u57 (R u51 Z2499 51) 57),Z3715⟩,⟨Z520,Z1582,Z2772,Z3940⟩,⟨Z771,Z2011,(R u123 (R u121 Z3028 121) 123),(R Z4098 u60 60)⟩,⟨(R Z969 u115 115),Z2339,Z3432,(R Z969 u115 115)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1311 u30 30),(R (R Z2591 u113 113) u122 122),Z3789⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1698 65) 101),Z2808,Z3979⟩,⟨Z804,Z2124,(R u57 Z3124 57),(R Z4145 u43 43)⟩,⟨Z1028,Z2367,Z3501,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1149 7),Z2432,Z3578⟩,⟨Z447,(R Z1469 u30 30),Z2686,Z3874⟩,⟨(R Z677 u30 30),(R u36 Z1843 36),Z2897,Z4033⟩,⟨Z881,Z2252,Z3278,Z881⟩⟩,⟨⟨(R u36 Z156 36),Z1201,Z2474,Z3670⟩,⟨Z477,(R u94 Z1551 94),Z2757,Z3905⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R u57 Z2925 57),(R Z4072 u32 32)⟩,⟨Z910,(R u37 Z2287 37),Z3341,Z910⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1239 57),Z2560,Z3756⟩,⟨Z529,Z1586,Z2783,Z3956⟩,⟨(R Z782 u32 32),(R u36 Z2028 36),(R u123 (R u121 Z3041 121) 123),Z4121⟩,⟨Z995,Z2344,Z3441,Z995⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1331 94),(R (R u51 Z2616 51) u59 59),Z3823⟩,⟨(R Z597 u92 92),(R u36 Z1725 36),(R u51 Z2817 51),Z3985⟩,⟨(R u1 Z823 1),Z2141,(R Z3181 u30 30),Z4154⟩,⟨Z1062,Z2373,Z3514,Z1062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1082,Z2381,Z3550⟩,⟨(R u1 Z398 1),(R Z1363 u59 59),(R u51 Z2648 51),Z3830⟩,⟨Z609,Z1755,(R Z2858 u115 115),(R Z3996 u60 60)⟩,⟨Z864,Z2158,Z3211,Z4163⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1171 71),Z2437,Z3596⟩,⟨Z454,(R u94 Z1527 94),Z2700,Z3879⟩,⟨(R u94 Z698 94),(R u101 Z1899 101),(R Z2907 u128 128),Z4041⟩,⟨Z892,Z2261,Z3323,Z892⟩⟩,⟨⟨(R u36 Z161 36),Z1217,(R Z2484 u128 128),Z3703⟩,⟨Z486,Z1568,Z2765,(R Z3924 u43 43)⟩,⟨(R u71 Z749 71),(R u101 Z1940 101),(R u57 Z2951 57),Z4085⟩,⟨(R u51 Z921 51),(R u101 Z2311 101),Z3388,(R u51 Z921 51)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1250 57),Z2566,Z3775⟩,⟨Z569,(R u94 Z1635 94),Z2793,Z3964⟩,⟨Z796,(R Z2059 u100 100),(R u57 Z3110 57),Z4134⟩,⟨(R Z1018 u92 92),Z2349,Z3458,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1102 u30 30),(R Z2404 u43 43),Z3568⟩,⟨(R u65 Z424 65),(R Z1367 u59 59),(R u51 Z2654 51),Z3837⟩,⟨Z632,(R (R Z1814 u100 100) u115 115),Z2880,(R Z4014 u60 60)⟩,⟨Z871,(R Z2169 u122 122),(R Z3236 u59 59),Z871⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,Z2461,Z3653⟩,⟨Z459,(R u94 Z1532 94),(R u101 Z2729 101),Z3883⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R Z2911 u128 128),(R Z4047 u60 60)⟩,⟨Z901,(R Z2271 u100 100),Z3328,Z901⟩⟩,⟨⟨(R Z190 u100 100),Z1223,(R u57 (R u51 Z2490 51) 57),Z3710⟩,⟨Z496,(R Z1574 u32 32),Z2769,(R Z3933 u60 60)⟩,⟨Z759,(R u101 (R u71 Z1997 71) 101),(R u57 Z2955 57),Z4095⟩,⟨(R u51 Z935 51),Z2332,Z3425,(R u51 Z935 51)⟩⟩,⟨⟨(R u7 Z339 7),Z1288,(R (R Z2588 u113 113) u122 122),Z3782⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),Z2804,Z3976⟩,⟨Z801,(R Z2086 u43 43),(R u57 Z3117 57),(R Z4141 u43 43)⟩,⟨(R Z1022 u92 92),Z2361,Z3477,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1135 7),Z2415,Z3574⟩,⟨Z443,Z1408,(R u36 Z2663 36),Z3866⟩,⟨Z657,(R u36 Z1823 36),Z2886,(R Z4026 u43 43)⟩,⟨Z877,(R u36 Z2238 36),Z3266,Z877⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1194,Z2466,Z3665⟩,⟨Z470,(R u94 Z1540 94),Z2753,Z3899⟩,⟨(R u7 Z725 7),Z1931,(R u57 Z2918 57),(R Z4057 u43 43)⟩,⟨Z905,(R u37 Z2278 37),Z3337,Z905⟩⟩,⟨⟨Z265,Z1227,(R u57 (R u51 Z2503 51) 57),Z3733⟩,⟨Z523,Z1583,Z2773,Z3943⟩,⟨Z773,(R u36 Z2022 36),(R u123 (R u121 Z3029 121) 123),Z4099⟩,⟨Z970,Z2341,Z3433,Z970⟩⟩,⟨⟨Z360,Z1312,(R (R Z2592 u113 113) u122 122),Z3803⟩,⟨Z594,Z1712,(R u51 Z2811 51),Z3981⟩,⟨Z806,Z2138,Z3158,(R Z4146 u43 43)⟩,⟨Z1032,Z2368,Z3508,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1161 71),Z2433,Z3579⟩,⟨Z450,(R Z1470 u30 30),Z2688,Z3875⟩,⟨(R Z678 u30 30),(R u36 Z1844 36),Z2898,Z4034⟩,⟨Z882,Z2253,Z3317,Z882⟩⟩,⟨⟨(R u36 Z157 36),(R Z1203 u32 32),Z2476,Z3674⟩,⟨Z479,Z1553,Z2758,Z3906⟩,⟨(R u71 Z740 71),(R u101 Z1936 101),(R u57 Z2926 57),(R Z4073 u32 32)⟩,⟨Z911,(R u37 Z2291 37),Z3382,Z911⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1242 57),Z2562,Z3758⟩,⟨Z540,Z1588,Z2784,(R Z3957 u60 60)⟩,⟨(R Z783 u32 32),(R u36 Z2029 36),(R u123 (R Z3050 u115 115) 123),Z4125⟩,⟨Z996,Z2345,Z3445,Z996⟩⟩,⟨⟨Z386,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u51 Z2618 51) u59 59),Z3826⟩,⟨(R Z598 u92 92),(R u36 Z1726 36),(R u51 Z2824 51),Z3986⟩,⟨Z833,Z2142,(R Z3182 u30 30),(R Z4155 u60 60)⟩,⟨Z1064,Z2374,Z3524,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1089,Z2382,Z3563⟩,⟨(R u1 Z402 1),(R Z1364 u59 59),(R u51 (R u36 Z2650 36) 51),Z3832⟩,⟨(R Z621 u5 5),Z1758,Z2859,Z3997⟩,⟨Z865,(R (R Z2164 u105 105) u122 122),(R Z3232 u59 59),(R Z4165 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),Z2456,Z3610⟩,⟨Z455,(R u94 Z1528 94),(R u37 Z2710 37),Z3880⟩,⟨Z700,(R u101 Z1901 101),Z2908,(R Z4042 u43 43)⟩,⟨Z894,Z2262,Z3324,Z894⟩⟩,⟨⟨Z181,Z1219,(R Z2485 u128 128),Z3706⟩,⟨Z487,Z1569,Z2766,Z3928⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z2952 57),(R Z4087 u43 43)⟩,⟨Z922,(R (R Z2325 u105 105) u125 125),Z3390,Z922⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1251 57),Z2567,Z3776⟩,⟨Z570,(R (R Z1657 u92 92) u128 128),Z2795,(R Z3965 u32 32)⟩,⟨Z797,(R Z2060 u100 100),(R u57 Z3111 57),(R Z4137 u60 60)⟩,⟨Z1019,Z2356,Z3467,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z1122 94),Z2409,Z3569⟩,⟨(R (R Z436 u89 89) u105 105),Z1396,(R u51 (R u36 Z2657 36) 51),Z3841⟩,⟨Z637,(R u36 Z1819 36),Z2881,Z4015⟩,⟨Z873,(R Z2218 u105 105),(R Z3237 u59 59),Z873⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1183,Z2462,Z3654⟩,⟨Z460,(R u94 Z1537 94),(R u101 Z2736 101),Z3884⟩,⟨(R u7 Z720 7),(R u37 Z1910 37),(R u57 Z2915 57),Z4048⟩,⟨Z902,(R Z2273 u100 100),Z3333,Z902⟩⟩,⟨⟨Z259,Z1224,(R u57 Z2493 57),Z3712⟩,⟨Z499,Z1580,Z2770,(R Z3934 u60 60)⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),(R u57 Z2956 57),Z4096⟩,⟨Z938,Z2333,Z3427,Z938⟩⟩,⟨⟨(R u7 Z342 7),(R Z1309 u30 30),(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨Z587,(R u37 (R u1 Z1678 1) 37),Z2806,(R Z3977 u60 60)⟩,⟨Z802,Z2117,(R u57 Z3118 57),(R Z4143 u43 43)⟩,⟨Z1023,Z2362,Z3488,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1145 7),Z2418,Z3575⟩,⟨Z444,Z1447,(R u36 Z2666 36),Z3868⟩,⟨Z659,(R u36 Z1833 36),Z2888,Z4028⟩,⟨Z878,(R u36 Z2241 36),Z3267,Z878⟩⟩,⟨⟨Z141,Z1195,Z2470,Z3666⟩,⟨Z473,(R u94 Z1541 94),Z2754,Z3900⟩,⟨Z728,(R u101 Z1932 101),(R u57 Z2923 57),(R Z4062 u60 60)⟩,⟨Z906,(R u37 Z2281 37),Z3338,Z906⟩⟩,⟨⟨Z267,Z1228,Z2541,Z3753⟩,⟨Z525,Z1584,Z2780,(R Z3952 u43 43)⟩,⟨Z776,(R u36 Z2023 36),(R u123 (R u121 Z3037 121) 123),(R Z4116 u43 43)⟩,⟨Z992,Z2342,Z3437,Z992⟩⟩,⟨⟨(R u71 Z365 71),(R Z1313 u30 30),(R Z2593 u122 122),Z3805⟩,⟨(R Z595 u92 92),(R u36 Z1723 36),(R u51 Z2813 51),Z3982⟩,⟨Z811,Z2139,Z3179,(R Z4150 u60 60)⟩,⟨(R Z1046 u5 5),Z2369,Z3509,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1165 71),Z2434,Z3589⟩,⟨Z451,(R Z1472 u30 30),Z2691,Z3876⟩,⟨(R u94 Z688 94),(R u37 (R Z1888 u5 5) 37),Z2901,Z4036⟩,⟨Z883,Z2255,Z3319,Z883⟩⟩,⟨⟨Z158,(R Z1206 u32 32),Z2479,Z3675⟩,⟨Z480,Z1564,Z2760,Z3914⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),(R u57 Z2927 57),(R Z4075 u32 32)⟩,⟨Z913,(R u37 Z2294 37),Z3384,Z913⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1244 57),Z2563,Z3759⟩,⟨Z544,Z1589,Z2790,Z3958⟩,⟨Z787,(R u36 Z2030 36),(R u123 Z3086 123),(R Z4126 u60 60)⟩,⟨Z1006,Z2346,Z3449,Z1006⟩⟩,⟨⟨(R u1 Z389 1),Z1341,(R (R u51 Z2619 51) u59 59),Z3827⟩,⟨Z599,(R u36 Z1727 36),Z2834,Z3990⟩,⟨(R u65 Z840 65),Z2143,(R Z3183 u30 30),Z4156⟩,⟨Z1076,Z2378,Z3531,Z1076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
