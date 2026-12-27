import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 140200686117039) (lf 13208400242012121219142) (lf 3522881)) (node (lf 47830836387863) (lf 7315529805) (lf 9298226494919463764140) (lf 3187075)) (node (lf 123708011454609) (lf 999917878962077846) (lf 17181909224) (lf 13892943916)) (node (lf 11745452199) (lf 69825498701915) (lf 141303956250849) (lf 126458065109076))) (node (node (lf 10201727113) (lf 1153027620231053472) (lf 16712016103) (lf 3211601)) (node (lf 972865490711134356) (lf 909391) (lf 140203907735727) (lf 10200743943)) (node (lf 55528357437477) (lf 14564368537) (lf 17114816747) (lf 123157785346106)) (node (lf 62125695672337) (lf 8265145767599913156766) (lf 3514795) (lf 138553498501216))) (node (node (lf 1695919) (lf 12027664488512300269574) (lf 62129722712165) (lf 3408225)) (node (lf 4228112411) (lf 15101206673) (lf 132507192107241) (lf 94568200896536)) (node (lf 1333088032240467976) (lf 16846119067) (lf 1153060609606910172) (lf 16644571200)) (node (lf 12819161239) (lf 123709890896033) (lf 3326231) (lf 139654889193596))) (node (node (lf 7674638256168252833928) (lf 1044953874766020744) (lf 132507057873069) (lf 3391851)) (node (lf 53330676293663) (lf 1531270608053633044) (lf 1007715) (lf 12482723880)) (node (lf 11068532859376786292772) (lf 8389369941) (lf 1153061708313116862) (lf 15034081376)) (node (lf 138551351525548) (lf 1876069) (lf 3195179) (lf 138551351525548)))) (node (node (node (lf 4630683653) (lf 17114325151) (lf 131407277777063) (lf 3227973)) (node (lf 10671562903) (lf 7315496973) (lf 69826572574823) (lf 3416479)) (node (lf 1008911880453079184) (lf 136903762043093) (lf 2056315) (lf 125355869110316)) (node (lf 16040583343) (lf 69825498701855) (lf 9482770506747171569856) (lf 139652204838996))) (node (node (lf 5167751181) (lf 811075) (lf 16712081641) (lf 3391829)) (node (lf 3959676955) (lf 1958095) (lf 8855513644349823500462) (lf 12885426183)) (node (lf 1368103) (lf 136904298930329) (lf 2072701) (lf 16644522042)) (node (lf 62126769446929) (lf 53332690051153) (lf 3326217) (lf 16644866148))) (node (node (lf 5435957261) (lf 14564253893) (lf 68726792478765) (lf 3539297)) (node (lf 6375858207) (lf 5839167571) (lf 132507057856689) (lf 10201194520)) (node (lf 58827026571307) (lf 68725987057755) (lf 14093884496544902529118) (lf 14362001475)) (node (lf 12752044182) (lf 9445746397715736690848) (lf 3490073) (lf 12752044182))) (node (node (lf 1728663) (lf 876623) (lf 139104396091621) (lf 3342703)) (node (lf 4362346513) (lf 990910679573217428) (lf 811059) (lf 1695784)) (node (lf 15906250925) (lf 139103053766869) (lf 141304359002337) (lf 15436734566)) (node (lf 69823350956091) (lf 1603336999258325028) (lf 3457325) (lf 69823350956091)))) (node (node (node (lf 319495) (lf 1441187619047604256) (lf 1071984270166999206) (lf 3260743)) (node (lf 1253401) (lf 14832738501) (lf 69826438324271) (lf 3539325)) (node (lf 2886000675) (lf 123709622509721) (lf 8389615675) (lf 138550008840236)) (node (lf 35737416622121) (lf 123710025195735) (lf 3187075) (lf 131955757547606))) (node (node (lf 647199) (lf 11953868503918561476612) (lf 16040960235) (lf 3539285)) (node (lf 1812111373) (lf 12396644407632502292496) (lf 62129856946257) (lf 15033171975)) (node (lf 10847144907794593103878) (lf 8255152219) (lf 1711436586065690716) (lf 12885549120)) (node (lf 132503030833297) (lf 1585320401457348640) (lf 3162383) (lf 16644882534))) (node (node (lf 5436219409) (lf 14564253833) (lf 68727060930637) (lf 3457381)) (node (lf 12819095707) (lf 14698586323) (lf 8892402629997261095088) (lf 123155503644696)) (node (lf 58827831894059) (lf 8389369947) (lf 14093884494345342271550) (lf 16107044931)) (node (lf 11585104749883086422042) (lf 7181475939) (lf 3522845) (lf 11585104749883086422042))) (node (node (lf 5704458261) (lf 1925325) (lf 139104396091565) (lf 3457393)) (node (lf 53330676293657) (lf 1761367) (lf 2056403) (lf 15301640232)) (node (lf 7449468971) (lf 139103053717709) (lf 141304358969537) (lf 2031823)) (node (lf 69823216705567) (lf 130307766132901) (lf 3277119) (lf 69823216705567)))) (node (node (node (lf 22541666230281) (lf 1441187619047604256) (lf 136904835916005) (lf 3244363)) (node (lf 1261025489527685128) (lf 1695823) (lf 140203907735787) (lf 3441023)) (node (lf 24741763391523) (lf 15101272277) (lf 8255135803) (lf 12482895930)) (node (lf 26941055115281) (lf 123710025162911) (lf 3326211) (lf 125359358771296))) (node (node (lf 1433745) (lf 15369674949) (lf 16040943787) (lf 3490135)) (node (lf 1302559) (lf 132506252353741) (lf 1657386792662171696) (lf 2031623)) (node (lf 22542605918217) (lf 16846135515) (lf 16980599005) (lf 123158187999296)) (node (lf 1080969475564863632) (lf 123710025212121) (lf 3326223) (lf 138554572243056))) (node (node (lf 14026940553) (lf 1044953874766020804) (lf 59930162339885) (lf 3408231)) (node (lf 1318945) (lf 1794259) (lf 1007735) (lf 16644243480)) (node (lf 128655344124075) (lf 6510321741) (lf 140204578824383) (lf 14228774996)) (node (lf 2072763) (lf 15504023779) (lf 3326247) (lf 2072763))) (node (node (lf 14295441557) (lf 128657491869900) (lf 130307497500845) (lf 3359091)) (node (lf 123708011454623) (lf 122610110881943) (lf 8523800663) (lf 16912449576)) (node (lf 91277957943850287122169894) (lf 1135028616763703500) (lf 141304224751857) (lf 17047347326)) (node (lf 140200686117051) (lf 1044961022799544484) (lf 3408193) (lf 140200686117051))))) (node (node (node (node (lf 872488965) (lf 140200686117023) (lf 13208400242012121219110) (lf 3547567)) (node (lf 1252017190694215686) (lf 5436448781) (lf 1957999) (lf 3219847)) (node (lf 864779649745617040) (lf 999917328870719638) (lf 17181909208) (lf 116559775957036)) (node (lf 16040452267) (lf 53332690034719) (lf 141303956250817) (lf 131955623329876))) (node (node (lf 1155085) (lf 565315) (lf 136905372803301) (lf 3244369)) (node (lf 972861642219094152) (lf 1712335) (lf 140203773485287) (lf 327687)) (node (lf 55528088969221) (lf 136903762026649) (lf 17114816731) (lf 125356808634426)) (node (lf 35737416572945) (lf 9371954918371161129118) (lf 3547567) (lf 139653010145376))) (node (node (lf 113261375897744) (lf 12027736546106338197510) (lf 68727060930667) (lf 3440993)) (node (lf 6375596059) (lf 16174948497) (lf 141303419363565) (lf 102264782405656)) (node (lf 1333091880732508168) (lf 9224371956933029675162) (lf 2089087) (lf 138551351017536)) (node (lf 1556646) (lf 9445746397716005191888) (lf 3375385) (lf 1556646))) (node (node (lf 1237141) (lf 1044953874766004360) (lf 139104127639781) (lf 3162479)) (node (lf 2214797329) (lf 12544200348022960848916) (lf 1007699) (lf 12885426216)) (node (lf 11068532857727317475340) (lf 8389369933) (lf 1148555359906676926) (lf 15301640271)) (node (lf 1564735) (lf 1603340847750594628) (lf 3244331) (lf 1564735)))) (node (node (node (lf 4630814725) (lf 9371810785588751483038) (lf 131407143526599) (lf 3342661)) (node (lf 14429659287) (lf 100344827939109294114897932) (lf 62129856897071) (lf 3441021)) (node (lf 1008911880453030032) (lf 119311441764505) (lf 8523849851) (lf 126455380754476)) (node (lf 1450033) (lf 69825364451415) (lf 9482770506746634698944) (lf 123159664394326))) (node (node (lf 9887797121270329483268) (lf 1613893) (lf 1925227) (lf 3424597)) (node (lf 6107389979) (lf 1712209) (lf 9372026984762365821102) (lf 1695751)) (node (lf 56627600613411) (lf 16711884953) (lf 1711436586065690716) (lf 138550948364346)) (node (lf 132503030849709) (lf 53332689952801) (lf 3178765) (lf 138553766936676))) (node (node (lf 3288473609) (lf 15637995717) (lf 68727060930661) (lf 3375461)) (node (lf 12819112095) (lf 6107603027) (lf 132507057660081) (lf 13892780056)) (node (lf 32438613270563) (lf 6510321755) (lf 14093884496544902529086) (lf 15033172035)) (node (lf 1531963) (lf 9445746396616225063072) (lf 3522841) (lf 1531963))) (node (node (lf 115459056910484) (lf 12175328519692063703106) (lf 132507057823949) (lf 3375473)) (node (lf 6510092321) (lf 972894631594852500) (lf 679987) (lf 14227767336)) (node (lf 15906218149) (lf 123709890928845) (lf 141304359002305) (lf 16107044943)) (node (lf 69823350956079) (lf 13134568224772871192612) (lf 3522861) (lf 69823350956079)))) (node (node (node (lf 581639) (lf 175926223028272) (lf 1044962122311188646) (lf 3342663)) (node (lf 10330320810210796666888) (lf 15906480325) (lf 69826438291503) (lf 3359103)) (node (lf 3422871587) (lf 16711885015) (lf 8523833451) (lf 139649520484396)) (node (lf 62125695688745) (lf 140202833862875) (lf 3195139) (lf 16644751446))) (node (node (lf 647215) (lf 11953940561512599404548) (lf 15906726115) (lf 3359063)) (node (lf 1279072873855795220) (lf 12396716465226540220432) (lf 62129856716849) (lf 15301640199)) (node (lf 15503581351) (lf 104576584825608357357961242) (lf 208915598770268) (lf 13893107776)) (node (lf 132504104607889) (lf 12986944728738600452128) (lf 3211535) (lf 138553901154406))) (node (node (lf 10805715085) (lf 15637995657) (lf 68727060930605) (lf 3506533)) (node (lf 12819095703) (lf 1745107) (lf 9445818464107209818288) (lf 125354526933016)) (node (lf 10994736881380318601250) (lf 68725987057749) (lf 115457101795695841518534718) (lf 2031683)) (node (lf 1126004372998013082) (lf 6778806307) (lf 3359011) (lf 1126004372998013082))) (node (node (lf 46730922074117) (lf 1794255) (lf 132507057627309) (lf 3482023)) (node (lf 53330676293649) (lf 12618104422856248672326) (lf 1859795) (lf 15435874344)) (node (lf 4228243495) (lf 1008927827197329612) (lf 141304358904033) (lf 16912449615)) (node (lf 11732417495893935505438) (lf 128108474179749) (lf 3326271) (lf 11732417495893935505438)))) (node (node (node (lf 9739988966106397196292) (lf 175926222913568) (lf 15638257893) (lf 3342667)) (node (lf 1261025489527668744) (lf 663631) (lf 132507192090799) (lf 3473791)) (node (lf 55528088969251) (lf 136904298930389) (lf 17114833147) (lf 13893058618)) (node (lf 62125695672361) (lf 140202833862815) (lf 3350935) (lf 126458870415456))) (node (node (lf 1695889) (lf 125908377247941) (lf 15772442795) (lf 3359067)) (node (lf 4228128799) (lf 123709085556881) (lf 13577312605488510795824) (lf 16912449543)) (node (lf 26940786663433) (lf 14967070931) (lf 17249050861) (lf 125357211287616)) (node (lf 3959840803) (lf 123710025212113) (lf 3211543) (lf 139654083887216))) (node (node (lf 11879587985) (lf 972891882010476680) (lf 68726792233005) (lf 3424615)) (node (lf 2214846489) (lf 1744981) (lf 974947) (lf 138548666662936)) (node (lf 1417261) (lf 8389402717) (lf 1153061709118554334) (lf 14362001487)) (node (lf 1581229) (lf 15772459235) (lf 3424553) (lf 1581229))) (node (node (lf 1745045) (lf 1679437) (lf 139104127393965) (lf 3391859)) (node (lf 106113677861009) (lf 999917878962176198) (lf 7986798679) (lf 17046683688)) (node (lf 11879702695) (lf 1135030266232471756) (lf 141304224751841) (lf 117661971955796)) (node (lf 12953575599) (lf 1062975421309026468) (lf 3440961) (lf 12953575599))))) (node (node (node (node (lf 1409392645) (lf 17114325179) (lf 13208400238163494748198) (lf 3178821)) (node (lf 1252047977422446598) (lf 6241755205) (lf 62129856929895) (lf 3375485)) (node (lf 1008894837821472912) (lf 123709622509781) (lf 16712007896) (lf 117659287601196)) (node (lf 12819226791) (lf 69825498701911) (lf 141303956119745) (lf 16644735060))) (node (node (lf 3020038157) (lf 581699) (lf 16175145189) (lf 3342673)) (node (lf 972865490711134344) (lf 1695943) (lf 140203773485231) (lf 11543085063)) (node (lf 15369347237) (lf 16711950553) (lf 17114816699) (lf 126456320278586)) (node (lf 62126769446953) (lf 9371950412022486253726) (lf 3178761) (lf 126459138850916))) (node (node (lf 1187857) (lf 15503909063) (lf 68726792478821) (lf 3490145)) (node (lf 4228112407) (lf 132506252353681) (lf 132507192107217) (lf 105563317338136)) (node (lf 1333091880732491784) (lf 1810525) (lf 69826975096895) (lf 139650862661696)) (node (lf 1556630) (lf 9445746397716005191840) (lf 3408153) (lf 1556630))) (node (node (lf 1269909) (lf 647245) (lf 130307900350637) (lf 3211631)) (node (lf 4362346521) (lf 1531274456545656852) (lf 1007667) (lf 548904)) (node (lf 11068532859376786243596) (lf 123709890978005) (lf 141304359002361) (lf 15302516836)) (node (lf 35738356244527) (lf 1603340847750594596) (lf 3326251) (lf 35738356244527)))) (node (node (node (lf 73735) (lf 1581121) (lf 131407143297191) (lf 3211591)) (node (lf 1761431) (lf 14832771277) (lf 69826572574767) (lf 3473789)) (node (lf 2617548835) (lf 15101272279) (lf 8389615723) (lf 131952938975276)) (node (lf 26941189365801) (lf 69825364418591) (lf 9482761497348356702400) (lf 125358687682646))) (node (node (lf 13691617421) (lf 55531042086981) (lf 7315742763) (lf 3473749)) (node (lf 1270064576834289691) (lf 62128917192781) (lf 9372022478413690945710) (lf 14227767303)) (node (lf 56628003282983) (lf 1794139) (lf 208915598884972) (lf 139650460008506)) (node (lf 132504104607919) (lf 53332555735073) (lf 3195149) (lf 139653278580836))) (node (node (lf 5435957257) (lf 14564335815) (lf 62129722662989) (lf 3391845)) (node (lf 14966595743) (lf 6107619411) (lf 9445818464107210014928) (lf 116558433779736)) (node (lf 58826892337187) (lf 68725718605909) (lf 14093884496544902398014) (lf 15301640259)) (node (lf 11585104751532957909034) (lf 1859683) (lf 3326235) (lf 11585104751532957909034))) (node (node (lf 1220629) (lf 1695949) (lf 132507057823917) (lf 3408241)) (node (lf 35736342700049) (lf 990909030104334484) (lf 13651140118577370775602) (lf 14362001448)) (node (lf 1433647) (lf 139103322218709) (lf 141304358969585) (lf 16107823216)) (node (lf 69823350956063) (lf 1603340847750348836) (lf 3359023) (lf 69823350956063)))) (node (node (node (lf 1122313) (lf 175926223028256) (lf 1071983720075411622) (lf 3162443)) (node (lf 1261025489527685140) (lf 15906611405) (lf 110621361574202983892762670) (lf 3383707)) (node (lf 87650737709102135901454371) (lf 14564384921) (lf 8523833435) (lf 105565599039546)) (node (lf 62126769446959) (lf 123710025195679) (lf 3227907) (lf 138552827412566))) (node (node (lf 9961593105864873607174) (lf 14295867589) (lf 16846266603) (lf 3408215)) (node (lf 1279072873855795212) (lf 12396716473473078771728) (lf 62129722499121) (lf 15435874311)) (node (lf 15436464295) (lf 14967087323) (lf 17249050875) (lf 116561118134336)) (node (lf 864788446912544912) (lf 1585320401457250336) (lf 3244303) (lf 139653412798566))) (node (node (lf 10805715081) (lf 15637979273) (lf 68726792429645) (lf 3539301)) (node (lf 14966579351) (lf 14698602707) (lf 9445818464106941382832) (lf 126454038577176)) (node (lf 102266259734699) (lf 6510321749) (lf 141304358887615) (lf 16912449603)) (node (lf 1581243) (lf 7181492323) (lf 3211559) (lf 1581243))) (node (node (lf 5704425477) (lf 1925327) (lf 139104127590605) (lf 3506545)) (node (lf 106113677910169) (lf 12618104422856248672278) (lf 16779067602) (lf 16107044904)) (node (lf 7449468967) (lf 1135030266232520916) (lf 141304358904001) (lf 16913129596)) (node (lf 11732696719620923834398) (lf 1062977070778040516) (lf 3350935) (lf 11732696719620923834398)))) (node (node (node (lf 9740061023700435124228) (lf 12953575601) (lf 136905372803303) (lf 3490125)) (node (lf 84122774184073) (lf 647239) (lf 140203907735783) (lf 3506559)) (node (lf 55528357404707) (lf 123709622493337) (lf 16980599019) (lf 116560715481146)) (node (lf 35737416605713) (lf 140202699612375) (lf 3416479) (lf 131956428636256))) (node (node (lf 1433759) (lf 125358554316997) (lf 9224444023324234498218) (lf 3211615)) (node (lf 6375612447) (lf 132505178579089) (lf 1657386792661942320) (lf 17046683655)) (node (lf 1333091880732508196) (lf 16846151899) (lf 17249050845) (lf 126456722931776)) (node (lf 1351829) (lf 123710025212065) (lf 3227927) (lf 16913465468))) (node (node (lf 14027071633) (lf 1044949476048404616) (lf 132507057873125) (lf 3457383)) (node (lf 4362346527) (lf 1531274456545771588) (lf 974931) (lf 139648178307096)) (node (lf 26941055082509) (lf 68725718556749) (lf 1153061709118554302) (lf 14362992726)) (node (lf 2072769) (lf 15772475619) (lf 3457321) (lf 2072769))) (node (node (lf 14295441557) (lf 5436448837) (lf 8855504637150434525356) (lf 3252619)) (node (lf 123705863905425) (lf 999917878962176150) (lf 141303956185305) (lf 102266124582956)) (node (lf 12819243183) (lf 1826911) (lf 141304224751809) (lf 123159530176596)) (node (lf 12953575583) (lf 1062977070777794724) (lf 3473729) (lf 12953575583))))) (node (node (node (node (lf 4630618117) (lf 17114325167) (lf 13208400242012120989734) (lf 3195205)) (node (lf 1253527) (lf 5167947789) (lf 69826572574827) (lf 3391869)) (node (lf 1008911880453079192) (lf 14564384981) (lf 140754200363224) (lf 123156845821996)) (node (lf 16040452263) (lf 53332690001951) (lf 141303419248833) (lf 138552693194836))) (node (node (lf 3020005381) (lf 680003) (lf 16712016101) (lf 3375445)) (node (lf 972865490711117960) (lf 1827023) (lf 140203773452463) (lf 12482723847)) (node (lf 15302230181) (lf 15101272217) (lf 16846250171) (lf 131953878499386)) (node (lf 62125695639569) (lf 1843297) (lf 3211529) (lf 131956697071716))) (node (node (lf 1140957193) (lf 126458200178887) (lf 59930565189677) (lf 3514795)) (node (lf 6375596055) (lf 1728595) (lf 132507192107185) (lf 10201096216)) (node (lf 32438747504683) (lf 53332555817045) (lf 69826438225983) (lf 14227767363)) (node (lf 1360022) (lf 9445746397716005126304) (lf 3424537) (lf 1360022))) (node (node (lf 1269911) (lf 745551) (lf 139104127639725) (lf 3285391)) (node (lf 6509830169) (lf 990910679573217476) (lf 811091) (lf 647208)) (node (lf 11879686309) (lf 139103322218715) (lf 141304359002353) (lf 15435874383)) (node (lf 35738356244511) (lf 13134568224772871192612) (lf 3391789) (lf 35738356244511)))) (node (node (node (lf 188423) (lf 35738356162593) (lf 1071984270166999238) (lf 3227975)) (node (lf 14429708439) (lf 15906513101) (lf 69826438324327) (lf 3506557)) (node (lf 2885984291) (lf 136904298930391) (lf 8389615707) (lf 16644407340)) (node (lf 35737416622125) (lf 105784551419033653416149022) (lf 3162371) (lf 126458199326806))) (node (node (lf 647185) (lf 55531042021381) (lf 109412288176133265261609002) (lf 3490133)) (node (lf 119859250970779) (lf 62128917192721) (lf 1974385) (lf 14362001415)) (node (lf 10846892702916925472774) (lf 6376104027) (lf 208915598884956) (lf 12885450816)) (node (lf 132504104607917) (lf 1585320401457348688) (lf 3244301) (lf 131956831289446))) (node (node (lf 5436088337) (lf 15638143175) (lf 62129722662957) (lf 3424613)) (node (lf 10671579287) (lf 14430150867) (lf 9445818464107210014896) (lf 117657945423896)) (node (lf 58827831877675) (lf 6241869909) (lf 14093884496544365527102) (lf 15435874371)) (node (lf 11585104751532957909018) (lf 6913040483) (lf 3391773) (lf 11585104751532957909018))) (node (node (lf 1677893637) (lf 1794253) (lf 139104396091597) (lf 3441009)) (node (lf 53328528744465) (lf 990910679573102740) (lf 2056419) (lf 15033172008)) (node (lf 3288719403) (lf 139103322218701) (lf 141304358969569) (lf 2031695)) (node (lf 69823216705583) (lf 130307497681093) (lf 3359035) (lf 69823216705583)))) (node (node (node (lf 22541666164741) (lf 1441187619047604256) (lf 132506789404901) (lf 3195211)) (node (lf 1261021641035644936) (lf 8707854109071898083468) (lf 132507192090855) (lf 3408255)) (node (lf 1351717) (lf 136903762043033) (lf 8523833403) (lf 12482797626)) (node (lf 35737416605737) (lf 140202833862871) (lf 3252619) (lf 139652339056726))) (node (node (lf 1302673) (lf 15369609413) (lf 16040943843) (lf 3424599)) (node (lf 1279072873855746060) (lf 16174948557) (lf 1657386792662171728) (lf 16107044871)) (node (lf 26940786663461) (lf 14832853203) (lf 16980599021) (lf 117660629778496)) (node (lf 1080969475564880044) (lf 1585320401323032608) (lf 3260687) (lf 16644964464))) (node (node (lf 11879456905) (lf 15638143185) (lf 68726792429613) (lf 3359079)) (node (lf 14966841503) (lf 1761491) (lf 9445818463007429755056) (lf 131951596797976)) (node (lf 128654538801323) (lf 68725987057741) (lf 141304358756543) (lf 14227767375)) (node (lf 1532077) (lf 6913024035) (lf 3227943) (lf 1532077))) (node (node (lf 1253525) (lf 1925339) (lf 139104127590573) (lf 3539313)) (node (lf 123705863954585) (lf 119311441748119) (lf 8523800679) (lf 2031656)) (node (lf 7449600047) (lf 1135030266232520908) (lf 141304358772929) (lf 17046683727)) (node (lf 11732696719070832476190) (lf 1062977070778040484) (lf 3375425) (lf 11732696719070832476190)))) (node (node (node (lf 10268844169) (lf 17248559295) (lf 16175145191) (lf 3178833)) (node (lf 720660063086346376) (lf 778319) (lf 132507192058031) (lf 3539327)) (node (lf 24741763391493) (lf 16711885013) (lf 16980599003) (lf 117660227125306)) (node (lf 62126769446957) (lf 140202699579551) (lf 3482023) (lf 16644833376))) (node (node (lf 1695903) (lf 1630279) (lf 1941613) (lf 3375457)) (node (lf 2080595991) (lf 16175079633) (lf 1657386792527724592) (lf 10200875032)) (node (lf 10920688686960707141640) (lf 14698569883) (lf 16980484317) (lf 131954281152576)) (node (lf 1343636) (lf 123710025179297) (lf 3277079) (lf 17047683198))) (node (node (lf 14027202705) (lf 1044953874094915720) (lf 139104396091627) (lf 3506535)) (node (lf 53328528793625) (lf 1531274456545771540) (lf 974899) (lf 11543085096)) (node (lf 59926672416781) (lf 6241820749) (lf 1153061709118423230) (lf 15033172047)) (node (lf 2072749) (lf 128658297356515) (lf 3522857) (lf 2072749))) (node (node (lf 1237015) (lf 6241787981) (lf 9298240007368015970476) (lf 3449251)) (node (lf 123708011454617) (lf 972895731106496662) (lf 140754200363224) (lf 105564659515436)) (node (lf 16040468655) (lf 53332690034775) (lf 141304224686305) (lf 125358553464916)) (node (lf 17114341567) (lf 1892455) (lf 3506497) (lf 17114341567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec23e1c23905cd 0xeda1a5c34b06fe 0x14b21acc2ad06b2 0x9dc1bc47c58a22) (w 0x165433e86188f8f 0x9e23e4c00104d6 0x18a23e5c36706de 0x1f3e2fc87cd8d12)) (q (w 0x1942300c5a30c01 0x165c2ca47d18ce6 0xac2d785958002 0x1a0c2d94597816e) (w 0x16be00080350b26 0x2dc05980270152 0x1f5633f85fa8fa7 0x71a3ebc127037d))) (q (q (w 0x195a3ecc13500c6 0x21c0e347db8d2a 0x1f7e19185028fbb 0x17e43f0c6890d0d) (w 0x1f9610a852f0fc7 0x8523f3c6890bf1 0x3c43f247e98fc6 0x16862d0862e8fcb)) (q (w 0xec23e7c7cf05bd 0x166c2dc47eb86b6 0x16e6309859b806a 0x10a33cc67909d9) (w 0xd8429747ed81fa 0x1fc616982e88fdf 0x1a242e2407980f2 0x1fd616782fa8fe7)))) (q (q (q (w 0x9e23fbc6950bed 0x19fc31b47f988ea 0xbd43fdc6990c6f 0x1ffe072821a8ffb) (w 0xb4c27a4801832e 0x20161c283b09007 0x712403c4890971 0xbd4404c1e300fe)) (q (w 0x203634a86929017 0x3ac10b480f8c96 0xd5407583b09023 0x205604381c49027) (w 0x19fc32d481783c6 0x1a4e3fb86928cb7 0x15243fbc80d0cd5 0x1f8433648198972))) (q (q (w 0x1a1c34486409037 0xc8c28246878762 0x13f41f982ea903b 0x1916323864487e7) (w 0x1f8c10d481f8bfe 0x208e20c85009043 0x185a412c4230a01 0x9ac2d988278d06)) (q (w 0x122c2428829806a 0x20b634a866a9057 0x18fa417c3090a05 0x20ce2a48831901a) (w 0x4d241ac077037d 0x71c41bc1c5030a 0x20ee34982169073 0x1e4a3fcc4630ff1))))) (q (q (q (q (w 0x1e1241ec32b062a 0x20fe3be87890ade 0x1aa327c67f0c9d 0xc843c2484185a6) (w 0x1f9c2e748438656 0x178634185e0908b 0x1932423c4270a09 0x1ec42047e78fce)) (q (w 0x179e34485e69083 0x211a424c35505c9 0xb24170484b8656 0x213e1958504909b) (w 0x1932428c2d105d1 0x215633688538d12 0x17a634686730bd1 0x9822e8c5a30ba1))) (q (q (w 0x10a42bc2a3054a 0x191c34748598196 0x1944339862c90b7 0x217e339868c90bb) (w 0x17a60b285e90a59 0x14ba206c40d0ac5 0x1444297486189c6 0x219616982ea90c7)) (q (w 0x219e28584570a59 0x74a434c24505fd 0x199c308486b8a4a 0x21b624e855c8c23) (w 0x1502437c51b0a81 0x712438c2930522 0x33408148738412 0x173a43ac3c30796)))) (q (q (q (w 0x11dc1fb45cf8d12 0x159427f4477824a 0x195e416865690ef 0x85a416c80d0d09) (w 0x10a427f487983c6 0x21f610281c490f7 0xbf243fc3850a99 0xe5c2af488189e2)) (q (w 0x85a442c5691107 0x18a40f1859d0bf2 0x185e30b826a910f 0x18aa444c23907e9) (w 0x222e345862b8cfe 0x223626f84e50a99 0x153a447c5170399 0xbd22a7c55109b2))) (q (q (w 0xdc08545518592 0x142c2964107820e 0x6a415784be8217 0x224e1e783e49123) (w 0x225624483850a9d 0x16462c8861504d5 0x117c30ac46f04f1 0x6cc0d68042912f)) (q (w 0x226e11a82e69133 0xfd2436c51b10d9 0x10a44ec45d07b6 0x106c1fc489f8112) (w 0xb9a450c3d90472 0x199c2f848a38476 0xd40fb85f18b6e 0x18ce34a863283ef)))))) (q (q (q (q (q (w 0x229607888210a59 0x14b2453c5830a01 0x104a454c3e509c2 0x22ae1ec82450836) (w 0x1fb2456c08b038d 0x13841f247ed81ee 0x171a458c531115f 0x22d610888b38faa)) (q (w 0x1fc0f188b7812a 0x150245cc1c70386 0x1f2e27783db0f96 0x56245dc6470b91) (w 0x47c0a241598302 0x1e8c19483ca823f 0x36407280eb0dba 0x22fe1948502917b))) (q (q (w 0x712460c42709fd 0x69410d48c38116 0x10a43dd86fb118b 0xf3c22783e4918f) (w 0x232e1e787b49193 0xf92466c0f10129 0x1c4a465c4211196 0x1fcc31448cf83be)) (q (w 0x1fce07282148c53 0x71a30cc61904d5 0xd1417248d1811a 0x1f563ea85da91a7) (w 0x71246ac57b0f45 0x21c04f48d783c6 0x176e33f85da813f 0x14023eac7d50289)))) (q (q (q (w 0x6140e248d98afa 0x1f6603187d9038e 0x70a46dc601042d 0x237e0f188dd8252) (w 0x1efa2cfc59f0bb9 0x232a2eec51b0a02 0x17e4227859d0c9a 0x10a446387ad0f76)) (q (w 0x140a2cec7bf084e 0x22f42ce464d8656 0x140a12bc50304ae 0x108427f459d864a) (w 0x109c09087ac917b 0x77c38985dd04ae 0x7743a285350a72 0x95e28d87bf0df6))) (q (q (w 0x1e2229cc3cf0801 0x16cc01a45dd80f6 0x231e18d85028b67 0xba22d1c5a30b95) (w 0x19fc2e345cb80f6 0x19fe225852c8b8f 0x19422e4c85b0b91 0x217e295865190be)) (q (w 0x12fa465c0e7076d 0x238e29688e19036 0x1614472c30f0a05 0x23a644582de91cf) (w 0x4a40e348eb8a62 0x23be27182de91db 0x141e21483250a0d 0x1f22478c35305bd))))) (q (q (q (q (w 0x1f22479c3d507ae 0x19441f248f5890a 0x139627284e90a62 0x23de478888b0a5d) (w 0x94617e82510605 0x71c0e2818510b1 0x23e6214858a90b3 0x9aa47dc5050a06)) (q (w 0xd6c297461b8c36 0xe8a47fc51111fb 0x240617f830105aa 0x1822481c2050ab9) (w 0x163c00046098cfa 0x142c2a6458f8d02 0x241e345852a920b 0xbf2484c43902ad))) (q (q (w 0x156a485c07f06fa 0x9bc1ba490d893a 0x10941fa437586f6 0x243e1ec840e86f7) (w 0x244622b84530f4d 0x14ca489c4dd05bd 0x1352317c62f10b6 0x29242dc2a90546)) (q (w 0x82402149158116 0x7ec0214917840e 0xa3412c491983fa 0x1fc17a428d8522) (w 0xcdc19a82fa9237 0xa542188278923b 0xb7a48fc4d509ae 0x22042af49218592)))) (q (q (q (w 0x134a440c397061a 0xe1438f492388e6 0x16da492c7210e5a 0x17c401a45b78cce) (w 0x199e2c886048be3 0x1572493c50b0a5d 0xe2c41449298946 0x11b41fe438d871a)) (q (w 0x24b624c855c9257 0x712497c8e90a5d 0xdf417d4931811e 0x6c40d580429267) (w 0x19e634a86788357 0xafc49ac30d0785 0x10340e44937872e 0x24e604681c4881b))) (q (q (w 0x22f7c6950bdd 0x209c31e45938b26 0x7ca135c38f04d6 0x12e406481a70be2) (w 0x152c25c81930a92 0x7ce29285628327 0x103a1c7c5b70069 0x23bc29745b7848a)) (q (w 0x18f61e784028be3 0x60c48448278912 0x12b615484ac8307 0xe921d0c2a70741) (w 0xaa425543a5854e 0xe8e15383a28957 0x141a254c2a90951 0x8140f945078b02))))))) (q (q (q (q (q (q (w 0x216007808483e7 0xac215ac29b0569 0x4c12042b18536 0x4e00982428483) (w 0x7200dc00d0035 0x88c118401d801a 0x90e15084948463 0xaca119c2230465)) (q (w 0x3c04142b38536 0x4be008812e8107 0x23ca098c0110261 0x216c48f44958452) (w 0x62cc800091e7 0xd22ccc5b50069 0x174c08a40358b62 0x5e62f68178822b))) (q (q (w 0xcca145c61d0515 0x198421743338c76 0x13b633d84ec885f 0x5e208ac6950229) (w 0x1a5419941798d2a 0x16c6339865c8667 0x18e22dac6730ce1 0x191c14545d38c8e)) (q (w 0x10be344842e8517 0x17aa276c68909d9 0x180c2ef45eb8c06 0x17b634086628bbf) (w 0x16b201ac6810069 0x1a0c30345ad8d06 0x164e34185928c07 0x183a303c6830c2d)))) (q (q (q (w 0x19f42de460f8cfa 0x175e33e85d68b7b 0x17022d4c5f50b51 0x17d42e645c18bea) (w 0x17662fa85d88b9b 0x17ca2f2c5f50bc9 0x17d400045f38bea 0x90611282408003)) (q (w 0x902009c2250025 0xa740094241853a 0x91e15282468027 0x18622fac4f105d5) (w 0x14b41a883630a1a 0xf4c33c46178a66 0xa5414982ec8c3b 0x18e6102886a8527))) (q (q (w 0x10f231dc3db09e9 0x20a2323c4a307ba 0xba2221c1950886 0x3ac059465d89e2) (w 0xfc4093466186b6 0x198e09088c887e3 0x140a338c19b097d 0x77439d46738afa)) (q (w 0x224a33ec44f0cf7 0x51c2d746818242 0x15f42bd87388d07 0x1a5618987948d13) (w 0xbea435c1970425 0x2326122840f09e6 0x15e4484c41d0a01 0x24ee1568828923f))))) (q (q (q (q (w 0x1d1227fc31309fd 0x59249ec57d0aca 0xec249fc199004a 0x5c0a0494186aa) (w 0x52c1eb81148283 0x64077809a822b 0xe041c4882887af 0x251621084109287)) (q (w 0x152a460c3131181 0x14124a3c4f70912 0x252e18989498842 0x13d243fc4f910fd) (w 0x252c36a494d85ae 0x25460ef86c0929f 0x109c3698953889e 0x16d425c83130a0a))) (q (q (w 0x1b7424489470d36 0x253c36286d7034a 0x253e2be85790aca 0x20c2df86110025) (w 0x18461ff81348107 0x61410580b90106 0xbcc03f81c5038e 0x153434e85d30aa2)) (q (w 0x1b3c16484f9070a 0x1b7428b81e9129e 0x15ec2b286c50da2 0x2542041c6c30afa) (w 0x66c4a840b98242 0x25460ee86c4929f 0x140a4aac0eb10f1 0x25542ae49578626)))) (q (q (q (w 0x120c24486dd04ae 0x214c300866d0972 0x254c05c83e50caa 0x1b54369894f079e) (w 0x10a421084270dae 0xc9436840b98a02 0x20c4a885030172 0x84c34989468107)) (q (w 0x253e28b81e90173 0x12a24a9c4830971 0x1fec179495582fe 0x61c25547fb8a92) (w 0x21a2255c40f0826 0x77c383495985ae 0x25763cc812112b7 0x14124afc6930fe5))) (q (q (w 0x258e21389618626 0x23324b2c517128d 0x25a63cd896780e2 0x25a44b289670f45) (w 0x4f409481c700fe 0x17ec40685c70bb6 0x15942bd87f30bee 0x17f410d4969834a)) (q (w 0x4a4078813d0b3e 0x78c0f481c30f46 0x15942bd89690b3f 0x1fc41b4969834a) (w 0x17ec2e388cd12d7 0x3c4036821b1172 0x25a408b895d037e 0x6942bd894b12c6)))))) (q (q (q (q (q (w 0x8ac03882e092db 0x14ec27a83f5058e 0x17e43e683d90a6a 0x13d24b7c4190fe6) (w 0x7a40e2825700d2 0x25be1ec896f03c6 0x25c60df81df024d 0x4f409481c700c6)) (q (w 0x6943f985fb0bb6 0x15942bd896f0b3e 0x10641fb459f834a 0x484382496f87b2) (w 0x145c43f49738f1a 0x1eb4090871292eb 0x7140f1897312ea 0x20342e388cd00fe))) (q (q (w 0x3c410d85f70bf6 0x14ec036896f12ba 0x167c08b81df037e 0x6944b685650af6) (w 0x45c3ec81be8b3f 0x167e041859f12d2 0x2576038835505bd 0xb2434b89698f9a)) (q (w 0x25a431a496d8d12 0x78c0e2807f05ea 0x13e41c2896d10fe 0x15f44a587370592) (w 0x20e24b6c689127a 0x191433a4973811a 0x23c1d182fa8ceb 0x25de0f189388747)))) (q (q (q (w 0x20e242ac8550971 0x174c2a8897980fe 0x1cdc1c285490d3a 0x1cf427b848912e6) (w 0x1a2449e851712da 0x167e2be80830b3e 0x170a344c94b12e5 0x25a42fc496d8c66)) (q (w 0xd5432283b092e7 0x249410d85ff12f7 0x1c840d280f10d12 0x15f4041859f0e2a) (w 0x22e22cfc5650af6 0x1c42ed813d0252 0x1c342fd81970242 0x258c3d381df042a))) (q (q (w 0x1eec0f4879d01e2 0x257c43f497d8e7e 0x145c0f4897d0f22 0x1c9c39f87bb0f3a) (w 0x15ec2b285790b3e 0x12a22cfc0830afa 0x1fc04b495f8862 0x4a40df81c700da)) (q (w 0x50e0a28143022e 0x22e24bec12107c9 0x1084038809512d6 0x4d445c496b81ca) (w 0x17ec2e3896a92ff 0x25ae0d285010ffe 0x260628b81e910fd 0x1ffa4b5c96b0105))))) (q (q (q (q (w 0xb244ae47ff834a 0x257442e83e49307 0x19f439d83cf0242 0x1ce421084270e7a) (w 0x140419287370592 0x7740ef86ff0a06 0x25ac04185030626 0x1db413c467d8b3e)) (q (w 0x11c6238847b10bb 0xb244b5c9730435 0x1e743868791032e 0x77c19280e50852) (w 0x20c281850112ae 0x774214873e8107 0x187a041c0830a02 0x20a4c2c2b30b22))) (q (q (w 0x1662041c59f0cfa 0xbfa2cfc1eb03da 0x3404b43a38746 0x260c3c74097801e) (w 0x252c3c0467d8f36 0x20344c089650ef6 0x7a40d282190bee 0x1df43c4878301e2)) (q (w 0x15ec2b285790e6a 0x199c11849878afa 0xd640b083e7029e 0xf3c22781210696) (w 0x1e043bf877b0efa 0x10842138313064a 0x176c3228143002e 0x17fc2f388530b8e)))) (q (q (q (w 0x39410d85f90bf6 0x1d1c0ee819b0e6a 0x1c0c28185010eae 0x1c74366898703be) (w 0x199e0ee873487cf 0x14041f384290f05 0xf9e366871d130e 0x12e40f184830ab9)) (q (w 0x26260f487f2930f 0x1e7a041c08307cd 0x7a407887bf0ad2 0x1f4a1f3c86b0436) (w 0x4ac2b4879f06aa 0x4f43df8019025a 0x1ae43a9894f028a 0x176c2fc85cf0ede))) (q (q (w 0x3940d283e70bf6 0xb1c170498b80e2 0xf641fa84f50456 0x14ec038898b0f62) (w 0xf9c2fc87cd0a6a 0x262c3d84535834a 0x1e7a29ac5350836 0x253c3df85691092)) (q (w 0xf6411580710f62 0x1f3429d83f707fa 0x45c0d283e70bf2 0x14ee3c286d90a6a) (w 0x51c0f2848b02f1 0xd5404d87d30272 0x1efc2b4879f07ae 0x1c420d87b1129e)))))))) (q (q (q (q (q (q (q (w 0x14d408c853b01ca 0x17e42fd85cf0b8e 0x77c38783e70bee 0x1dbc35c87850ea6) (w 0x5e60d286d90e52 0x1e4a29ac7f70971 0x9142a5853b89f2 0x104e20884130906)) (q (w 0x8bc09885930ba9 0x4f40a58147079e 0x176c0b083e507da 0x17e42fd85e710a6) (w 0x1c3c1f3844f0242 0x6940bc87a903be 0x1ca435c87850ea6 0xaac14b41798db2))) (q (q (w 0x18923fbc0230456 0xa415980850b82 0x2cc05b83b70152 0x1c41aa88cd07ae) (w 0x171c322898101e2 0x17ec2ff880d0b9e 0x65c1f385f70bf2 0x1e7c3df81df0e1e)) (q (w 0x5e43db857f0ace 0x5e639486d90f0a 0xfd21f3c4891031 0x1d022e0c2370836) (w 0x5e60bc881983ba 0xf141e3824d081d 0x13e42a5879f0906 0x9360f485171302)))) (q (q (q (w 0x9343df89530ab5 0x13d416a833b0f26 0x17dc40683d90836 0x69410d85fd0b6a) (w 0x25043cf424d8e82 0x120c2ad837d0726 0x1ec44a784b90f7e 0x11d42318279049a)) (q (w 0x16d42a0843f0ee2 0x86c2ff86450bfa 0x9363a081a501ca 0x1f4c2ea834f0c0d) (w 0x52c0a783cf0262 0xf9409e81750052 0x12e449f816502c2 0x16d412687a90242))) (q (q (w 0x173c2f388530bb6 0x86c2fc85fb0bfa 0x1c3c0d280e500e2 0x7740ef843f0e82) (w 0x1dbc35c87530a82 0x5943fb83ec82eb 0x1ea42278121097e 0x179c42985b50b82)) (q (w 0x1fcc3d885f90bfa 0x1c3c0d281e9129e 0x7740ef85370e82 0x147428f825704f2) (w 0x1b643c2817509de 0x5d60bc87290ee2 0x9c0a5814f0f91 0xcb40b281610052))))) (q (q (q (q (w 0x11bc3d482790242 0x150421f846908be 0x1dc43b786b90ea6 0xdee11b837a849b) (w 0x1e7a209c41f0825 0x1f4c1be8355078e 0x13dc096812b0a9a 0x4a400c84130f62)) (q (w 0x1ea4090813d028a 0x9e40f482b706f6 0x147428f82570a6e 0x176c12684ef0a12) (w 0x17ec40685cf0bce 0x1c410d85f70bf2 0x1d04387819701ca 0x5d43db81dd03be))) (q (q (w 0x1b643c2875302f2 0x1ca43b8876f0d72 0x5e60f8854c82eb 0x93624384410971) (w 0x104e165834705bd 0xf9229bc07f0129 0x153a2eac44107a2 0x13dc2a444b38966)) (q (w 0x20c0ba47f78912 0x1ecc4a587948107 0x5d628b896510fe 0x212609081db0e21) (w 0x5d24a0c21f0385 0x18cc40685511012 0x250a404c38509f2 0x152422682af03de)))) (q (q (q (w 0x17541f284bd02ea 0x16c4429866b0d36 0x4a420186590fb6 0x122427b83cf11a2) (w 0xc4c28284210f66 0x145c3b987550d76 0x25720bac5850f42 0x1e5416488090c4e)) (q (w 0x1b6c2c287a102ea 0x18fc1d841759092 0x258c3ca83851012 0x5d43d580e706aa) (w 0x5d636d85850f42 0x1ecc32cc3251291 0x5d43a1858b129e 0x1d0a0bac543095e))) (q (q (w 0x66c0d2871103b6 0xd642cb417582ea 0x4f4090811b06aa 0x1d5435d88b90252) (w 0x17fc32285f90b9e 0x171c0a18019002e 0x3c410d85fb0bb6 0x50e3a18071034a)) (q (w 0x1e8245cc1a50279 0x1e54164856f12ba 0x1f340a187ab12c6 0x694078821b0bf2) (w 0x15c42b787430f42 0x5d636d81750f82 0x8b411781bb0f91 0xb8420985d509da)))))) (q (q (q (q (q (w 0x1524313864b0d2e 0xf3c16483851012 0x1ecc3ca848909ee 0x1d5435d84210626) (w 0x1e82404c5170ee6 0x20264248809064a 0x1eaa33ac6750979 0x140c2808809084e)) (q (w 0x108409a480980e2 0x254e41181349093 0x8840e1817b1091 0x1b6c40487c103fe) (w 0x20263c381750a02 0x109c3d081430f55 0x14042818809064a 0x1cac36d878702ea))) (q (q (w 0x5d621485008287 0x1a4c10a48098b06 0x1e540f488499302 0x15b418980f10f82) (w 0x141c28085050f42 0x1ee440487430852 0x1b6c39587bd0286 0x7a44b240838106)) (q (w 0xe144bd869c8287 0x113430c497b9302 0x13b41f285d50596 0x5b40978113021a) (w 0x71c2ec80d30416 0x4a4309860f0386 0x16c420084030482 0xf3c34b869b10a6)))) (q (q (q (w 0x1bc40a1848909ee 0x1b9c4a589630de6 0x1bec28b86e30dca 0x3c44bd86ed0dc2) (w 0x159437186ef0df6 0x44e370857d0af6 0x85a2ecc1dd0dc5 0x18b430085b5130e)) (q (w 0x1b7c0cf895d0c62 0x95c2a081df087e 0xb24078897b0df6 0xc4c19286ed0dde) (w 0x176435f86eb0a06 0x1b8437586bf0226 0x1bd42bc81748227 0x20c37c86f70226))) (q (q (w 0xfb411686068107 0x48c2c941138baa 0x7bc246854a8bb3 0xe240bc41ef8a2e) (w 0x16fc04241798a2e 0xa7c2a4438f871e 0x2f42a645bf8542 0xe0419940bd8176)) (q (w 0xb7a372c2cb068e 0x84a197c2cb065e 0xb824bdc19103ca 0xcca113c2270446) (w 0xb2c055834f065e 0x261e0dd8592865f 0xb824c5c27d076d 0xed2142c2df050a))))) (q (q (q (q (w 0x8ca4c6c29b053e 0x430281bb0c3a 0x85230ec61b0b22 0xb924c7c8bb0bfe) (w 0x12f24c8c27f04fa 0x2624c9c29b0542 0xec204cc00f001a 0x18041094995868e)) (q (w 0x26660758214932f 0x178e2ca85e302a5 0x266e00c80ed0135 0x1c524cec11b07c9) (w 0x69437f499f83ba 0xafc1e349a18336 0x1e9c3b286149347 0x11a423a885c8c2b))) (q (q (w 0x64071809a90bb 0x6660cc814481c7 0x150230ac85d0c29 0x46c2ca485d88d2) (w 0x269e0788214934b 0x1f224d4c77504f1 0x70a4d5c44d0882 0x113430349ad83fe)) (q (w 0x512089c5d50226 0x19e24d7c0170246 0x3c410d49b18376 0x47e00b811e9367) (w 0x25724dac1ff0ac1 0xb5427a49b789ba 0x26ee0cf86de9373 0x1d8c3a686b31051)))) (q (q (q (w 0x25c1138828937b 0xf6420d83f6812f 0x26761e9899c844f 0x26fe14d82a1096d) (w 0x270614d829f075d 0x3b60d180ed0435 0x152a4e1c5110fdd 0x23436749c58922)) (q (w 0x6440f58212938f 0x272e0cb89b29393 0x114c4e6c1db0df9 0x18641e98594939f) (w 0x1264290855a93a3 0x6ec1e984ec93a7 0x13b61e8897c87a7 0xb724eac3610a65))) (q (q (w 0x1b924ebc68b0c56 0xb6427a46e58156 0x14440d288a485b3 0x276e410852e93b3) (w 0x277628880f1034a 0x100a3f2c3530fc9 0x122427b84b9026e 0x27862b8850093bf)) (q (w 0x20aa4eec35313b9 0x12fc25c82af055a 0x2a406d80b29057 0x2566046895881b7) (w 0x1412419c833075d 0x279621389e3864a 0x279e229819b11c5 0xb2c1a689d70a5d))))))) (q (q (q (q (q (q (w 0x24ae092892a93d3 0x27624f5c45712f9 0x206c25b49d98896 0xe142a449ed8a5a) (w 0x1a3429649ef89f2 0x27ac22b89f18fa2 0x1c8c225853293e7 0x86c2fc84270fc2)) (q (w 0x27d60788353034a 0x12e24fbc5c70c85 0x27ee08589f99036 0x277e2da89df07c9) (w 0x1a2c34687db0c9e 0x112c1e7852b0d0a 0x109c21087230e4a 0x1c841a989fd8a16))) (q (q (w 0x27fe2b885850e5a 0x14ca500c4a50ab9 0x13cc1754a039042 0x15cc102892c940b) (w 0xaf449145278a4e 0x2042d741b18362 0x13b622384ec857b 0x70c0e28133113d)) (q (w 0x1bc04d45af9232 0xa4432e489f802e 0x248434a45f58bea 0x168c4bc80948cbb) (w 0x1976210865d0c62 0x7140e381fb0269 0x39c038865c8d2b 0x90232ec7a106aa)))) (q (q (q (w 0x242c1d849238b72 0x22ee45d8645012a 0x23d2485c65d0a05 0x23d620284010256) (w 0x18342c9811b0225 0x8bc11688f50482 0x46c4d54113879e 0x44c1f483e30246)) (q (w 0x1e5445d865f0ca6 0xb1c26e82cb0592 0xf3c3b987550d76 0x4e425884028227) (w 0x46e1e783e907c6 0x96c11f88ed0809 0x541e7811b0456 0x21f4041411b8556))) (q (q (w 0x13dc3e08571020e 0xdd4048890b0236 0x1f4431387db05b6 0x1fc1db809b0c5a) (w 0x190c31885a3012a 0x1c4089895d0c56 0x10843d980e706aa 0x109c3d584290f72)) (q (w 0x44e37c87a10cba 0x100c200812d1245 0x90430786188237 0xac2d685b28273) (w 0x30605980b70182 0x44a32ec2b10975 0x237c10c47558b3a 0x171c3ed85fb0806))))) (q (q (q (q (w 0x13dc24481a50b86 0x23d62d885fc9177 0x78c09482190806 0x862485c1c5038e) (w 0x14dc48548f591ea 0x122427b80711176 0x1eac07281a5079e 0x1f0421084270f66)) (q (w 0x1d542c2856f0e86 0x1be421487b90226 0x55e0c081568227 0x1d560c281870ab9) (w 0x14b245dc3090fe9 0x23a44e1490b8fc6 0x17f2474c07106c2 0x36446d49238b6a))) (q (q (w 0x1b0c29980a50d22 0x6941a989f50896 0x1b8439087270e46 0x1401548db8e3a) (w 0x1f563ea821a800b 0x140a491c9230435 0x14f4281492d8aca 0x20e6043883892f3)) (q (w 0x13d24d5c5790a01 0x25b404a49f58a36 0x15ec2ce496d85ea 0xb7c3148094940f) (w 0x1b40df462981ca 0x282e2bd88c69413 0x1bf2506c4210e49 0x28464be8a0f83be)))) (q (q (q (w 0x1002509c4e313dd 0x3c410c46578cae 0x285432686c2942b 0x1cb412b855d03c6) (w 0x19bc25c84830912 0x25f432a864f0c02 0x10843918725079e 0x6945038721084e)) (q (w 0x140450781dd0e2a 0x283e2278a0e942f 0x1c8c50cc4270a01 0xb7a507ca17141e) (w 0xc7c45e4a178f9a 0x286e22784b8917b 0x1b8250ec6570979 0x10a427f4a0f941e))) (q (q (w 0x287e41889ee89ff 0x140a510c4e707d5 0x5d43934a23863e 0x23742014a0f941e) (w 0xabc49d48dd8b62 0x113622688289277 0x265e0d289970d3d 0xabc1d588f50235)) (q (w 0x3cc10c43ab834a 0x19dc3ed86010236 0xf3c1d584bd0cd6 0x1c64210872509ee) (w 0xe241c281a50d4e 0xeae39687210a9e 0x283233bc5151051 0x1cb44cb83ab0912)))))) (q (q (q (q (q (w 0x1c9c2b28a070a0a 0x77438a8a0f0af2 0x23d621387228757 0xb9a1d5c5050756) (w 0xeac37042e7859e 0xed410784bc8757 0x1a7434d86450b6a 0x6a433a83b4841f)) (q (w 0x3cc10d467581e6 0x19d61578674932f 0x144c28a844d1421 0x83c336854910a6) (w 0x1a9c38b8719097a 0x159439681eb03da 0x15e43938675034a 0x1c840ee8715141e))) (q (q (w 0x237434d420f940e 0x113627b85150a92 0x24ec289844107cd 0x1c5c38c820f089a) (w 0x7b40f187210d4e 0x1c8c1e783ab03d6 0x1c9427b8489084e 0x1b840d2872d0842)) (q (w 0x1c9c2b28a070a0a 0x77438a8a0f0af2 0x2874126893a841f 0x183c3ed82410cd6) (w 0x7ac0f6859f0236 0x69427b8489079e 0xabc49184bc849b 0xe141c0824d01e6)))) (q (q (q (w 0x1b8424481a5041e 0x109c21087230e4a 0x1c5c38c85050756 0x1cb439387210d4e) (w 0x1c5450785790aca 0x862107ca0703ba 0x2492126c1eb032a 0x83c50385650626)) (q (w 0xb2417943ab941e 0x1c7c38e84f90883 0x1b82226c313063e 0xed43248601118a) (w 0x167c246854e8a2b 0x19d6309860f0b36 0x7ac33bc5130ced 0x4c244889513de))) (q (q (w 0x11342a880810cea 0x1c5c38c8633101a 0x1b0c15682af0d4e 0x13e418f871d0656) (w 0x20a246ec3130e3e 0x22544f781ed0a26 0x23b42014a118912 0x1fc040882907aa)) (q (w 0x1a6c2e985b10aa2 0x1c642448a110d3a 0x23b627c86a70e2e 0x154400980810b71) (w 0x1b0c3538719089a 0x13e418f871d0656 0x1fea226c3130e3e 0x20a40098513090e))))) (q (q (q (q (w 0x8622dcc4f90cea 0x1a642dc81ed0966 0xd1c476844d0c6e 0x17dc31f824d0762) (w 0x1c7c38e82c911ba 0xcac189831f0d86 0x1c6428a82af055a 0xeac07586a70e2e)) (q (w 0x159439687270e42 0x281c0ee87150af2 0x91a107ca0f041e 0x1ff42a7424d8626) (w 0x70c0e381e300fe 0x240406b8930868f 0xa4411e43ab8602 0x1b841ad89fc889b))) (q (q (w 0x239c2b887210e5a 0xc5c107872b0a06 0x214c2d889de8967 0x142c2a486970d36) (w 0x15c439689250912 0x140c1e7844b0b0a 0x109c19586e10e46 0x1cac259871f09f6)) (q (w 0x27ac4e64515841e 0x140a2dcc20f0e56 0x31410b46378ae2 0xeb427182f51056) (w 0x14cc29683a90662 0x1c5c38c85fb0d16 0xcc625f84fb0d4e 0x18042e880c1042d)))) (q (q (q (w 0x3ac1ad85330d22 0x45c00581bf00da 0x1c641f189eb07ca 0x18cc198400b8d4e) (w 0xab4005864b0c9e 0x122c25f83cf1122 0x27ea198c1a50972 0x15bc39683a98912)) (q (w 0x6fa1d6c1a50b3a 0x25bc391467580f6 0xe141c381f68ffb 0xf94328853283ef) (w 0x202a46ec1bf022e 0x1c74164887f09f2 0xc4c18f871f124a 0x142c40686330a0a))) (q (q (w 0x1c84107872b0e5a 0x1522473c4211017 0xf3c24485b9101e 0x231607888c4901f) (w 0x1c5421085150e49 0x7142ab82fc8a2b 0x155e2ab81c491db 0x23b604582cf11d9)) (q (w 0x1c8c370844b0759 0x1cac32c84270e4a 0x122429c43ad841e 0x10a4282453989ee) (w 0x14b440d83309203 0x109c39186e10896 0x1c84107872b0a2a 0x14ca28ac7270a0a))))))))) (q (q (q (q (q (q (q (q (w 0x19b43f089cd86b6 0x1c8c370844b0662 0x1cb42b88715084e 0x83c39585150a16) (w 0x240439385050e42 0x14562828a0d0e3e 0x12ce2c184b30e4d 0x155e04585570601)) (q (w 0x1cac25788d711b5 0x155c2138253041e 0x83c257858b11da 0x145425987150116) (w 0x10a439344b38a0a 0x12ce19585050966 0x1c5439383ad0a09 0x12cc2c285810652))) (q (q (w 0x12bc1d6858a8967 0x14562a1820f041a 0x224424583570015 0x112c1e784b91406) (w 0x109c42985b50e46 0x69410d85f90bfa 0x3c421087250dc2 0x1454396856f0e42)) (q (w 0x83c39584b30d86 0x27fc4b0400b92c2 0x1b84107872b0e3e 0x145638f800b0e2a) (w 0x64a46bca170c81 0x192c327880d0cde 0xf3c24484f70b72 0x1c8c37087250896)))) (q (q (q (w 0x1a9c38c89630842 0x83c395850b0e2a 0x15c439683090a0a 0x2e38f800b0e2a) (w 0x2e00585150e39 0x1c9c38f83131201 0x273c395400b8016 0x39c3f54193841e)) (q (w 0x236e18f85048a2b 0x69422589230661 0x10a421387270e46 0x1cac07884210e4a) (w 0x2c25986c3041e 0x203c39248ed8dc2 0x142c21384210e46 0x13e4407c20f0e56))) (q (q (w 0x160c39689250e4e 0xbc447687150ae2 0x23b637083a70016 0x1b0c07881a512d5) (w 0x1c7416486e10966 0x1c9c00588ed11b6 0x248c4a087149247 0x1a1e343852e9247)) (q (w 0x1cb449280f10a16 0x1cac2c1856d0e2a 0xbc425986c3041e 0x248c4a0c3a70016) (w 0x23b446d871d06a6 0x236a476c20f0e56 0xd4c38e89238852 0xe9c106858b1282))))) (q (q (q (q (w 0x2586107872b0a86 0x23de164835311ed 0x123424380811275 0x19142a48095076a) (w 0x1a44347880d0b46 0x25ae1c284f90d0a 0x1c644b581930215 0x12cc36186a70e2e)) (q (w 0x258438a85830e4e 0x83c395800b0a16 0x1234243882892d7 0x1a144068549139f) (w 0x3bc06f81930216 0x1a9c38b871912d6 0x1cac28584b30d86 0x2c1c284f9041e))) (q (q (w 0x258438a85830e4e 0x64e40788da81bf 0xd6c50184b1076d 0x17fc322820f0e56) (w 0x100a407c1a50436 0x1ff24b0c4fb092a 0x4f421f844b022e 0x1ff6107872b0972)) (q (w 0x5c40789610e4a 0x171c2ed85b50136 0x17dc2fd85fd0fb6 0x1c540d280f10436) (w 0x1cb42b685710e4e 0x1b0c353871901be 0x23b4094800b0966 0x7de0ca81f681bf)))) (q (q (q (w 0x3c410a821b0762 0x12cc36186a70e32 0x203e4a087270016 0x7de10a81f70435) (w 0x1c9206fc0df0dc1 0x20cc31f848911ce 0x20ce39683a7075e 0x14ac210880b0d09)) (q (w 0x1cac24484b10e4a 0x1b82405c72d041e 0x239e38e81938326 0x27bc34b87cd11e2) (w 0x1cb427c88331016 0xdfc28783a70ae2 0x2504393800b059a 0xb36107872b0692))) (q (q (w 0xb3438a80f10d0d 0x1cac1a4850f06fe 0x2c25986c3041e 0xd262b88714859b) (w 0x202e10785330e55 0xedc49280f10691 0x202c3478645075e 0x25043938451055a)) (q (w 0x1b0c107872b06ae 0xe9c00582f10966 0x86c0d4880e8693 0x1a4434786010c8a) (w 0x1c9c25986c301e2 0x1ff437043579282 0x176c2da84030e4a 0x17dc2fd85fd0fb6)))))) (q (q (q (q (q (w 0xabc25884b503ee 0x1a9c38c83b70762 0x3c447681290016 0x250439384b30d86) (w 0x14bc27084d90a66 0x100e107872b06ae 0x110c0fb808105e9 0x18cc300821b0352)) (q (w 0x143c201863f0c92 0x14bc29984d909c6 0x1c644a0872706ae 0xd2400586a70e2e) (w 0x1b0c078820f0e56 0x83c395835b0966 0xbc4492819283ef 0x13e42c18727074e))) (q (q (w 0x7dc38a85710e5a 0x1c438e41938016 0x12cc36180df0326 0x1c447340df8692) (w 0x1c9c27c80df059a 0x15c42c1872d124a 0x1b0c1d381f70e2a 0x2e00582f10966)) (q (w 0xeb400589e30e41 0x16142c087150e4e 0x14ca005c00b0e42 0xc7c43d40df91c2) (w 0x7de0cd80de8327 0x23d2166c1251069 0x1404107872b0896 0xcc438a43498016)))) (q (q (q (w 0x18b43e885b50b72 0xf3c46e806d1242 0x1c8c392871f06a6 0x108418987210e3a) (w 0xd24192831f084e 0x83c39587270dc2 0x10a400585010a06 0x20a2005c00b0a02)) (q (w 0x265a107c38706fe 0x106428243318346 0xd5e287852e8693 0x14021d6c56f117d) (w 0x122429a44038ada 0x1b40494443928e 0x153441883b08127 0x12c61a983b088a3))) (q (q (w 0x12c2259c3cd07c5 0x218447844b181e2 0x12d63f087cd06a6 0x14b229ac6510215) (w 0xba22dcc50d0892 0x1412316c2cf0612 0x22443946498612 0x125c1ee85b68d4f)) (q (w 0x1c662b3886c8e2f 0x8c238fc5d70b31 0xd5a393c58f0c0a 0xf444e8435786a2) (w 0x1434222852c8e5b 0x202e29189b88ffb 0x1fe2407c771112d 0x142c47e47f98ee2))))) (q (q (q (q (w 0x20ce1ad86869063 0x14ba430c3611241 0x148c2af486d86a6 0x5442cc48738726) (w 0x7a43a041518c32 0x21ee0ec81dd0e52 0x96244bc19f0d81 0x9b415182a5047a)) (q (w 0x1a6450982f491c3 0x18f432f865b0ba6 0x18f2473c3850912 0x1224476c6850fb6) (w 0xaa4153855a91eb 0x23d627b88f4924b 0x160c3ce49418a56 0x160c3dd49618e72))) (q (q (w 0x13dc413496b8ae2 0x112c2858940932f 0x235e46b83b09283 0x246a4dcc44b1125) (w 0x1594280491b86fa 0x1cd42be878693a3 0x1ebc2c1873c93bf 0x16042c2873e93c7)) (q (w 0x1d142b6873e93fb 0x15e43a1496b92d6 0x15f43dc49ff8e7e 0x22524ffc9ff0b06) (w 0x1fc34c81c503c6 0x13e431e88e70cb6 0x14d44dc465b8912 0x4a41a345358896)))) (q (q (q (w 0x13ec1c2865b0912 0x1c442b28712868f 0x1a6649e87428cb7 0x1e0a1a3c2c9068d) (w 0x1eea44ac7870af2 0x1e72473c7b90aca 0x20ea506c7a10af2 0x764005898103d2)) (q (w 0x28461b0892e941f 0x18bc16f4a1380e2 0x27ea317c07106c2 0x112c2214a178896) (w 0xd5446b4a1d8a16 0x222c4784a2581d6 0x7ac249854a9117 0x206c29548f189ee))) (q (q (w 0x1f6c094863c9037 0x12e40f1866b0386 0x13dc244844b143a 0xaac00a825c943b) (w 0x10dc27a4a278456 0x112c4f889b89453 0x28ae033863893e3 0x150225bc657096d)) (q (w 0x9c413b843106e6 0x157c2ad81890952 0x1c447546578a36 0x240a516c2c906c2) (w 0x142c2a449038a4a 0x71c06981c2945f 0xb5c046830281a7 0x346068820a9463))))))) (q (q (q (q (q (q (w 0xba2416c82d12c9 0x24c402142e980c6 0xe0409c49319232 0x93c17e4139870a) (w 0xb3c3c9424f8606 0x8ac25943038f0a 0xbaa259c259081e 0x1640104a338472)) (q (w 0x18a61b0862880b3 0x9e2394c00b0e51 0x1c6c13c4a358ee2 0x191e2908646946f) (w 0x1c5a238c46708e1 0x27f44b04717883e 0xdee235837a92c3 0x4522e0c3d90b81))) (q (q (w 0x146437241158376 0x27a628789e88dcb 0xba2393c2230e4d 0xa7c09c42e989e6) (w 0x250e14f89428273 0xcba3fdc4f90ff5 0xa7c1c6432f8a32 0xf9e27b83e6871b)) (q (w 0x83a15ec00f0579 0xa6c49d420f853e 0x24ee15089ce8a33 0x1872415c9931055) (w 0xe40dc461d8446 0x122415941b7836e 0x4c13e80350c3e 0xebc02785990c1e)))) (q (q (q (w 0x314150800f0762 0x191443f81770aa2 0x1a2c31582dd0d1e 0xb2427c838505e6) (w 0x1a1440689ef0c66 0x3161a9850b0a5e 0x18a209cc2250271 0xda42a041b980e2)) (q (w 0x28141fa422584ae 0x11cc23089a885e7 0x11ac22e89a88c53 0x27f62c288c6939f) (w 0x152251cc2d30b95 0x17a20bbc54d02ee 0x133a2a4c4570242 0xb7a147c4d5051e))) (q (q (w 0x122442a4a3b858e 0x1e7c2b987b690ab 0x15bc39c4a3d8f7e 0x15bc3894a3f8e8a) (w 0x112c1f64a418e1e 0x2916285887e9487 0x291e37781a50f39 0x24ca2c7c58f0b49)) (q (w 0x203429c87f7047e 0x108413145398fb6 0x8bc52145a5864a 0x215444947f78246) (w 0x22b609488ac90ab 0x249628d85671249 0x243e15282a9121d 0x28dc499c1f30ef1))))) (q (q (q (q (w 0x9b415485110a16 0x28de1398275054e 0x1c6c07581e90429 0x216c2c1873303ae) (w 0x42c34886010852 0x292621484d49487 0xaa452187610b02 0x15b45244a438546)) (q (w 0xaa40b48a430ef2 0x9cc314843f0546 0xc7c010885682d3 0x11c40b446298076) (w 0x12020b4c76d04e6 0xf8413a826d1356 0x215e09a81c888e3 0x82c521c1350385))) (q (q (w 0x107449281d903ba 0xf840b4848108e2 0x10401f827504da 0x10452141698eda) (w 0x86a136c20b121e 0x2496300847181d6 0x1d843bc810b0d22 0x65c42d85810ada)) (q (w 0xec4538733036a 0x273c21187010082 0x5a43b2861508da 0x10fc3b6827304ea) (w 0x76c24041698dd2 0xa9c15489b484e7 0x5a60b4877084eb 0x15b401f81d704d9)))) (q (q (q (w 0x1042668583036a 0xaa43b8842309a2 0xec0b4876d0546 0x134c0ef81b4807f) (w 0xec15182a90af2 0x1dc40b4876d0082 0x3c41c286868077 0x1b2c3bc83530eba)) (q (w 0x100c3b087590626 0x141c46d88e1109e 0x28dc01f876d0852 0xec3ba40418ee2) (w 0x27ca01dc20d0082 0x7743994041946e 0xf3c020426d8076 0x10413687748083))) (q (q (w 0x1da4374803f0eca 0x6bc38084cd083a 0xaa43b8858309a6 0xec39982a302d2) (w 0x1064487403b8eda 0xd1c2138764807f 0x10843ae87590ed2 0x1d8401d8313063e)) (q (w 0x1de428185010b3a 0x260c3ac404184ea 0x86c2fc87cd063e 0x39428189570eba) (w 0xec0d2864d0d96 0x1d82020c0410e66 0x1062818041064a 0xec01f88070ed1)))))) (q (q (q (q (q (w 0xf34210840e82d3 0x28744f9876904db 0x1a342da81690eca 0x66c229835b0a66) (w 0xec15282a90e02 0x1dd428585850ec2 0x1042b887790afa 0x9b44f9416983b6)) (q (w 0x1d9415282a9146e 0x252c3ae426d807e 0x1d843bc80eb141e 0x9b43ba857b0aca) (w 0x5a439981a50082 0xcac259426d8076 0xa9415182a90842 0x1ffc365803f0eca))) (q (q (w 0x1a4434586010c9e 0x1c6c22585110a5a 0x1c040ef81d70eea 0x1ccc01f876504da) (w 0x7ca01fc03b02d2 0x302136c2a70552 0x3ac24582171412 0x17442da84b906b6)) (q (w 0x1a3415782ad0c02 0x238c08b81230d22 0x14444f989f10a5a 0x15bc3b0826d0e36) (w 0xf3c2258a1d0ef2 0x69402086ab0532 0xfc3b481690e66 0x27743ac426d8076)))) (q (q (q (w 0x109c42786290d96 0x1d9401d81690e66 0x253c3bc427584da 0x10413a87610ade) (w 0x1da40b48733034a 0x9d638d803b007e 0x20740df82d307e5 0x1d842b787788533)) (q (w 0x14cc25c835b0912 0x17e42fe87e10b6a 0x1f414c42a38076 0x12e424489328533) (w 0xd84299868d0b6a 0x1ffc36582990eb2 0x75c38084530546 0xaa4136876504ea))) (q (q (w 0x1ccc0d28041054e 0xec01f876902d2 0x7a441d896484db 0x1de438d80eb04eb) (w 0x15ec2b281d90ec2 0xfc3b4826d0eea 0xec0b48733034a 0x1c7c098403b8082)) (q (w 0x106229852c807f 0x84a01dc03b0ee1 0xec3744131834a 0x67c22989fa8077) (w 0x3cc0d4821a82d3 0xa8e2eb859e84db 0xba2152c57b0a05 0x21a43fa83a3066a))))) (q (q (q (q (w 0xa9e2798245060e 0x212154c5ed0c3d 0x9fc1da42e98b7a 0xcf427a427f8762) (w 0x91415387f50746 0x1ec43c983030f0a 0x136c227897c854f 0x147428f8a34867b)) (q (w 0xa3419a8a348747 0x1c5c20f82450fea 0xda41b88a34876b 0x10e01d804286d3) (w 0x1f2a1f9c03b0fd9 0xec44c446d8076 0x17b601d88588967 0x245a0d5c03b0355))) (q (q (w 0xec48c46158076 0x9e601d82788c53 0xeaa2d7c03b0b5d 0xec49843ab8076) (w 0x1aae26c88fc8077 0x1b2e39b84fb0e79 0x1e1a374c19f1365 0x1e82380c7890aca)) (q (w 0x1f0238dc5650ade 0x1e5a38dc71b11aa 0x15c43d1471f89f6 0x1c7c3da47338b0a) (w 0x1eb42b787988e3f 0x1cce3998a3e8eb3 0x10a3aec7550269 0x15741cf87618942)))) (q (q (q (w 0x28d21cfc6150abe 0x23ca3b2c36f06ce 0x21ba3b4c1b30586 0x8ec13c476d88ea) (w 0x1db61b7876c8477 0x118c3b8c47504f1 0x1e4c27d87b08eeb 0x1f2e4398a348ef3)) (q (w 0x1fb636e84f70da9 0x1c7c27b84f90f1d 0x1d1427c87368e3f 0x1b7427c86ce8feb) (w 0x21663f08926900f 0x10a42dc9f90a59 0x2240214869803e 0x18540e181c50266))) (q (q (w 0x1b3c27d86d49133 0x42601c8108914f 0x17e266805f099d 0x2ac054859502a1) (w 0x136426f81cf039a 0x21b626c886c89bf 0x1aae07588210d55 0x23562b6856f0f39)) (q (w 0x28d2060c0070181 0x28d2470c46b08ba 0x238e387847308c2 0x23f63e084f90f29) (w 0x243e3d184f90f15 0x245e3e084f70f65 0x24663dd84f90f21 0x3d607d80f50085)))))))) (q (q (q (q (q (q (q (w 0x24c6291839d0ac5 0xfea494c5211251 0x4401f446588ca 0x24ce18a8958807f) (w 0x1dea29dc53b0f7d 0x1a1a4b2c78909f2 0x13641a987e50a8a 0x10742c5468781e2)) (q (w 0x26024dac5050a06 0x7a44e7c9990d26 0x3ac285883293bb 0x20ec4c049f9870a) (w 0x7643878729032e 0x1ef2504c87b03be 0x78c5228a3783b2 0x260403f8729038a))) (q (q (w 0x18fc319880d0aa2 0x210c1c283550762 0x1d043df80eb107a 0xec22a8c32b0f3e) (w 0x3a42cc498181c2 0x68c2cf4a3f81ba 0x292607588329487 0xfde234842507ed)) (q (w 0x292e3c983230ef5 0x29363ce8a47129d 0x32e06581090415 0x17b2084c3811329) (w 0xe0605180a100aa 0xffc41c49958116 0x29461e789ea949f 0x2192504c0eb1411)))) (q (q (q (w 0x290c10d48658472 0x27264e48a3f042a 0x20c251fc1d70e21 0x1dc4ca4a438fc2) (w 0x1edc20b84cc94a7 0x10fc22987a90556 0x14cc43383b30906 0x20343f08645145e)) (q (w 0xece2fb85f90bfe 0x65c1d98817042d 0x75c38780eb06b6 0x1e4c50487bd070a) (w 0x290c34b43b394a6 0xecc39481e912ea 0x1e4c50485890f7a 0x15443d886f714a6))) (q (q (w 0xece3cf8741149e 0x253a1d5c08b0755 0x69450e4589834a 0x694075883a8d2f) (w 0x7a43c787910286 0x94c06580a49077 0x141404583ab038a 0x20ee41d86ec8197)) (q (w 0x204c37581a51129 0x180432280eb042e 0xe1443f869f0d3a 0x7a421080cb1076) (w 0x14140ec800b0a2e 0x154428185790a52 0x25e43f8469d8766 0xd1c39b47f180fa))))) (q (q (q (q (w 0x109c065873d0e76 0x1a744ff87350842 0x141429487f103b2 0x32e1d985510a06) (w 0x23e21a3c3cf13e5 0x154428285030196 0xf6c21e40cb8766 0x18f409680348d3b)) (q (w 0x109c15887990c3e 0x12f407480dd0502 0x18042d885b5042e 0x50c221869f0d36) (w 0x1ac43af879b0912 0x10840f48517034a 0x141450681d90e42 0xecc2a885290a06))) (q (q (w 0x23ec06587390dde 0x28a065c5510766 0x282051c077010e 0x28ea1d9c0870bda) (w 0x22c4ca82fd00da 0x16c606587be8887 0x712051c5510145 0x1b404e82df110e)) (q (w 0x109c3dd81a512e2 0x1e5c16488fb0852 0x3ac1aa82530756 0x1d143c485b10a0a) (w 0x32c37d85510f46 0x1fc447d409d8146 0x27406585510f7e 0x28e11783e8813b)))) (q (q (q (w 0x249a065c60110d5 0x76400543ab8fd2 0x106c1ec84768aa3 0x68c074821888ef) (w 0x13602683b68433 0x213a051c1230145 0x19dc2a545b18842 0xd6c1d545ed9276)) (q (w 0xa7c2a7463d81d6 0xe244c0454f8542 0x18ac51082dc8cef 0x169c00e469b8c9e) (w 0xe2449d469f8b26 0x21fe30482309077 0x8ca443c0170135 0x2141c2884d04fe))) (q (q (w 0xeae1b083aa84ff 0x20ec2a6489581ca 0x16a4312483b8a96 0x77c44b82128b53) (w 0x23e60ec86c2912f 0x1b3a4b8c09d0db1 0x20c4e7853d1182 0x14a40ec81070016)) (q (w 0x23064b8809d0da2 0x19141ac893f1075 0x113c28b880d0bce 0x17e42ff80eb0dca) (w 0x225c360800b0bee 0x1a8436381df03b2 0x1b4446086bf0da6 0x154244bc971013a)))))) (q (q (q (q (q (w 0x25c444b855183d2 0x23060cb86c0912f 0x1b3a4bac1df0426 0x76400589cf09fe) (w 0x25c42bc85510da2 0x225e04e88970dae 0x20de031883711a1 0x181c01a85131389)) (q (w 0x144e15986210c3e 0xa0613e82810d35 0x8a411183eb0e99 0x187e0d286f687d7) (w 0x2ca289c83b0a25 0x144a34dc21b108a 0xb9447789910446 0x1f342e380990a9e))) (q (q (w 0x17dc2fc85fb101a 0x23ba084c3b70212 0x114432085138f9a 0x26a228c3890cee) (w 0x17fc2e38645009a 0x68c45a404d8bf6 0x4221ebc0f107ae 0x17fc32280f108a2)) (q (w 0x3c44cc804d0213 0x19de1aa807108a3 0x614068484590f6 0x211444b406b80d6) (w 0x1c40f4845081a3 0x344005845186aa 0x1e7c068c89703b2 0x10a449d879c908b)))) (q (q (q (w 0x140405580250052 0x14f434d80db016e 0x14a4041854b068a 0x17dc40686b10e96) (w 0x65c10885f90b9e 0x1c8428b80e50dde 0x1c44ad869b83b2 0x34442281070aa2)) (q (w 0x1f92068c09d112e 0x1b643de86b18a16 0x241a422c09d01a2 0xedc15984550502) (w 0x166c31283530a16 0x233430485bd04fe 0x272419887ff113e 0x17e42e286410c56))) (q (q (w 0x20c425a868b0ede 0x7ac0f680710f7a 0x1b8213fc0f10d72 0x7a413f86df03ae) (w 0xd4c410892684ff 0x1bdc07881970f7a 0x34442286d904fe 0x23417e427f813a)) (q (w 0x18f436d428185ae 0x271a198c09d01a2 0xcc40f181c5018a 0xcc6068809d0db6) (w 0xcc2039c073110d 0x150c10682db0d62 0xd4c42c86408d63 0x20860eb87288dc3))))) (q (q (q (q (w 0xc4c47d484583d2 0x221e49c86ec90b3 0x167c2de808512cd 0x14bc34885a30132) (w 0x3c44c681ed0a16 0x266258838506a6 0x221c29787e301d9 0x1b8425883850132)) (q (w 0x1ac40f183530a16 0x150c10682db0662 0x3e007838e8133 0x75c36081971021) (w 0xb5c03581c48663 0x1e52035c08d11a2 0x8341d8838510b2 0x23344fb80f10a86))) (q (q (w 0x71403f807106aa 0x27436d867703c6 0xb6c068827f0132 0x1b3a04cc543041a) (w 0x83404e80c510b2 0x3a068c5290a86 0x17144d988cd00a2 0x1b41c284b50bf2)) (q (w 0x6fc4c684b1076e 0xd4c0f581ed0dc2 0x344028c7e501e2 0x3462858099022e) (w 0x344106854312e1 0x344285805081a3 0x86a028c099022e 0x173c2fd80b702ba)))) (q (q (q (w 0x1fc46685c50b8e 0x1c4407281c506aa 0x1b40ec81d70db6 0x78c0058117037e) (w 0x83404e8a3703d2 0x1ca42a1809900a2 0x162c28040d183d2 0x76433b86da82bb)) (q (w 0x1441068543013a 0x20ec36b41eb81a2 0x2dc41280250052 0x1b942e786d30a7a) (w 0x3ac1aa8083101a 0x41c2fb85f90242 0x77c4ba806d0d82 0x26408b82db037e))) (q (q (w 0x7ac005851701a2 0x1b1c02886db0d42 0x7b61068543013a 0x4241a281070105) (w 0x6fc03689a707ae 0x8342a1809d05b6 0x3440288099022e 0x1afa028c1eb03da)) (q (w 0x8342a1809d08a2 0x1b640f5800b00a2 0x1461068543013a 0x14602880d10ced) (w 0x142c0cb836113b5 0x75c3d0870701ca 0x1b440f4872103b2 0x8342a1809d00a2))))))) (q (q (q (q (q (q (w 0x77c44a87a08133 0x1b4404c889481a3 0x150c1068051013a 0x41c038869a8213) (w 0x34438381090f42 0x27436882db0132 0x1e7c028820d0a86 0x14602886ef00a2)) (q (w 0x26636181d70d81 0x2152068c1d9147d 0xea2084c121089e 0x114c36041eb88a6) (w 0x160448441ed83ae 0xd361a6852e84ff 0x116c014822b0515 0x1e4c123838d04b2))) (q (q (w 0xad422186b90ea6 0x85c05e859b0c4a 0x1ae428583a7032e 0x1edc15f83270ede) (w 0xd84482837d00a2 0x152c478848f0432 0x1a3c40686010c56 0xffc34286910d16)) (q (w 0x1094166870f0a16 0x5f40e142198f6e 0x203c24d84d302f6 0xdbc1b383f3146a) (w 0xa2e2bf83c30792 0x145c15ac1d90e51 0xe3e32c8792859b 0x284053808910d1)))) (q (q (q (w 0x1f72044c32707e6 0x22fa1ebc0890266 0x1dc1eb44438af6 0xf5c4f287b087af) (w 0x126e0cf8a1a88a3 0x15041e3851f0749 0x167e1b785408963 0x20b22dec80f146a)) (q (w 0x75c00587ef03d2 0x1bd428584530dbe 0x1a6e438823c8cef 0x1b5c36a86970da5) (w 0x7b44fd46978db6 0x6942c484890d86 0x7b636d86d70daa 0x1a5a05cc1a50171))) (q (q (w 0x1dc35f46b180ee 0x1ac602889e50d62 0x22604480390765 0x14419286b10d2e) (w 0x1bcc29a86f08767 0x45c1d986f90dea 0x7b21d9c6b1037e 0x67c4fd41ed9072)) (q (w 0x1bcc36f86770912 0x4940f686f90dea 0x7b635881bf0766 0x1fba151c2a3025d) (w 0x1ac63ff83b38fc6 0x27943d546c38a16 0x2c36180d10212 0x7b402881a5129e))))) (q (q (q (q (w 0xd1e1a387a68dc3 0x1c860eb870d13ca 0x1c8400581e91129 0x14437087b90a16) (w 0x1b0c3d746e183da 0x7b60f686e10f66 0x2c0eb81690dbd 0x14b4342880d0286)) (q (w 0x1bd4244850b0cee 0x17262e480948cef 0x7b437c86770de5 0x142c1d9821283db) (w 0x88c11483e28427 0x7b432c80508cef 0x7b4283805083db 0x1c42e487ee83db))) (q (q (w 0x48c2ca45c981ca 0x1c862c088be8dc3 0xa74150829f0ff5 0x14023f1c75b0592) (w 0x1fee2c087e58226 0xac2408c46f04f1 0x9c141801b0b52 0x24fc0b28145097e)) (q (w 0x17f42f385db0b6a 0x113c43585f90bf6 0x16a6090819703d2 0x20ee38685890e15) (w 0x7b60f68a0700a1 0x21563d285890f4d 0x152c008810d0545 0xa6c3ed880d104e)))) (q (q (q (w 0x27b434281a9032a 0x142c0858535143a 0xf7a008c4890896 0x1c445b410d8866) (w 0x205c109419581ca 0x1bdc0d281ed0db2 0x7b437b86c303da 0x7b43de81ed0f6e)) (q (w 0x39403880948353 0xa8e074821a8427 0x1b0e0d481ed10f5 0x1c3a413c1d90351) (w 0x139c171488783be 0x1db62b4876c85c7 0x132114c2290e59 0x153c2f6404d81de))) (q (q (w 0xed618383b481df 0x1b62084c19b0211 0x16a43d4454f83da 0x6a40f6888708a2) (w 0x2e42a78051074e 0x209c39485170d86 0x2e60f686f7095e 0x3be1a7835f01dd)) (q (w 0x1fb4403894b0db1 0x153e427879288a3 0x294a1c7c38f121d 0x20f452945a9862e) (w 0xc5c4ca45ed8a76 0x1cb618782a48d87 0x16a43c784210a9d 0x2e42a184508a9f)))))) (q (q (w 0x13e427b854e88a3 0x150c2f680b908a2 0x2e622880b909f2 0x13642a186b1122d) (w 0x114605c84af0352 0x1ac4089865902b9 0x136422884af041a 0x150c05c84af0352)) (q (w 0x6a427b86f282bb 0x1bb2228c15d095e 0x13e40ae84511296 0x2e20aec4af0352) (w 0x5743de84d90d62 0x57437b84af0352 0x2bb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760000004),(2,9887797121270665052173),(5,16711630906),(7,3173191286739758669840),(8,314474553264290111771061526568),(9,21878325319),(13,1188963496839159812),(14,1188972292932182020),(26,14351918195407746891782),(29,118210453422224),(31,30830486299435568262791184),(32,1711436586065731629),(33,11678236816),(38,11843246595064599838737),(40,1008876143438897217),(44,14026997897),(47,9445818464107210014865),(53,1144032515738517652),(57,10330559509787811454981),(60,120960776315033),(65,8117522257818525302908),(66,152837887868951),(68,123709554892948),(73,10330847735215691055112),(75,3791507817615253956627998588333557120564887568),(76,83566776385560),(78,1144037463540572278),(79,87971199090824),(81,13134536697925339521029),(92,572019280787808280),(94,14093884496544901898271),(96,25942680003083386751714930726305629449210267017222),(98,572025878663061589),(101,1950094376940445737),(104,12550373420),(105,1360031),(109,10478164997470417002516),(111,4612194984565083340848),(113,1261030437329993745),(118,1441187617638129681),(119,4259615215970149937168022764462480762962313222),(122,106114550341785),(131,123158188531864),(132,4685981958111746170921),(133,208915733127276),(134,130307564798179),(137,9298280537558256099353),(138,124825391170226766032961571),(141,487303957775041808860310075809663834783750),(143,10920688689159931633669),(151,1324083581899038754),(152,1441214007528112169),(156,4685950429615417294919),(160,10920657160113913798661),(161,14093884491596093202491),(168,65798611401359282513404559324264660998),(171,128654404575399),(172,128655344099495),(174,1134976932669726785),(180,4686036006805436899373),(186,17181909233),(187,14093884496544902397999),(188,14093884494344469569567),(193,16040427691),(201,140754200436949),(202,3136239260594484748310),(204,10920675176161690656776),(213,132503030833310),(216,9445818464105129156753),(219,131954281685164),(220,4612068869480053415958),(245,4686036006804966998061),(246,1121466134123159617),(247,14093884494345543311407),(249,140203706269883),(251,37783101313557162728202281),(263,2150175607069896720337866078683142),(265,1261054629270200342),(268,34804773343070815698169354897670425651503692234793),(274,9445872506202085826686),(275,129757876101284),(276,30529029805962833669701636),(280,1459212463857246212),(281,1459221259950268420),(285,1053968221517553861),(288,21878194247),(289,13503584176538450182190),(291,15436792007),(294,136904634474695),(295,1049460773398134934),(296,999917328870326409),(299,16980598910),(309,2150173131189928875084353894891550),(310,1441214009675620369),(313,9298226494919463764161),(314,38387564200831634362466336),(316,15705260236),(319,136905372786913),(320,14899937495),(322,1531270608053706772),(325,626472622171562601612238782617),(326,1044956624082018502),(327,9445818464106941358256),(329,1067470223769706644),(332,1157562008801550489),(337,175926222913553),(338,139104932864216),(339,76775940139514583164043348),(340,3006801),(344,1513262256791060496),(345,1513271052884082704),(346,2072634),(350,1764762774112797123438590556241924),(358,16979583099),(364,16779067611),(369,12544231877068844466196),(371,990910679707459780),(372,218258829721623),(377,71335183677956398759051412),(385,136353602519124),(407,15238541878790879404052),(408,792338148032957443159204634648),(409,124826092304153396034289690),(414,13134617770966043172905),(419,594280132240936084976028721193),(420,136904701681880),(421,1585320401255981088),(422,1711436586065551445),(427,25502392411),(428,1585329197751574560),(436,1139547060871864533),(442,138553499295956),(445,132506520928461),(448,118757524684948),(454,2576128491667288936085706539925510),(455,9371986438614105718870),(463,9445881521099398373520),(464,1008928926708973726),(465,139105067270348),(466,1144036915530088606),(468,4686036006805302992944),(469,4686035991409254187040),(470,140204444491929),(473,176480005865557),(474,9150670555078559719637),(489,126035018231859363464044579),(491,15503990937),(499,38387896287284599861264432),(501,1603406818917769252),(504,130307765665957),(505,123706736386201),(507,1139543212245663908),(513,140204444623080),(518,77078245412923037732814998),(521,1531277205727518740),(535,126035018195834416413818922),(544,12618104422856248696902),(545,139104932864153),(550,125359158362309),(562,8671001163216125796516),(566,9445872506202757030113),(568,175928370536496),(571,139103724937389),(586,31133492715770148257054724),(589,13577312605488040910893),(596,1080995317913796782),(597,76775645036654204836135110),(598,1144045712696983726),(600,42540448223625630260994933500086059166),(601,132504104607902),(602,1878069770600488980),(603,292188005484523999757662289990),(623,427414426701352146653973307571584964280324),(626,4612172462718655553572),(630,1603340297994346537),(639,140754200436951),(643,16712081633),(649,1878068670753316884),(650,1585335794821480473),(652,2292174757820739162940200003551238),(659,1148550411903049915),(666,4686036006804967432228),(667,1261090910939324436),(668,8377170021392622178190477824417893),(669,139654621479031),(676,37783433323401100503883788),(680,1139547603445751871),(683,9482774990553374834841),(708,4685981958109330366505),(711,1193490187418648580),(712,14352044320389790793794),(713,1769950939722072068),(714,1787965338231554052),(715,386576056485764172289083108724077131513860),(716,14610172612439680614406),(717,15089787958356128956422),(718,17181909217),(719,9445872513899808170189),(720,3514709),(721,3547417),(722,9187519003930297663624),(724,16711868569),(726,3219725),(727,127006546272400),(728,16711999641),(729,14462598659850004201478),(730,3481969),(731,1071984270166999255),(732,208915598762029),(734,633901773896694388112871923930),(735,1720444884832141391),(736,129757876101325),(739,3449113),(740,4612235504315533565974),(741,120960776315090),(742,3350811),(743,3416349),(744,3547421),(745,3514711),(746,1603343596932341796),(747,3252519),(748,118780688316700323622436870),(749,3449129),(750,139647976980564),(751,3547433),(752,3219755),(753,262463237744553761434945765380),(754,3350827),(755,3416365),(756,37783433354926297895436300),(757,3547437),(759,3383611),(760,14021056788618216644628),(761,3350847),(762,1130522268021661844),(768,3547457),(769,3219781),(771,14499618272979467206722),(772,3252549),(775,3252551),(776,11678310503),(778,17114325136),(779,14611532742963090800706),(780,14610298737421724516418),(781,15053020595190753755202),(782,4605269960899894192796785081211342289048223748),(783,136347025678385),(788,12953575568),(789,3449173),(790,1121517267924459668),(791,563009332754137113),(793,3383639),(795,140204444418241),(796,140200283291802),(797,137454725931218),(798,572025878662881342),(802,3514721),(803,1148547663124029610),(804,136904768676053),(806,17181909145),(807,3449189),(808,3121509),(811,633902378470248625024712556756),(812,16711999713),(813,9482747944760381505580),(814,7464758664006427665808352386351120),(816,10478313637151122866196),(817,13134590743870720811049),(819,139102448681024),(824,13577312604387119833129),(825,139104932790465),(826,1745060),(827,195720318328899),(828,15237560108916392214578),(829,139103522553920),(830,102767181178441357364731929),(831,1711436586065731685),(832,13134568225872583958569),(833,12961311744027297408778765592730583044),(835,38388006994764591360647193),(836,2040023),(841,3137857),(842,15436619926),(843,5111761500860724957122414715936792),(844,9482747955755497783360),(845,9445872513899271192773),(846,9224444023324234522794),(847,19948751916298462174429188),(851,17114063001),(853,563015380873257008),(865,136903627317396),(869,1035945574925262912),(880,119989614136314952797143046),(882,15237582615369187237947),(884,11806425167262682292249),(896,9482747966750614061140),(907,132506923622615),(908,1148557009375518910),(909,1157562001888608352),(911,139653413519479),(912,136905372737689),(915,3099395315890317737988),(916,1523770),(918,139104932864215),(921,1157562001888378944),(938,1153061709118038183),(940,9482747975546706886752),(942,1153061709118488743),(944,1148550412170936464),(946,1139547060871897309),(948,77380144830936419401212049),(950,1148557008570163405),(952,1139541013557977306),(954,139104127590618),(956,136354878636151),(993,1031445275444158674),(994,208915598770235),(995,1135036313546424524),(996,262470492037476332791580901380),(997,77380661411835224602017982),(998,3416405),(999,1445706063625732116),(1000,3481957),(1001,3166831055063687135480226230592248869193646086),(1002,2398292924906760044552),(1003,15302230164),(1004,1884309),(1005,3383655),(1006,1360025),(1007,140754200207513),(1008,3416445),(1009,963840147433627727),(1010,9445868009742907645977),(1011,2924865),(1012,209461327675424),(1013,1585335794821480480),(1014,1144040759390822424),(1015,208915598884949),(1016,1139547609419653273),(1017,175926223028249),(1018,1144031965982154816),(1019,107599010140682712871411717),(1020,1139547061073256666),(1021,76171514199761558939803673),(1022,208915598762085),(1023,1441214007527940121),(1024,1441187617906696217),(1025,16779067605),(1026,12987079838376689066016),(1027,1144031963297800216),(1028,16712081601),(1029,140202900938967),(1030,3383679),(1031,1139547061341757658),(1032,1139543212782600410),(1033,1585320401457291329),(1034,1556633),(1035,1253439),(1036,16980574272),(1037,1661896990164615260),(1038,136904768659609),(1039,2892097),(1040,1417274),(1041,140754200355045),(1042,140754200436965),(1044,2150158270771006118235229424582662),(1045,61146779985817524696903957444972232710),(1046,14056991003448674074683),(1047,140754200223957),(1048,208915733127265),(1049,563017030140936224),(1050,1343641),(1051,15436800149),(1052,1884313),(1053,594280738437862327375974727721),(1055,1157541660923265108),(1056,14295449750),(1057,14563876948),(1058,95116279160895),(1059,16711983320),(1060,38386973832963681820303392),(1061,16711983257),(1062,1531271707766587412),(1063,16712007833),(1064,990912329042010260),(1065,3416421),(1066,594280740503897682873300770857),(1067,126456589303958),(1068,9372081033454781391040),(1069,4612235519711716933680),(1070,9445872513900143747292),(1071,1607853794636169308),(1072,1531292598621872148),(1073,208915598639163),(1074,125908578640020),(1075,1711437685778587693),(1076,95668116070537),(1077,1441187619047579689),(1078,1711436585864274005),(1079,1153061709319864540),(1080,1153060609606656197),(1081,1153061707440677054),(1082,633893310309008307953238999184),(1083,1148557009912398040),(1084,1441256888481480736),(1085,139104864952383),(1086,17114292374),(1087,1787975236655292420),(1088,9445881507353757991062),(1089,9445881521098324631742),(1090,9408979025751650787518),(1091,16980574252),(1092,1062977070778040533),(1093,14056981987452118515732),(1094,1720444882952634419),(1095,11585127269531094761514),(1096,13577312604388260847633),(1097,1603340847884836900),(1098,4686035991409254187033),(1100,140203235942544),(1101,990910679573217485),(1102,1085496718383685828),(1103,1261030437799796741),(1104,127008962683044),(1105,8449599696438547857613),(1106,37783433354953237272592409),(1107,1035945572240908312),(1108,14021128846213328445476),(1109,127008962699430),(1110,14429659175),(1111,1603349094557589540),(1112,114861087508179586625798180),(1113,2629913),(1115,19647332181193240051105812),(1116,10920981434130827100196),(1117,1121518367436087494),(1118,140754200355029),(1120,6346364544236862644248),(1121,14429962393),(1122,11806425167262682259481),(1123,140754200305877),(1124,8781695141207789469911),(1125,1585320401323032601),(1126,10330613566177009647636),(1127,139654956302380),(1129,1531345375045648404),(1130,1157565308677783648),(1131,29319919527918515347783700),(1132,139104932921537),(1133,16712007893),(1134,5460799255151855288412),(1135,516135),(1136,1117025214645706970),(1137,1117025214645616684),(1138,140754200305879),(1139,9482747982143776850032),(1140,562996688168902681),(1141,37783433354950489835978772),(1142,14056950469402760618022),(1143,1531291499445788692),(1144,14093884496543895527471),(1145,77380144830936419401334960),(1146,14056991003448674394150),(1147,4612235510914080219156),(1148,139098421936152),(1150,1144052858179518583),(1151,208915598680123),(1152,16712081624),(1153,140754603065531),(1154,14093884498194169839678),(1156,140754200436967),(1157,176480005865580),(1158,9445881521099398504670),(1159,1144037465016688736),(1160,1080989263283986477),(1161,1531289300422533140),(1162,972895727750684808),(1164,1144046261109710960),(1165,12618577332155284381778),(1166,995415928669397190),(1167,139104932995303),(1168,1531274456680013844),(1169,16712081621),(1170,238050777505840),(1171,208915733127260),(1172,1153061708111863998),(1173,1085495068914647213),(1174,140204713124056),(1175,4612235508165166907412),(1176,1148548761561784510),(1177,15503909017),(1178,9445746397716005183696),(1179,9445881516150522347735),(1180,1761470),(1181,2576145827663652890332513010057222),(1182,1157564209166270528),(1183,11068532857727250366481),(1184,38388006967746293205270566),(1185,2576128492272046993798200480104454),(1186,1121527164602957990),(1187,14093884496544566927422),(1188,16711999704),(1189,16711999703),(1190,16779067607),(1191,4685981958109330366512),(1192,139098421985304),(1193,1153058409173860519),(1194,1080995317913796785),(1195,17181909207),(1196,15503917271),(1198,1531277205324840985),(1199,1080995318115123374),(1200,1157562000948854848),(1201,16711983319),(1202,1144031967324332116),(1204,1878054376632369177),(1205,1157562001888510016),(1206,292182262238213470250569220116),(1207,1121526065091354788),(1209,1445708812404801561),(1211,1761343),(1212,139104932831448),(1213,1441187618846269481),(1214,13134568224772871004201),(1215,69519654387539194675404820),(1217,1531277205459083289),(1218,277330608654923736974124138512),(1219,14499438111950129643524),(1220,1441221704109482009),(1221,12986944727638082101280),(1223,154485746286624),(1224,1531270607986597908),(1225,202317723459632),(1226,118761685459092),(1227,13208440776058035019814),(1228,175928370536510),(1229,10330469437794794242065),(1230,1603340847750127651),(1231,139100703686714),(1232,864785694038827049),(1233,9445818456959444811936),(1234,119989614136314952796913668),(1235,1441205211435089945),(1236,1135035763589218428),(1237,139104932995304),(1238,17114341542),(1239,10920927381589449711621),(1240,124826092412243085021896739),(1241,1441205211434975257),(1242,76776087826065418050273472),(1243,1531289300758077465),(1244,13134644792563942072356),(1245,774681262677172264),(1246,564532698138107373520033136656),(1247,202317723697231),(1248,193520556802127),(1249,208915598581819),(1252,119695462630055500400893958),(1253,11806353092075116109849),(1254,208915598770273),(1256,140204713124072),(1257,1153061708514549982),(1258,208915598770261),(1259,1715922041267961924),(1260,309519165702428369790238531609),(1262,572010484829003835),(1263,9482747966750479515712),(1264,140204444549313),(1265,9482747976645279006784),(1266,16711983329),(1267,4612235519709703151657),(1268,68725584339012),(1269,13134644785966536302633),(1270,4612235519711716933712),(1271,14093884496544365551703),(1272,4612235519711247114276),(1273,4612235513113841344553),(1274,140204712935634),(1276,572025878663061569),(1277,4686036006805437251632),(1278,136904298897601),(1279,1157562001754292288),(1280,9445881521098995515567),(1281,4612172457769041264672),(1282,1022435876964696212),(1283,16980582625),(1285,139104932864213),(1287,626472920196583321484281643040),(1288,563017029335531540),(1289,563017029335531545),(1290,11806353092076257017881),(1291,4686036006805437194288),(1292,17181909221),(1293,13577312605488040771629),(1294,4686036006804967432240),(1295,13023973340269211557975),(1297,17181909205),(1298,3579091735399373479956),(1299,1044943970637488137),(1300,137454994415826),(1301,140200283291799),(1302,4612235516961394171929),(1304,14899929286),(1305,1031443076219551892),(1306,136355147104460),(1307,16644530300),(1308,14765719765),(1310,1157561452132696160),(1312,1157548810836099116),(1314,14093884498192760496190),(1315,1080987062314213425),(1316,563017030140936257),(1317,977398777151930452),(1318,72543813890236556329361467),(1319,1253479),(1320,13134644787066249257001),(1321,14497276057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c0d4c9731429 0x13740d2871f0e5a 0x17e44b4838e88a3 0x7a422884dd0fe6) (w 0x13dc27c81d90e52 0x150c05c815d03da 0x1ca40f484511296 0x150c0f684f703b2)) (q (w 0x5721c7c0b902ba 0x7a4394845183b2 0x17b618689588a9f 0x1ec4228894f0e51) (w 0x2da358c38f034a 0x3bc49d82e5050e 0x15342a580e30716 0x173c3e685c703de))) (q (q (w 0x17e42fd8081101a 0x1fcc03888b70bee 0x2e428b81a501ca 0x1ca43a986b90f26) (w 0x4f4090888681df 0x13cc3d484150252 0x120c46482fb0836 0xc342a6854b06fa)) (q (w 0x17ec40685db048a 0x6940ae87f30bee 0x1ca428b80510172 0x153c358845101de) (w 0x21ec0ae40ef871e 0x17b43d8415d871e 0x150c1c7853b09ee 0x6a43cf41ef81de)))) (q (q (q (w 0x3bc26e815d03de 0x2e60d280b9071e 0x13e4376894b0de5 0x1bdc05c81ed09ee) (w 0x10ec1ef40b98172 0x1ffc4dd821a81df 0x2fc007415d81ca 0x1e5404586da8353)) (q (w 0x1fb4461871e83df 0x1b5c13f86d88717 0x14ec13f8918871f 0xe2e1c5838f1186) (w 0xe3e26c8a490da1 0xe3c4618a490f15 0x7be0e281ef09b2 0xe3e0f688170db1))) (q (q (w 0x7ba20ac8150db1 0x2e42a1838b03b2 0x1ca42a284f903c6 0x1bda0f7c38f03d2) (w 0x32e3f786910196 0x32c1c5c1d70e1d 0x28dc0f781ed0a16 0x11541f140cb83da)) (q (w 0x8643d483cf045a 0x1534478848f071a 0x1bdc406864f0a96 0x1fbc07486850d16) (w 0x1d4c35c80b90756 0x1ef40f687b10db2 0x7bc394851703da 0xb1c50840e98196))))) (q (q (q (q (w 0x82c052839904a2 0x26540c2806d07e6 0x22c4618311038e 0x150c10680e90f26) (w 0x1ef428b86d900a2 0x3a6065872903da 0xa2a10cc3d700a1 0x15341be82bf064e)) (q (w 0x1bdc43585f7101a 0x1b6405c87b700a2 0x3a4443851703da 0x7bc06587290432) (w 0x1e42065c1ed0db2 0x2402074c6d70b52 0x8663f6871f062e 0x180403583310d7d))) (q (q (w 0x21b4497869100da 0x201c36d86d106a6 0x213c26e84d9041a 0x3a410c841d04fe) (w 0x13e40f780b90a86 0x247c10c406b8196 0x2e42a1806b01d2 0x294a035c0cb09f2)) (q (w 0x1b6429d80e9862a 0x1ae2a180cb00d6 0x19d2065c48902d1 0x32c3608169824a) (w 0xffc29486970dae 0x1ac36686d91246 0xc7404441ef949e 0x21c1c0425180fa)))) (q (q (q (w 0xfa4328852e84ff 0x9443c2428b879e 0x196418f89b48623 0x1b542948543041a) (w 0x7bc03586cd0db2 0xe0632c87808663 0xe0403e83290111 0xcc40f7806b0622)) (q (w 0xc4618b8a4a83df 0xc2c52943818a06 0xe043c2838d8a76 0x7bc04e858b09f2) (w 0x14a40358543041a 0xc444da41ef8662 0x1c8404e84f90432 0xe3404e42198a86))) (q (q (w 0x7bc10c878504a2 0x150c10685290662 0x9d447c41ef80d6 0x282c36881a501d6) (w 0x77c4608a0e84a3 0x15e441786cf01d6 0x282c36882510dae 0x1b3c0758a0e84a3)) (q (w 0x18b2188ca0b0da2 0xc44184807b12f2 0x1b5448f86d7034a 0x1b3436c86db04a2) (w 0x222128c06b03de 0xca4221878700fa 0x150c10684f7013a 0x1ecc210881c8113)))))) (q (q (q (q (q (w 0x7bc12880890f0e 0x16a44b2408980d6 0xc4419187f08623 0x8340448443013a) (w 0x226128806b0a86 0x27203cc36d00f1 0x150c185831d0a76 0x14ec03c809c8617)) (q (w 0x1e143de830b14a6 0x8340f782510112 0x4203cc06b0a86 0x1e435f401189ee) (w 0x4421086f28113 0xa6437882190dea 0x14a437587df103a 0x1ac0448079041a))) (q (q (w 0xc8c3f886f88023 0x1e403580110dd6 0x4603c86f70112 0x113c43587e707d9) (w 0x68c151406b8242 0x2262bf885c80f3 0x142c225890b0ffd 0x1dfc375878303df)) (q (w 0x168c04942198f0e 0x249c115869105d6 0x1f52049c50b0516 0x19643d74251832e) (w 0xa2e05c81ed09ee 0xe2a151c46b07e9 0x942185c21b032e 0xdf414042518242)))) (q (q (q (w 0x243c0f6877c8503 0xc8e07888488623 0xcc63c889dd0f39 0x1e3c4d386930285) (w 0x65c37b43818f16 0x9d60cf82748717 0x732191c1e90645 0x2140a385bb130e)) (q (w 0x22340e7400f801e 0xe3628b80a90712 0x44283828b0431 0x86619282a513ca) (w 0x219c06586590f49 0x8ac2d287b28197 0xfb400a82ab0912 0x48412884bf0936))) (q (q (w 0x32c3d586f9089e 0x16d42fc87e110a6 0x32e0cf821b0bfa 0x196437a83470f5d) (w 0x141c06587b90a16 0x1c340f786de8197 0x39406580d10e12 0x32e0eb80110a0e)) (q (w 0x1e92068c15b03c1 0x1f840a1867f1292 0x26242fb85f9101a 0xa2e19285170022) (w 0x20340a189490f65 0xc9414589890bee 0x50e06587290022 0x227c11889a507d1))))) (q (q (q (q (w 0x1adc3a887af079e 0x17e442980e50f4e 0x444c485fb0b8e 0x186430286590dea) (w 0x14b41ab84550b22 0x26242fc87e10ffa 0x1ee43a8876b0f4e 0x32c39485170286)) (q (w 0x2794008850705b6 0x26ec4a740cb8432 0x281c06541438b12 0x866285867e8197) (w 0x150c0f68687121d 0x1df44fc877a8517 0xa2e06580110516 0x150c3c388fd03d9))) (q (q (w 0x1414145c3130516 0x150c106858b0852 0xa2c28142a58196 0x10a446d828b854a) (w 0x150c065820d0b16 0xa94511828a854b 0xa9618f88468517 0x244a188c5430621)) (q (w 0xd143e681ed00e2 0xc8c04185f90ef6 0x15443948107134e 0xa2c294820d03b2) (w 0x32c18880110122 0xc460cf86f483db 0x50c1c083230f35 0x1ca421484210662)))) (q (q (q (w 0x7640ef85050aa2 0xc7c14580cb0022 0x29343cd414383da 0xc4c28284290842) (w 0xa2c0ec87290286 0x9d437941ed8196 0x153213ac6df0dea 0x17dc3d7880d09ee)) (q (w 0x20ec42a89a700d6 0x92c45d837d04ea 0x14f404182e70456 0x140c21384290842) (w 0x50c18985290a0a 0x24408380e503be 0x7a410680cb0022 0xa2c0ec87290a2e))) (q (q (w 0x13cc2e5406b83da 0x97c02c82588197 0x1fc04940598472 0x4a409b813b0392) (w 0x24e27b83cf080a 0x16209dc23504f1 0x4202cc31f084e 0x18041854143912a)) (q (w 0x7b607287ef0d22 0x1bda12fc2c90c5d 0x440f4872903da 0x1e140a1806b0a16) (w 0x1bda0a1c06b0f7a 0x1a4430080111002 0x7b603587bd10ce 0x1f8449383451471))))))) (q (q (q (q (q (q (w 0x4407282150bf2 0x1c3c42287bd0632 0x1ea40a1806b03da 0xb4c3e141ed80d6) (w 0x9d62298533068a 0xc64145c07b10c9 0x1e4a0f6c1ed0286 0x1e7c3de830713f2)) (q (w 0xb9e0a1806b03da 0x24c51c83b50f61 0x27244d9860f0482 0x7bc3ed86010f6e) (w 0x1a1434887930606 0xd6c41889f90dee 0xb6c3b786b903c6 0x440f6879f01e2))) (q (q (w 0x1ac17381430f7a 0x1ef40f6879f0c7a 0x24e03587a900d6 0x14cc21f807b05e5) (w 0x9d43db842506b6 0x65c4d985f90fc2 0x7a439481d70e1e 0x8e43de81ed0f3e)) (q (w 0x50c04982e70dee 0xbaa0f4c01100d6 0x291418181ef80f6 0x7a44d385f7101a) (w 0x1e7c16d801105ce 0x8e403587bd03da 0x2892049c1430126 0x1ac43d41e980e2)))) (q (q (q (w 0x6437b41ed8126 0x18741e98491057a 0x1ca4142834f045e 0x7641648921109a) (w 0xb343c9853b0a96 0x1ae43a98543061a 0x1f3440680710ede 0x1e7c4db805084eb)) (q (w 0x171c04d809504ea 0x17dc2fc85fb0f9a 0x440728071042a 0x1e140f6806b0126) (w 0x10ba04ac06b0f52 0x8a40a384470922 0x266c03982bd0c3a 0xb84142832f0426))) (q (q (w 0x17ec3e683d30b8e 0x65c10885f70bf2 0x1ac3b786b90ea6 0x4403880e50592) (w 0x77c394870f0dee 0x1ac04982cd03b2 0xa4215826a80e7 0x2cc05b8a350156)) (q (w 0xdbc1b3892101b6 0x1d4c1be83c3068a 0x173c1d380710ede 0x25643d8426b8f9a) (w 0x9d62a184f70a76 0x9ac2fc838b0421 0x9ae15f857f01ca 0x134c2a0851d0959))))) (q (q (q (q (w 0xe4401c805b101e 0x15fc1e183cb10ea 0x940148096850b 0x2dc06d832f0926) (w 0x173c3e685c70aa6 0x17dc2fc85fb101a 0x28d4215838b0422 0xa141a2836f06ce)) (q (w 0x1cc3c989590f62 0x1dbc0488543041a 0xb3403880e50f52 0x1c3c13582bf04ea) (w 0x7b40ec872903be 0x1e1405c87b7012a 0x1ce008806b0126 0x1e14039827500a1))) (q (q (w 0x12c2039c09500d6 0x1f34105893911a6 0x6d42fc803700b6 0x83443d81d90422) (w 0x4403880e50a86 0x59c266817f0316 0x8ac1fb82bf09ae 0x11a42bf846d07ea)) (q (w 0x1e1405c87b7084a 0x16e049807300d6 0x1ec41be82451461 0x137427b853b03d2) (w 0x150c02d879f00a2 0x14603587850022 0xdb4278889b0745 0x32c401405b8632)))) (q (q (q (w 0x14402d831906da 0xad202dc06b0126 0x1ac183879313ba 0x1532039c09300a2) (w 0x1e4c15384f70502 0x17dc28b8323101a 0x21ec0ec82150e52 0x14416d80110a86)) (q (w 0x1cc035879f0126 0x1ac3cf801101ca 0xd9c044401180b6 0x142c3b940518a3e) (w 0x143c1a6405b8b7e 0x172427181b880d7 0x1f343f085f080e7 0x1c1452088828113))) (q (q (w 0x14240eb87130e0e 0x14ca04ac7e10fde 0x220c3c9409788b6 0x5fe21c81568197) (w 0x25a0f4c1830ab9 0x1abc414409786ba 0xbe428141ed8e92 0x12a2105c1c50abe)) (q (w 0x10241d0842904ee 0x1574280875501aa 0x9ae0e181c50abe 0x78c0e2807f00e5) (w 0x9d6204875c80e7 0x157c2ae839b0ec1 0x6ac26942818ae6 0x28d413d88288357)))))) (q (q (q (q (q (w 0xa163a986b90ede 0x1caa0f6c75b03d9 0x2ca153c51b0a4a 0x7643ca42bd86aa) (w 0xb36394807312ee 0xb8608383750105 0xb9e03989770f29 0x452105c5650415)) (q (w 0x173c3e981190256 0x1fc10985c30b8a 0x1c3c03886f710ae 0x203c43781df068a) (w 0x1ec40228039073a 0x159c38c839f0abe 0x1d4c35c87b701e2 0x2214105879f0ede))) (q (q (w 0x204a08ac01104ae 0x4f208cc55f06fa 0x38c0d4413d8242 0x1c41aa82130166) (w 0x17ec2e785c70dee 0x1dbc4d980f10bf2 0x454105861f0f3e 0x7940088257110a)) (q (w 0x38e17382cd03c6 0x14041dc84c10a81 0x15742af826b0a06 0x77c1f841158ace) (w 0x18c1dc81bf0a82 0x9ac28185010abe 0x1e4c031c565038a 0x44173825701c6)))) (q (q (q (w 0xd6406040e383c6 0x2dc17286e904da 0x173c3e685fb0c86 0x84c1aa85c50b8e) (w 0x1fec135420b80e2 0x9ae03981e30ada 0x1c6c2ae82750a01 0x22cc37442758386)) (q (w 0x1cc0eb87110426 0x1cac0f2820a859b 0x1ee413a80f1059a 0x443b986bb04d6) (w 0x1ef40f181c500fe 0x44c201420b80e6 0x4438d87e484d7 0x9b4060427580e6))) (q (q (w 0x17ec05b82e50dd2 0x17142e385cf0f9a 0x3c4038821306aa 0x9ec13587b904ea) (w 0x148415389a903ca 0x71403f820b0a46 0x38c17881e30f7a 0x30603987730d76)) (q (w 0xdf4072807112d9 0x1c6408a855f0ef2 0x95c16482f10ace 0x18c3db41158022) (w 0x78c0e2807f022a 0x456008825705e2 0x176c158866f0975 0x15043d4843f027a))))) (q (q (q (q (w 0x95c13d836f0eda 0x4d2105c3a70022 0x1c3c1058a351252 0x1142cd862503be) (w 0x1dbc439839b0086 0x1574241855f0d72 0x4412b87550252 0x207c08c420b8dee)) (q (w 0x9ae00882571366 0x18c30f820b0391 0x1ea2105c01104ae 0x214c1ec86f7067a) (w 0x1a42e2877909ea 0x82c03f821312da 0x9ac3cf81df0e1e 0x7940f380e500e2))) (q (q (w 0x157c1be81d90e52 0x95c031861f0592 0x4540f182f10022 0x17e43e6898280d3) (w 0x15a43cf861f1366 0x4412b806300d2 0x1a60f1811505e2 0x30208ac75d0391)) (q (w 0x21ba034c0e300d2 0x6a2060c36f08f6 0x84c05980b7008e 0x1c407285a30ba2) (w 0x11e03885a30136 0x2ce07280710165 0x1efa071c2c70f9d 0x1e5a0d4c0690022)))) (q (q (q (w 0x796034801112ee 0x1714135c7cd1241 0x78c0e2807f0426 0x84a0f2c07103ca) (w 0x7142fd807f0b8e 0x239c0ef87130dd2 0x1f040f1871b0af2 0x6a4008807300d2)) (q (w 0xd542ce87a280e7 0x440d4806903ca 0x12d43cf406980e6 0x10dc4a640738f7a) (w 0x7963f4852c8353 0x9b623584250999 0x100a13ac2050385 0x81c09a42a78852))) (q (q (w 0xa020e3c1c5038e 0xa0651a86150a42 0x452166c573126d 0x814292855f1236) (w 0xb9e1ec82d8822b 0xbf2179c3b30429 0x11bc2cf4303861a 0xc8e22f86468617)) (q (w 0x542197c38b0e1d 0x54616f82cb05d2 0x73406d82130f9a 0x17ec2f785cf0b8e) (w 0x1c403485f70bf2 0x93a174c51106c2 0x135c16b824f811a 0xa5417482110316)))))))) (q (q (q (q (q (q (q (w 0x1ae40728069059a 0xe5c17887530ede 0x1ca41cf82c5008a 0x9ec3de8883040a) (w 0x63c001859685af 0x11c108809b016e 0x18c430085a30ba2 0xb5c27581bb05be)) (q (w 0x1c4072806904f6 0xd843a9876f0d72 0xe7c02282f10f7a 0xb5e44182050e52) (w 0x1f8405b82890a61 0x3942fc82e90b9e 0xba6288836100e2 0x93e0c5824f09ad))) (q (q (w 0x17bc023816f0399 0x10fc29886850d22 0x1a41748211049e 0x1d4c3b786b901ca) (w 0x144402282f106c2 0xc0a023c7bd0e52 0x11c27581b900fe 0x1ef416b8a3505aa)) (q (w 0x220c102839713a6 0xa12023c39f058a 0x36c298816f085a 0x173c3f08211039a) (w 0x171402282e90bde 0x10c27582cb0b86 0x23c25081b90426 0x1a4440856100fe)))) (q (q (q (w 0x1dbc35c807101ca 0x274c17883610ea6 0x1ca42918509072e 0x6c40f0408f8a4a) (w 0x83404786150ab2 0x148c51a85250f7a 0x11e023839713a6 0x189c31982c90229)) (q (w 0xd8403887931242 0x1edc02387790f7a 0x19e40dd8596811f 0x2ac475849502be) (w 0x9ec04787290a22 0x189c3a9876f0d72 0x84402580b30592 0x26c00180690c02))) (q (q (w 0x18c42e880b70b46 0xd8403887931242 0x11c3bc80e50f7a 0x1f2a047c7b10f6e) (w 0x26c206dc527040a 0x57c1448597092a 0x1ca428880ab11d6 0x1de43d8808f01b6)) (q (w 0x189c3a9876f0d72 0x84402580b30592 0x26c00180690c02 0x18c42e880b70b46) (w 0x1edc02387931242 0x3943de836100e2 0x134c21f88ea811f 0x185439482c50a22))))) (q (q (q (q (w 0x23c24e855d040a 0x1804108818b0592 0x11c3c989210c62 0x1ef41b080710f6e) (w 0xd2047c06901ca 0x6ec2d581cd02de 0x57c14485970056 0x142429288eb0e52)) (q (w 0x2dc0258003011e 0x168c2e882110136 0x18c404085ef0c02 0xb2449081b90c4e) (w 0x1ef41b080470f26 0x1ae403880e500d2 0xd63db87530ede 0x274c2de83670599))) (q (q (w 0x1a6c12e4047872e 0x185426084c500aa 0x21cc43789a30ab6 0xb6c1b380510726) (w 0x17e2025c047048e 0x62c028c21104d6 0x1264162834509a6 0x203c2de82810a82)) (q (w 0xc2c03880e500d2 0x4412b80470f26 0xe4c486804a808f 0x1edc01a8257008e) (w 0x102c40540358022 0x129c2ae40479462 0x11f2025c0430c2a 0x814065405585ce)))) (q (q (q (w 0x14443e687291242 0x85417985f90a12 0x39403487bd06c2 0x38c27a408f80e2) (w 0x2ce387819f0422 0x156c10381a90951 0x95c2578397110a 0x32e0088035011e)) (q (w 0x12bc254816d0415 0x36e00882570aba 0x20406d84a510ad 0x157c1be896d00fe) (w 0x95c03880e50aba 0x1de40088035011e 0x36e06587930592 0x26c117811d0d3d))) (q (q (w 0x171c42686631126 0x17e42fd87cd10a6 0x1ea4387819f0422 0x394034876d0182) (w 0x1ae401a808f00e2 0x32c3c987b10ea6 0x38e06d8615008a 0x122c31085b50cb9)) (q (w 0x84441486070bfa 0x2cc0cf834f06be 0x10ac23384330e1e 0xe4c4b68a350102) (w 0x1c4072806906fa 0x1ae40088257074e 0x11416487530ede 0x156a040c43f0c2a)))))) (q (q (q (q (q (w 0x10fc071808112be 0x23c12b84af10de 0x1e4c3d88011006a 0x36c10380cb0ef2) (w 0xd1430f80508103 0x1a406587930102 0x20601a807101ca 0x32e1cb82bb1269)) (q (w 0x185406580471469 0xe5c2ad84a3110a 0xe5c2ad84a30eca 0x8a44be86f6808f) (w 0x2484426834f045e 0x8442fc87cd10a6 0x9ec060870f033e 0x11c3c9876f0d72))) (q (q (w 0x1a407280710102 0x21bc21f801104ae 0x3063d48035011e 0x4c00e833d0881) (w 0x171c426809b045e 0x17ec31987cd10a6 0x18342d385f70bf2 0xd7c0cf86070422)) (q (w 0x119c059870f069e 0x30451a842b07ba 0x1fe402587a9008a 0x1dbc1be83930736) (w 0x11c3c983ff0ea6 0x1a407280710102 0x23c437801104ae 0x1db40604013806a)))) (q (q (q (w 0x77c02a401d811e 0x156c251801d146a 0x204257886f0026 0xd4047801104ae) (w 0x187c3e782108027 0x1e4c1648013068a 0x1c40728069008e 0x4401a808f04ae)) (q (w 0x17e44cc40138102 0x1e7c038806900e6 0x740ef832e803b 0x3c15a40358026) (w 0x2142dd85ad0056 0x84c05f8287000e 0xaf405b88ef05ca 0x17bc2e787cd0b8e))) (q (q (w 0x8442fb85f90bf6 0xbc41cf8045006a 0x1ae403880e500d2 0x1e7c1aa87530ede) (w 0x44009801d04ae 0xd4028400f8f6e 0x394034800f0f26 0x4c3cf835500e2)) (q (w 0x1840ef81b6801f 0x46400a82ab0c2a 0x2dc04d83b70046 0x17fc2e785c70c8a) (w 0x12bc10a85f90bf6 0xd5400e8257001e 0x39403480110f3e 0x244009810700e2))))) (q (q (q (q (w 0x15cc039400f841a 0x81404a40138ace 0x14cc490872908a6 0x15a43de83611386) (w 0x1f843e68011074e 0x8542fc80130f6e 0xae038806901ca 0x7242b181870269)) (q (w 0x22e408781cc806b 0x56c2cb812b0376 0x18543948061036e 0x1ec437b8035040a) (w 0x17bc3a986b9041a 0x542fd85db0bee 0x173c05b80030046 0x1edc15582150bf2))) (q (q (w 0x1034204825c806b 0x732023c1c90ac6 0x165c0dd892102a2 0x1ca403081b702b6) (w 0xd402382050c2a 0x8c00182ab0456 0x2dc1db82e511de 0x1fc063801506fa)) (q (w 0xd641aa804d04ae 0x74109809b1026 0x1edc01581070f3e 0x1f3400985c70c8a) (w 0x17ec2ff85ef0b9e 0x24410a85f70bf2 0x3940348011041a 0x1d4c3b786b900e2)))) (q (q (q (w 0x144c2fc4003801e 0x3e1b0821505e6 0x15bc2ce40138df2 0x1c4430401d8006) (w 0x1fc0d281948047 0xd61ef89f48057 0x11e001856d09fd 0xd84025c44b1405)) (q (w 0x24b428187590226 0x291c18989630a0a 0x7400880e50f3a 0x2332023c003008e) (w 0x11c0e3807f131e 0x252c03880e500d2 0xa9c00140478006 0x291c210897e809b))) (q (q (w 0x95c03189d1040e 0x13400780110f42 0x394038801d008e 0xeda028c00300d2) (w 0x1914172809b144e 0x17ec2ff87cd0b8e 0x3c08982150bf2 0xd5403480e500e2)) (q (w 0x9dc19d803480ab 0x195c10484270742 0x95c2b2806313a2 0x4416d824700aa) (w 0xc0268047003a 0x1084280403580a2 0x4c015887c808f 0x11c2b288e705c2))))))) (q (q (q (q (q (q (w 0xb6c1068091006a 0x13400780030022 0x1a40728071003a 0x13fc2bc88588007) (w 0x1efc0018507041a 0x852007c0110006 0x1e8c078806912e6 0x443cb82c90a0e)) (q (w 0x443df800f0006 0x112c4ea400f8006 0x17e43f089e50f5a 0x239438d86fb0262) (w 0xe9c00787bb00d2 0x4e00180110f7e 0x4c42fc87cd0045 0x1bec009879700d2))) (q (q (w 0xc008800f0f76 0x4c50387c08027 0x4e00180110f7e 0x8542fc80710969) (w 0x1a400987a301e2 0x233a00ec0030022 0x252c3d687b50cc6 0xae37d87bb12c6)) (q (w 0x1f0401589830f2d 0x214c3e687bf003a 0x3c403482150bf2 0x4400987a3001e) (w 0x15bc46340038006 0x4e11d82a2801f 0x140a00ec44b0efd 0x7a431c402b8ada)))) (q (q (q (w 0x15bc1d040358a4a 0x65c18840478ac6 0x14630a855e809b 0x1bfa02ac4571151) (w 0x18e008870f0afa 0x20344cb88df128d 0x66c09e40698fb6 0x9bc13b848080e7)) (q (w 0x51c0c681608103 0x17ac49f87d3010b 0x144429886910ba2 0x23e073835b08ae) (w 0x443c480030db9 0x73c061854c812b 0xb0c26a409b83e2 0xb1c18982fc8167))) (q (q (w 0x171403885370e6e 0x39c32087eb06fa 0x3063048622817f 0x257401180bf0e81) (w 0x2fe03883610112 0x143430d85cd0159 0x1ac29780c30506 0x1a2c15e80b71386)) (q (w 0x2fc318862b0ba2 0x22432083b70fd6 0xd8403887310e5e 0x114c29940bf81ce) (w 0x1d141d687388187 0x1fd2063c10b139a 0x272065c09d0d86 0x24b43a284f70886))))) (q (q (q (q (w 0x36e2d8873d0656 0x122410c813711d9 0x1cfc27b8535143a 0x1cf41d685070e8a) (w 0x13dc04e40e38b62 0x11426f409d8e8a 0x1b2c46181e30c2a 0x11635487310e5e)) (q (w 0x90439b88ad0809 0x4036861311ee 0x1c542888045037e 0x1bfc08b822d03ae) (w 0x1fdc4dc83e3133a 0x17bc3ed864f13d6 0x112c06386850d16 0x1ce404e82a70e7e))) (q (q (w 0xf3c06d874301c6 0x1cec2d886e30e7a 0x642586a90e5e 0x45c4dc85b10e79) (w 0x31c345864f037e 0xa644b5873b0896 0x1f406585430fbe 0x36c3a180010e6a)) (q (w 0x1b8c071873a808b 0x439a87df0532 0x602280db0e86 0x1164b080c512d5) (w 0x1cd204ec65114a1 0x27fc4b080bf1246 0x140439f80010d8a 0x2012063c73f0852)))) (q (q (q (w 0x168417240cb8c86 0xd84295868f00e2 0x38e045887c81b7 0x42e245812d080d) (w 0x11640b2828707d9 0x54c2f2860a821f 0x148450041158462 0x1484514855c8233)) (q (w 0x4b603e80a08257 0x217a09ac25505d5 0x2a4341413d88ae 0x54628b81cf111e) (w 0x30a09ec13d14a1 0x1ac30c415f86b6 0x1d02035c5b9012e 0x1f84458416d818e))) (q (q (w 0x75c392416f90a6 0x48402a418b91fe 0x1c2a02ac7e110a6 0x17e422987e10316) (w 0xd6c075821b1406 0xc41c86d48317 0x6940c5418d8e7a 0x64e2b681928317)) (q (w 0x443da818b0f5e 0xcca0c5c6f30f66 0x248c3d741958156 0x20a427381948353) (w 0x27ac19e81791286 0xabc156848d090e 0x12fc25c87a50f6a 0x236c18f84270c6e)))))) (q (q (q (q (q (w 0x1a34406864f0b6a 0x57c22986850d16 0x1d3c35a81a90336 0xd6c288873d0ece) (w 0x7540ed87250e16 0x1ecc379818b0e7a 0x1ed4008873c8317 0x6a62b28a22832b)) (q (w 0x77439e80110f6a 0x19f436a418b8316 0x1a2c315832b0626 0xe9c40487af02be) (w 0x6ee0f8838c8373 0x17bc40686e50a32 0x216c2468685090e 0x270c0cd845313ce))) (q (q (w 0x140c31b89e30f6a 0x1d3c35a86f30372 0x1ecc3858511041a 0x7540ee81db0e4a) (w 0x62e0c58781031a 0x202447584530f5d 0x1ecc385851106c2 0x7540ee81db0e4a)) (q (w 0xc03882c90e7a 0xca418786d50f1e 0x1eba0c6c18b0f36 0x16043da873d0172) (w 0x140a05cc56f0b0a 0x62c3cd80b9031a 0x27f400781948173 0x62c3cd80b90f02)))) (q (q (q (w 0x1dc04f400f8f62 0x23e090808e813f 0x18da05cc62b0195 0xf408240cb863e) (w 0x66c08f418b8072 0x6362298670823f 0x1f7a0cac56710dd 0xc5448a41b98532)) (q (w 0x7361a988628393 0x78634786531161 0x2412020c5110081 0xf6c23241e986fa) (w 0x1174266420b824a 0x8ee411800e8427 0x3a120c41d001d 0xffc256424f882e))) (q (q (w 0x91e1ff824684bb 0xf7a135c3d9001d 0x1274007427b87fe 0xa0e207800e8503) (w 0x12a2142c411001d 0x107c007428787fe 0xa6620d800e8513 0x3a151c421001d)) (q (w 0x125c00742b58832 0xaf6253800e8577 0x3a166c409001d 0x91400742d5893e) (w 0x4ce099800e848b 0x3a16bc8ab001d 0x25bc00742e19142 0x89e113800e85cf))))) (q (q (q (q (w 0x1a52174c5c1001d 0x256400742f387fe 0xc2e2d7800e8607 0x3a188c349001d) (w 0x1c5c007432f917a 0xcee4a5800e8663 0x3a1a3c4ab001d 0xffc12643498b6e)) (q (w 0xd364a2800e849b 0x3a1a7c3ff114d 0x226400743599266 0xd7e23b800e86bb) (w 0x20da086c3ff0219 0xc8c007437587fe 0x71e1ff81c68647 0x3a1c0c3ff0fb1))) (q (q (w 0x2424007438b8b62 0x3be1ff80ee801f 0xbea1c6c3ff12a9 0x13f41a342fb860e) (w 0xc7c17543478b06 0xe2405e83b0871f 0x7600e8782817b 0xe7613582b507f1)) (q (w 0xc5e18b85570a05 0xcea149c07b0525 0xfd21cfc3130a72 0x88211bc237084e) (w 0x37410a43a38c52 0xa042ad40dd83ce 0xeae13584f4842b 0x19321d6c1dd0f41)))) (q (q (q (w 0xc36880110e36 0x1df43cf83ad0e72 0x1ce4008871b1446 0x7ba1d6c79f075a) (w 0x1620f7c2cf0472 0x2440f783b3848e 0x66c0f541ef8622 0x7be18f81ee83d7)) (q (w 0xc7c1dac2a30a09 0x185c4d7887e87a7 0x214c3f085db07c6 0x280c2fc85fb06c6) (w 0x3940d2844b0ffe 0xb6c1d6874b0ebe 0x18dc39c86ef079e 0xd8e0f7879907a6))) (q (q (w 0xd8e1b188d50a05 0x1e8c00889610a05 0x76c38343d786c6 0x1ce41eb86ef0212) (w 0x1e641b187a30022 0x7be18f83d303de 0xe34143818b0441 0xbe417b85610256)) (q (w 0x28b419d878a8257 0x62e0f7877d075a 0x3e3ce8961001d 0xeb4007844b0315) (w 0x3e0f7877d0006 0x14440c5c1d50e51 0x1ce41d6800f05ef 0x3e0f7877d0006))))))))) (q (q (q (q (q (q (q (q (w 0x76c38383610279 0xc39c83ad05ee 0x3c37781ef0efa 0x114c0cd89fa801f) (w 0x258424481db0e0e 0xc39c83ad0e66 0xbe637781ef0efa 0x1e8c0ff812b038d)) (q (w 0x8c3c585030752 0x66c298868b0c56 0x1bbc04884af08a6 0x14440ed870705f2) (w 0x1ce41b081d50016 0x7bc3be83ad0006 0x4ac412879c8257 0x4ae17c800f0f32))) (q (q (w 0x23a416489390f15 0x8ec0ea821f0016 0x1ce400787990256 0xeb40f7877d0006) (w 0x3c52786d0801f 0x3e00786d10716 0x9f411880c10561 0x3e007879e8257)) (q (w 0x7be2b881ff0441 0x22ba118c43f05cd 0xa8420042f990a6 0xc3ab4363853a) (w 0x1ddc0088730871b 0xea63b7856f0b0a 0x16a1d6c3cf096d 0x15c431f8777101a)))) (q (q (q (w 0xc1a987311382 0x16e1d4800f0a52 0xea63bb85710e61 0x264a192c325001d) (w 0x11d417443d7834a 0xc6618c800e85d3 0x3a1ecc56f001d 0xc6c00743dd8af6)) (q (w 0xc3e187800e8637 0x3a1efc577001d 0x15a400743e38b0a 0xfc62bf800e87d3) (w 0x3a194c329001d 0xc74007436d86da 0xfce2c0800e863b 0x3a1fac587001d))) (q (q (w 0x15cc00743b98772 0xdbe1b7800e87ef 0x3a1b5c36b001d 0xe5c00742b98572) (w 0xe4e1c9800e872f 0x3a1cac395001d 0xe64007439b8736 0xeee1dd800e8733)) (q (w 0x3a1dec3bd001d 0xb0400742bf857e 0xb16162800e8583 0x3a1e0c3c1001d) (w 0xc340074327864e 0xc16182800e861b 0x3a1dfc3bf001d 0xd9400740ff81fe))))) (q (q (q (q (w 0xd9e1b3800e86cb 0x3a1c8c391001d 0x3dc00740f981f2 0x406080800e81ef) (w 0x3a07ec0fd001d 0xf0c00743cb8796 0xf161e2800e8787 0x3a1e3c3c7001d)) (q (w 0xe9c1d0400f8792 0x41e1d381068743 0xdca1e4c3a70b19 0xe9c1bb4373874e) (w 0x4161d3810486ef 0x9b21d3c3a70b15 0x81401a426d856e 0x4e1378012806b))) (q (q (w 0xd1a04dc5170135 0x112c0f0426f8ae2 0xc9c07f83ca83c3 0x12cc16a84d4856f) (w 0x33408082d58086 0x9e21a3c3c30796 0xc7c1c643f986ce 0x1ddc42788770d92)) (q (w 0x1cc43b780110546 0x774398438d83ba 0x10062be823a87ff 0x1102202c31b0a05) (w 0x1dba14fc29f053a 0x101e3b784291356 0x1cc400889d10eed 0x1dba204c76f03ba)))) (q (q (q (w 0x19ca204c409084e 0xa7c3ab876f063e 0xf3c1b1865f0ba6 0xe3427d84090ec6) (w 0xf5c398429f8eb6 0x101c3b586e7053e 0xf3c1b187db0cd6 0x1d6c27d84090ec6)) (q (w 0x1ddc2b28957071a 0xa7e1ff876f0022 0xfe21b1c30f0a05 0xe5c4e9438d86de) (w 0xfe61ee850287af 0x1761e2805d0785 0xa7414d844b0759 0xa7614f87730542))) (q (q (w 0xeb614c826b1111 0x1dba145c3190515 0xdac1e143ff880a 0xd9413c44078572) (w 0xb441b285ca8813 0x1cc404987768817 0xd9425988f2881b 0x3fc05083cb01aa)) (q (w 0x962050c2bf00fa 0xe4412283310276 0x1032198c2bf0632 0xa7c3b783e307b2) (w 0xcea1ffc3ff081b 0x1dbc065877709ee 0x104627d83b4881f 0x64c3b581a50d55)))))) (q (q (q (q (q (w 0x103c39880930eee 0xbc373841103da 0x99c13280330062 0xffc14f877304d2) (w 0x1dba049c76f063e 0x1ec1c741938676 0x7b6167876f0472 0xffe14e89230ed5)) (q (w 0x1dbc0c981ed0ec6 0xffc3b741938126 0x1dbc18f83b50126 0x26f41d983108127) (w 0xbc04881930126 0x99c13280330062 0xbe3b7831f04d2 0x112c14e84d913d9))) (q (q (w 0x6e43b189230ed6 0xa6c01786c90716 0x1dbc14f87730542 0x1d8c27d829c805f) (w 0x10a421382a30ed6 0xc64ab875b0a02 0x112c26c881b137d 0xa8c3b58763053a)) (q (w 0x10341a98429084e 0x1d5c14f87730062 0x1f8c1d44033805e 0x141436483130006) (w 0xbc3ab84d9109e 0x1b22049c0330062 0xcc049805b109e 0x1d5c14f87730062)))) (q (q (q (w 0xb04130402f805e 0xc541cc804310d2 0x91418682588063 0xb04080800e8067) (w 0xbe017876e80b7 0x24e36080030dfd 0x64e19f834109e9 0x7b628f851d0ee1)) (q (w 0x166212cc2b90795 0xbc30c4265805e 0x9a601785b284cf 0x181a14dc02f0c35) (w 0xbc2c8429d805e 0xa860178828853f 0x8a208dc02f0235 0xbc3e44229805e))) (q (q (w 0xcfe0178984862b 0x23a0a8c02f02a1 0xbc035408f805e 0xbe017803e80d7) (w 0xfe40c801104ad 0xfc0f684ef046d 0x7b61948502807f 0x147c28e803f04f1)) (q (w 0x8de2ca8264807f 0x50c3c2883f03d9 0x7b630482668287 0xcc2109c2bb0425) (w 0xb3c12282fb0512 0xb441b287c284cf 0xc0e186830285f7 0xfd408080f905a9))))) (q (q (q (q (w 0xf2c146823c85ab 0xc3412282d50066 0x4f2019c2bf0512 0x4cc018423d8a22) (w 0x22c16b82450602 0x15542684031864e 0x404021408b89ae 0xc341e1428d81f2)) (q (w 0xc06122891c85af 0x210c36688c50dd5 0x1b343ff86ea8663 0x14a428183310286) (w 0x76c39a41438f0a 0x1a4430081428663 0x1c743c385110a5a 0x9a20a1c1df03ae))) (q (q (w 0x25ec4ce88930bb2 0x180432780dd00f2 0x1dfc29686910d16 0x1e0c12084230dd6) (w 0x1ab43a385010286 0x1e140ef87870a22 0x1e619881d70e3a 0x77c3c38a190039)) (q (w 0x763c2817500f2 0xc5203cc125044d 0x1542fc41438156 0x90637582278ffe) (w 0x1b34198c8430a05 0x1e0c0ec87870482 0x9063c2801d0e06 0x1c9a198c3310f09)))) (q (q (q (w 0x43c1f683418296 0x5c2f3885302c2 0x3c44d982510bf2 0xea6090819f089e) (w 0xea41d9c3250a05 0x1c0c120871d0d5a 0x1bac3bf8783003a 0x90619886cd0f0a)) (q (w 0xa8c375812113e1 0x1e0c3bf801d0e06 0x90439a89e105ee 0x75439a43318f0a) (w 0x151c19943a98482 0x24ec0a8814306a2 0x139c02480070136 0x43c1f689fb09d2))) (q (q (w 0x152419e84ed133a 0x4840cd89e713e6 0x20342f7850b089e 0x17ac32786eb000f) (w 0x10434286910d16 0xcc43c483a90e3a 0x1c0c3c186ad0e8e 0x199a00ec77f003a)) (q (w 0x5d400e87870482 0x1fe03f81c6803b 0x46204dc36f0a81 0xe64007411982fa) (w 0x743c2415181f2 0x5d61c98214803b 0x18420bec1870385 0x286400e41c7835a))))))) (q (q (q (q (q (q (w 0xefc2b0401d8f0a 0x7fc0bd818703de 0xfb409584be830f 0x1502095c5b50fa2) (w 0xd5429941ef86da 0xcc622b85328483 0x29a091c1230281 0xb8c05140f581ea)) (q (w 0x1a12051c075045e 0x13c1d74141873e 0x8be0ec899e809f 0x1332027c04f0761) (w 0xafc1e542e3857e 0xf1a1ccc31906a3 0x63c132439f857e 0x3dc021418f833a))) (q (q (w 0xd8404440f781fa 0x67619a83a08113 0x1dfc3c3844b1399 0xfd43db43a98f06) (w 0x3fc18e80a6875f 0x7cc2908158877f 0xf6428141598ac6 0x3f405241f38652)) (q (w 0xffe4eb81cc814b 0xdfc322898b0629 0x23dc524868f0012 0xb2407581cd07fe) (w 0x18441c5437f86aa 0x443df80d3007a 0x293c1c540d38d4e 0x10c43480a487ff)))) (q (q (q (w 0x9fa052c1c1030a 0x33c1a1418580fa 0x70622b8a2c819f 0x86213fc82d0081) (w 0x43427a434391ea 0xfd41468220881b 0x1046515887c881f 0x1a2c2f5864f000d)) (q (w 0x1e10c86850d22 0x105e38980110dfd 0x105a20cc56d0b06 0x1c3a20bc3d907c6) (w 0x18c32d44198832 0x46a031c70f0e22 0x28744f78179034e 0x1f6c24484f7079e))) (q (q (w 0x142c33f8685101a 0x1bf40dc87090716 0x4437f83e303aa 0x18c38786df0d4a) (w 0x1c3a0bcc4190e1a 0x1a2c4e641a78546 0x6fc08b88930c9e 0x1064386807d0896)) (q (w 0x18c0bc871307b2 0x1c220bcc1a70e1e 0x1c3c36081790372 0x1f7c360870f103a) (w 0x1c3a0bcc6c10e1e 0x1b04387832b0a06 0x6e6280870e834f 0x230a20dc17d050d))))) (q (q (q (q (w 0x364348860110f2 0x94c37e81c9039a 0xcac282831701c6 0x14cc036888a81b3) (w 0xb24225835311ba 0xa8c1e780d90e0a 0x212c19587090a0a 0x5e438186c1034a)) (q (w 0x8341d3870d0dbe 0x69c03185290832 0x4dc25c40d98e1e 0xed424489971372) (w 0xcac3ed864f0b6a 0x14ac342868b0d1a 0x106438686df0896 0x1b040bc870306a6))) (q (q (w 0x1bfc2b887130a16 0x69c031870f01b2 0x364425870881b3 0x69c20b86c10e1e) (w 0x101438140d98e1e 0xf6406c80910126 0x1c3c37f80110e26 0x1a2c4e186fc81c7)) (q (w 0x1c0c011862b03aa 0x364187831b0e0a 0x140a0bcc70f01c6 0x1c3c07181a787c6) (w 0x774388417982f2 0x1c3a071c0e302f2 0x24c38180631446 0x14a406c81dd0122)))) (q (q (q (w 0x5e64ab870e80c7 0x18c388844b04bd 0x288c38141c981b2 0x1c3c0bc87050392) (w 0x1c2421381b882f3 0x6e20bcc70f02f2 0x5e4386870f0852 0xcec034870882f3)) (q (w 0x14bc382868512c6 0x1c340718353018a 0x15c4389850b0832 0x18c38881790e1e) (w 0x14d409b89408373 0x1b7c2448709142e 0xc7c46d83b5084e 0x106438680630e22))) (q (q (w 0x38c1ad870f02f2 0x15c438980630e22 0x1c3c0dc870302f2 0x112c1ad8a02826f) (w 0x38c07880630e22 0x5e420c870d1342 0x4dc37f80d90dbe 0x1c0c152870e80c7)) (q (w 0x4dc06c80910126 0x292031c0630e12 0xb3c2e54093864e 0x4341f782ec814b) (w 0xdb41f481ef00f6 0xfc1d540d989ea 0x4de2eb826481c7 0xf5a0bcc31905f5)))))) (q (q (q (q (q (w 0x7c07a41b987ee 0xd6c46540f580fa 0x4be0b9812e8393 0x38607080f304d1) (w 0x60c0aa81810509 0xd6c0758a0281e7 0x60e0d780628303 0x14aa0d7c0d50741)) (q (w 0x10c4141425386a6 0x5dc027826885f7 0x5de07b800e809f 0x9ee27a827b07a5) (w 0xc5e28889f107a5 0x9ea195c0010d89 0x9ee16982770672 0x9ec1bb8291071d))) (q (q (w 0x19d409281bd05a6 0x7de22981f6837b 0x18a13dc0030da5 0x1e403141bd837a) (w 0xf1c1ca84b280f3 0xe3e1fa82d509ae 0xe5628584570a61 0x20ca15dc2bb1469)) (q (w 0xe8628580e7070a 0x1cea15bc2bf056d 0x31a1d3c7ad0022 0x9e21ebc7bb0022) (w 0xd643c943ef86d6 0x250c09c810a86b3 0xe141c4811b07aa 0x42e24482af055a)))) (q (q (q (w 0x5da08dc3710329 0x7c1314139857e 0xac36e41778586 0x5a4369402b8022) (w 0x14cc0af844b00c6 0x69435f416986b6 0x5a434886010436 0x1b5a0b4c6c501d6)) (q (w 0xae36281690056 0x57c03189c31041 0x3ac10d85f90fc2 0x1b3418f802a82d3) (w 0xae36281a502d2 0x108c00884030db9 0x1afc362802b0dae 0x5a60ef80628057))) (q (q (w 0x18a0ebc1d700c5 0x494031420b8416 0xabe1448348824b 0xb520d8c1b100c5) (w 0x24b2161c2bf0512 0x1b1400886dd064a 0x17402842d583ba 0x1b7400886c48693)) (q (w 0xb5616a86d886e3 0x286a1eac44f0ce1 0x198c0b444038336 0xbd220bc66d10a6) (w 0xab4319820f00fe 0x192c24584851122 0x198c201844f07aa 0x25420b81df00c6))))) (q (q (q (q (w 0x1afc16a86a10d8e 0x1b3c36682c9069e 0x1b5c189831f12a2 0x1b4a03fc6d90a06) (w 0x1b64280807f084e 0x1fc41286d880ff 0x77c1c087d680ff 0x15f41b8407f80fe)) (q (w 0xa8c28041df8aca 0x1b640ef807f05eb 0xafc21284d680ff 0xd3e0ed806283bf) (w 0x6620c4c189050d 0x23a439441998032 0x140c19486d703aa 0xf8c1b187910592))) (q (q (w 0xa1e3db878307ae 0x18c51689531221 0xbdc4d681db030e 0xc3c00187910e7e) (w 0x1e0c0f985030dae 0x61e3db828707b2 0x1edc00183ff0dad 0xa8a143c7830e7e)) (q (w 0x1e9a1b8c6f5027a 0x76c0318371084e 0xa1c4f082f706a6 0x1e0c3dc81870f6e) (w 0xa1e04e82a283b7 0xd4c37a89110a56 0x1e4217bc7a70a16 0x14142808313008a)))) (q (q (q (w 0x11417b834e808b 0x8ea022c7b70022 0x24e4046821f05e6 0x1143db80c50f22) (w 0x61c0ed87bb07ae 0x1163db87830f72 0x18a0b3c16700c5 0x11cc031416b82d6)) (q (w 0x87e230806283b7 0x552179c47900c5 0x56c0da415582b6 0x49e0ad8126836b) (w 0x120217bc15b08f9 0x56c23f437182b6 0xb60ad802c87ab 0x55a20bc92b00c5))) (q (q (w 0x56c0db415782b6 0x5760ad815c836f 0xd20bfc15b02fd 0x56c040403582b6) (w 0xd7e1af80628103 0x3ca031c1ab00c5 0x49c41a40f382b6 0x6ae04a873482b7)) (q (w 0x10663a285350769 0x106418d8a130e69 0x1a2c32783e509ce 0x112c3a2850b0432) (w 0xf8c1eb83dd0e86 0x8661f1832b07e6 0xffc3e083170129 0x4941d382190022)))))))) (q (q (q (q (q (q (w 0xf5c1ee81bf022e 0x6aa10cc3f307c6 0xcea18bc3e300f6 0xc42034c50b00d2) (w 0xc3c03483a706ea 0x1a2c31580230e6e 0x1d0c18b89c30d0a 0xf743a280010656)) (q (w 0x8641f983e307ae 0xb6c1ff809480d3 0x1a400885dd00d2 0x75c39440698432) (w 0x252034c0690433 0xc5e20285030652 0x5a43a188e90431 0xc5c164834f0656))) (q (q (w 0xc6c39b8069003a 0xc5c1a78503061e 0x9ec39d406980d2 0x1a41ec83b284f7) (w 0x12e0d2804a80d3 0xc241bb829105d5 0xc7c2e542918c5a 0x5a403482d3037a)) (q (w 0xc2609281be837b 0x5a4187c0bf0e85 0x1a41958735062f 0xffc35f4329837a) (w 0xdde194800306eb 0x267419d837f0d9d 0x11422589b90baa 0x1444345864f054e)))) (q (q (q (w 0x1b6c04c8117039a 0x1a84363807f037e 0xc0de8069012a 0xa9c4f8804486ff) (w 0xdfa1ebc5110716 0xdde194837707fe 0x75c08b83d70e51 0x1c043c48565037e)) (q (w 0xdfe0de8011003a 0x231445282f90bf1 0x276410c42f9834a 0x114034837f0d9a) (w 0x742b687010aca 0x1bac00881bd0f12 0xdde19481bd06ee 0x1dfa015c02b0db5))) (q (q (w 0x6f4184827b84f6 0xc261a783ff06ee 0xc221bbc44b1055 0xe04118437f80ee) (w 0x1dfc3f081250a66 0xd6c3ff804b0bf2 0xc07887870dd6 0x8c618481bd00d2)) (q (w 0x258c19d83770da5 0x85c33081e70156 0x1b3c30085d10b6a 0x73447b86910d1a) (w 0x69436386a10a22 0x1b6c04c80eb0d7e 0x11419482310d9a 0x1a42b885650ada))))) (q (q (q (q (w 0xdfc184806d037a 0x2541a7832a8133 0x7361bf81bd0132 0x6aa05cc0b91241) (w 0x2540e6834f062e 0x6f4034837f0132 0xc32686d28133 0x12c32686be8357)) (q (w 0x73607583530006 0x7340d5884b0055 0x6f404c801d0006 0x1b6a015c52900d2) (w 0x7400181ab80fe 0x1dc01581bd0132 0xa9c04a402b8612 0xc015837f0dae))) (q (q (w 0xae0de8099003a 0x6f404c83170039 0xd3c034802b0656 0x1b6c00187868057) (w 0x89408d827880d3 0x23417f40998a86 0xffc49180948237 0x49c0df41bd854e)) (q (w 0x6f440480c6824f 0x18431441bd895e 0x48422b816e839b 0x9bc17d82e682df) (w 0x89613583110476 0x18a118c24d0a09 0xfa40f7423b8572 0x3d601c80f4849b)))) (q (q (q (w 0x1eb2137c3e306c5 0x1e5c4b1833b14a2 0xa9e01586fb0046 0x1e2215cc1dd0f81) (w 0x193c1538a5107a6 0x57c0f0868b0b42 0x1eec2be87c106b6 0x1bec0158121037a)) (q (w 0x1eec143815e83c3 0x78428082b9037a 0xa1e3df802b0df6 0x109c15388db0f11) (w 0x57c345862b0c9e 0x1eb450c857d0f82 0x6f43dd802b050e 0x44439342878f7e))) (q (q (w 0x43c1f6807302c2 0xc090844f135e 0x176c2fc88530bce 0xa9e0cd84710bf6) (w 0x1af415382a5074d 0x1efc0de87bb0056 0x1d1437d8091012a 0xc6c1fc4287850e)) (q (w 0xae411387c08573 0xac1438091012a 0x1efc0de87bb0df6 0xae639983b2844f) (w 0x89e14387bf044e 0x77400588e90f81 0x1e5c3c482c903aa 0x1d14399826f080a)))))) (q (q (q (q (q (w 0x2c15280948017 0x24414382270f5a 0xffc36e400b8f7e 0xd42005c7bf0016) (w 0x12f204ac3190586 0x1a343ed85b50216 0xf9c24484f70d0a 0x66c285845304a6)) (q (w 0x5d60ba800a8217 0x2c35f85650c99 0x77437180110006 0x14e40f042278dee) (w 0x255c19d86370de2 0xb1c376831312c6 0xffc35f8a130046 0x1a140ea87290a22))) (q (q (w 0xd4c299868b0c56 0x1be401586f508a6 0x78637b81bd044e 0x1bc44dc81171069) (w 0x1afc427838b084e 0x193c0f086e30006 0x114c1a985330d16 0x6f437a82270df2)) (q (w 0x1afa0f0c6f70056 0x44001800b03e6 0x8c1ba41f38dee 0x1444298868b0c56) (w 0x9bc39486ed06c2 0x7840f986e303aa 0x1bd411386f908a6 0x78637b81bd0056)))) (q (q (q (w 0x7ce16783071465 0xc2a113c07b024d 0xf8c20240f581ea 0x6840f8813684a7) (w 0x47413f812f02e6 0x1bc44f88343143a 0x1a8c178824700b2 0x6f437a83d30a22)) (q (w 0x57c0a086f0823b 0x1bb41378963059e 0xffc065800b023a 0x75437c87290a22) (w 0xac0f086eb03ba 0x32e37b81bd0dea 0x32c29481cb01a1 0xa4208ec6f70056))) (q (q (w 0x3bc49881d300ca 0x78c151848312c6 0x18042da82170972 0x3ac0af86910d1a) (w 0x134417864907b2 0x6f437a84530a52 0x1bac16784f50056 0x1ca429286f703c2)) (q (w 0x1b8c008800b023a 0x354023404d8196 0x5fc0ac803504ee 0x9d4208806702ae) (w 0x344292887d040a 0x1b8c008800b0056 0x13429486f70196 0xd40d486f8806b))))) (q (q (w 0x32c37180110016 0xd60f086eb0dee 0x11e37b81bd0de9 0x652026c0110e81) (w 0x652032c45f0776 0x240c0aa406788be 0x194269811900c6 0xe6c1f8849908be)) (q (w 0xf6c226825a8197 0x32c191843d048e 0x10c02b80670772 0xe6c03284d30232) (w 0x93424c81b907e2 0x12642ad851b08be 0x2bc51b07e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136902083813440),(1,5704785945),(2,9887797121270665052173),(3,2576175538829464432596203228962822),(5,2080894),(7,9445732883617782431840),(8,1040449),(9,72846414752968926645887181),(13,1188963496839159812),(14,17181605972),(17,1531292598621872153),(21,2039852),(22,13691363373),(23,3763342978062366261264),(24,8560320692723668271200),(25,633898146307430170248753234016),(26,40),(29,118210453422224),(31,16980599013),(32,1711436585461309485),(33,11678236816),(34,138554572963952),(35,917544),(37,37783101282031964329943072),(38,16644571263),(39,533626229108552894575460383807830130671622),(40,1153061709118423184),(42,1878069770868596777),(43,1148557009375551584),(44,1121522215592444056),(45,9445732883616775676000),(46,9445732885817342435424),(47,9445818464107210014865),(49,77380144857966262831267884),(52,1135023664531472449),(53,14611532742961547198509),(57,10920981453922304860198),(60,129757740843052),(63,16979787800),(64,1135037413527871533),(65,8117522257818525302908),(66,90673421233555328924459044),(68,229256563695636),(69,77077913394053207259865264),(71,170157966931473173767296646547882488528902),(73,860279348653138016),(74,77380144776888824147787872),(75,1711436583582408749),(76,77380661434357071768010965),(77,9445872513899808006240),(78,14056981990751726837801),(79,10738671752),(80,5192893615759688940222994753724512),(81,107606942186586264647835653),(82,120960776331477),(89,9445818464106941120657),(92,38386973855493776128344084),(94,945892580172179116144766713887),(95,7084112727589907857433),(96,2761029),(97,1711436585461579821),(98,572025878663061589),(99,136902083477568),(103,75566055071195379098968215),(104,138551351525421),(105,10671562817),(108,77078356178950925845323872),(109,4612235516961259814937),(110,175926223003679),(111,4612194984565083340848),(112,14462684238689358585862),(113,139103590563942),(116,1761433),(118,1441187617638129681),(121,8560307165983075516461),(122,972894630453649510),(123,95668317397088),(124,106113677910112),(126,88520954880096),(127,106113677860960),(128,106113677795424),(130,725166411626971233),(131,105563922038881),(132,4685981958111746170921),(133,21104030014091578238553141871695437830),(134,130307430572135),(135,107605466447052119063502884),(137,9298280537558256099353),(138,2150143414885813493418787967614980),(141,118761685926086),(143,10920981423135710715909),(145,10920927377740957687813),(146,15369281580),(147,15302033453),(149,70617529455784445791513255793288937476),(150,972894628239057046),(152,1441214007528112169),(153,11745419366),(154,8597155632980245512329),(156,77380144785897671395319904),(157,128657491927237),(158,37783433332437439970910249),(161,262466260354309245034119086084),(168,77379222417164391754752096),(173,15302074413),(174,1441214007527972889),(175,1711436585461620781),(179,11879620652),(180,2072620),(181,15906152492),(182,12885819456),(183,15385147562958698946601),(186,77380476912861037133086816),(187,8892375597401964224657),(188,125908779966560),(190,16040575151),(192,563009333559304240),(193,132504104607788),(194,14497259673),(195,1080980467190988896),(196,1080995317913477223),(197,1581114),(198,13577366650331427348521),(199,14610114067294798987270),(201,15168397467),(202,1148557009375559900),(204,10920675176161690722321),(206,1004424227301081185),(211,136903694753888),(213,10201563160),(215,1004422578033582177),(216,9445818464105128927276),(218,864788446912315437),(219,131954281685037),(221,14094726672422590177311),(222,2040049),(224,37783433323422543665012761),(227,1085473624948007015),(228,1585335794821365785),(230,62871263923457465561219208),(235,1531948),(237,132507057627180),(239,9445818463007228166240),(242,4612235516959917588512),(244,14094316844858378993726),(245,4686036006804966973481),(246,1463728159052103746),(247,9445872513899808071776),(249,125908511531156),(251,4612194975768184725545),(261,129207985799212),(263,2150175607069896720337866078683142),(265,77380144844453266335596646),(266,9445881521099398430822),(268,475180),(271,132507057872940),(274,75264192591694046629757030),(275,15302565933),(276,3726688208735562678276),(279,16979066938),(280,136904768544871),(281,1459221259950268420),(283,19948973277235043740205060),(285,633898146676459623464479490092),(286,37782732347150489736290345),(288,1711436585126076501),(289,13503584176538450182190),(290,14430036070),(291,14362927207),(295,132506789388390),(296,3726535061606871859208),(297,136903493427296),(299,16980598910),(300,77380144776890474221011040),(302,1144045712696524903),(303,563009332888379417),(306,1783450743219552262),(307,1085485721991299168),(308,1765436344710070278),(309,15369789542),(310,1153054011731779789),(311,136903627645024),(313,9298226494919463764161),(316,15705260236),(317,1026937276159164516),(320,140203907735654),(321,1071984269831225446),(322,1071984269830963302),(324,16175145062),(325,15369674848),(326,106114550341728),(327,9445818464106941358256),(329,130306423800013),(332,15638241382),(333,1837526928123854914),(334,1769972933713297474),(335,1751958535203815490),(336,262470491963644309505084358662),(337,16712015974),(338,16711983317),(339,279804977834402320531058794502),(340,3006801),(343,1085498367248359526),(344,1513262256791060496),(345,1513271052884082704),(346,136904835899494),(347,9445818454208719036512),(348,136897654161472),(349,9150670559476404813926),(350,140203772993638),(351,16174948448),(352,14026940512),(353,1085473623873732704),(354,132505178087520),(358,131407277252710),(362,139098422247448),(363,9445732885817275842656),(364,16779067611),(368,125908376911974),(369,9445818464107210014816),(372,139103590522982),(377,130307497500716),(378,17181909094),(379,8855504637150434525229),(380,2535581007550061107718311393919001),(384,995415928669397094),(385,14429241440),(386,119311441764448),(389,106113140916326),(390,14564384864),(391,9298023757610087874585),(394,32039854976030798694629380),(396,14564368480),(397,136903762026592),(398,119311307055200),(402,16711884896),(403,14563876960),(405,136902083084312),(407,140754200207462),(408,1711436584656273453),(409,124826092304153396034289690),(413,16711868518),(414,13134617770966043172905),(415,33853834064321745101799440),(416,207996898736432983429202624516),(419,5192893615759578259755803716927584),(420,77380661420835826451546208),(421,1585320401255981088),(422,1121527164266922086),(423,1581100),(427,25502392411),(428,136349710336086),(430,140198001377382),(431,139103589679148),(434,121510733455456),(435,139103053766752),(436,1139547060871864533),(437,121510330736736),(438,139103053717600),(439,139103053652064),(440,9298226494919463764013),(441,995415378645057633),(445,132506520928461),(453,16711360614),(454,139103926198368),(455,4888645092304410363104644838506592),(456,122610245099616),(457,140202699612256),(458,14020097521898190766125),(459,140202699579488),(460,9445818454210061271136),(461,140202699120736),(462,1121522214451314790),(463,9445818455310042660960),(464,572025878663061529),(465,1153027619291398288),(466,1144036915530088606),(468,114857251103392190333460564),(469,137454323122278),(470,129757741752422),(471,1157561456628990048),(473,17181909088),(474,16711876710),(476,122610379333728),(478,122610378874976),(479,7859182254250924245088),(480,121510061940832),(481,9445732885817342951520),(482,9445732885817342558304),(483,9445732885816805687392),(484,9482761497348356440161),(485,9445723876418527690848),(489,16711852134),(490,9298240007368015970349),(492,141304358969440),(495,141304358510688),(497,141303955857504),(500,141304359002208),(501,1603406818917769252),(503,1053963823471042656),(504,141304224686176),(506,141303418986592),(507,141304358903904),(511,2039961),(512,1139547610291904614),(513,13577312605488040747049),(514,140754200207456),(515,77380144785897674012991584),(516,1053963823135424608),(517,120411020501088),(518,1126030214273056871),(519,8892199942721503608928),(521,1531277205727518740),(522,16644554776),(523,1085495068914647084),(525,1080995317913469031),(544,12618104422856248696902),(568,175928370536496),(589,13577312605488040910893),(601,132504104607902),(626,4612172462718655553572),(630,1603340297994346537),(650,1585335794821480473),(652,2292174757820739162940200003551238),(676,37783433323401100503883788),(711,1193490187418648580),(713,1769950939722072068),(714,1787965338231554052),(726,3219725),(730,3481969),(732,208915598762029),(742,3350811),(744,3547421),(746,1603343596932341796),(749,3449129),(751,3547433),(752,3219755),(753,262463237744553761434945765380),(755,3416365),(756,37783433354926297895436300),(757,3547437),(759,3383611),(761,3350847),(762,1130522268021661844),(768,3547457),(769,3219781),(772,3252549),(776,11678310503),(778,17114325136),(788,12953575568),(789,3449173),(797,137454725931218),(802,3514721),(806,17181909145),(807,3449189),(816,10478313637151122866196),(817,13134590743870720811049),(827,195720318328899),(829,139103522553920),(831,1711436586065731685),(832,13134568225872583958569),(836,2040023),(844,9482747955755497783360),(846,9224444023324234522794),(880,119989614136314952797143046),(884,11806425167262682292249),(896,9482747966750614061140),(916,1523770),(921,1157562001888378944),(948,77380144830936419401212049),(954,139104127590618),(994,208915598770235),(995,1135036313546424524),(1002,2398292924906760044552),(1006,1360025),(1008,3416445),(1010,9445868009742907645977),(1019,107599010140682712871411717),(1020,1139547061073256666),(1023,1441214007527940121),(1025,16779067605),(1030,3383679),(1031,1139547061341757658),(1032,1139543212782600410),(1033,1585320401457291329),(1034,1556633),(1045,61146779985817524696903957444972232710),(1047,140754200223957),(1048,208915733127265),(1055,1157541660923265108),(1056,14295449750),(1059,16711983320),(1061,16711983257),(1064,990912329042010260),(1065,3416421),(1075,1711437685778587693),(1076,95668116070537),(1080,1153060609606656197),(1091,16980574252),(1102,1085496718383685828),(1105,8449599696438547857613),(1106,37783433354953237272592409),(1131,29319919527918515347783700),(1132,139104932921537),(1133,16712007893),(1136,1117025214645706970),(1137,1117025214645616684),(1145,77380144830936419401334960),(1151,208915598680123),(1160,1080989263283986477),(1170,238050777505840),(1180,1761470),(1182,1157564209166270528),(1183,11068532857727250366481),(1185,2576128492272046993798200480104454),(1195,17181909207),(1198,1531277205324840985),(1212,139104932831448),(1213,1441187618846269481),(1214,13134568224772871004201),(1224,1531270607986597908),(1230,1603340847750127651),(1253,11806353092075116109849),(1254,208915598770273),(1263,9482747966750479515712),(1267,4612235519709703151657),(1268,68725584339012),(1269,13134644785966536302633),(1271,14093884496544365551703),(1282,1022435876964696212),(1295,13023973340269211557975),(1297,17181909205),(1302,4612235516961394171929),(1304,14899929286),(1306,136355147104460),(1308,14765719765),(1310,1157561452132696160),(1319,1253479),(1320,13134644787066249257001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x146c00e82d101b1 0x85402b846f04f2 0x72032c51b07e2 0x15c1f880650132) (w 0x3f41c683c680cb 0x15c032800305aa 0x1d02032c61507e2 0xfc42af8065037a)) (q (w 0xb1402840658a36 0x14628d83f100ca 0x204402883b90329 0x14602b80510726) (w 0x9e41c983670691 0x14402b851b07e2 0x65202bc46f00a3 0x77402b805106de))) (q (q (w 0xf4422383e480a3 0x52c0a7831480af 0x2c0de804c80cb 0xb5a028c1dd00a2) (w 0x13451e40678722 0x2660de84af07ea 0xa12034c0690e85 0xdac45140cb8266)) (q (w 0x3be19080f481b3 0x1da207ac33905b1 0x9841e580210602 0xfd4122830d0062) (w 0x712018c2bf0586 0x25208cc1fd01aa 0xe44007409587ea 0xfd4019411d861a)))) (q (q (q (w 0xb7c03a82328067 0x2b405a412f85ba 0xedc1c382b30092 0x18ac2e886431026) (w 0x1734310812f0c62 0x25c304829b053a 0xd5c0af85b900d6 0x1ae07583530592)) (q (w 0xa7c0c784490301 0x9f411986050c12 0xedc1a58075070e 0x191416e82df1026) (w 0x1ac345868f0c56 0x72c1a982c901d6 0x7c07e80a680d7 0x2c1ae801f864e))) (q (q (w 0x1d6527834f009a 0xaac3db82890115 0x191410b83b7034a 0xd6c348868f0c02) (w 0x78c03a80eb11fe 0x1ca4043800b038a 0x59c0b5804d0e82 0x293c0df834f03ae)) (q (w 0x1dc44387bd0dee 0x22e1cb800a80eb 0x9e400984f301b1 0xc6411c8425113a) (w 0xfdc005409782f2 0x2b6102800a814f 0x1b3206cc02b0f09 0x113c09082f90716))))) (q (q (q (q (w 0x3640de87830efe 0x44005801d07b2 0x3f63c386eb0f0a 0x2c07e85650039) (w 0xea207ec7850022 0x113c340864f0d16 0x3f43bf81bd0f06 0x7400583d90aca)) (q (w 0x1bac06c87850022 0x272c42586cc81fb 0x3f637580fd0bf2 0x1e0c07e87e102bd) (w 0x1c0400e40fd837a 0x3f6015801101fa 0x4407e883f0039 0x122c28c40fd8f0a))) (q (q (w 0x67c238412f890a 0x4e1388012826f 0x2de03880e7016d 0x2a0a0c099056d) (w 0x6f43a8414b87d2 0x6f436b414f8ea6 0xe4c00541558db2 0x1ae40de86b682af)) (q (w 0x59e231869c82b3 0x1cd20b5c3450a65 0xac03a417381fa 0x5fe0de880e80eb) (w 0x23820c7c0fd13bd 0x6f44714195837a 0x59e28e81668343 0x4e20d4c24f0425)))) (q (q (q (w 0xad41124139864e 0xce13380328373 0x2fa05bc355016d 0xc8405040bf8006) (w 0x13e05e804e8143 0x2a05ec5250015 0x148c00541bf8a42 0x74e2b8800a8397)) (q (w 0x2a0f0c5650015 0x159c00541f18ad6 0x84e2ba800a840b 0x2a10ac5550015) (w 0x126400542178502 0x936250800a844b 0x2a0ffc1ff0015 0xaf400541f983f2))) (q (q (w 0x826104800a84cf 0x2a103c2070015 0x80c00542018402 0x9d6252800a8407) (w 0x2a13ec3d90015 0xe6c005427f87be 0xa1e2b0800a8503 0x2a148c55d0015)) (q (w 0x156c005429b8abe 0xa7e2a183a48017 0x18a12ec54304b9 0xc9428242b7843e) (w 0x62414d42bd856a 0x211c39d41898016 0xac0638109058f 0xae637182b9064a)))))) (q (q (q (q (q (w 0x76408389790105 0xc4c371810b0e86 0x416d872f0d52 0xb5e15c80c70056) (w 0x39c28b8a1f0761 0x3143a1822f06aa 0x122416b8737070a 0x8be19582b9018e)) (q (w 0x39c1aa82c911ad 0xb2619580710572 0x9dc21883730a81 0xdf4005818904e2) (w 0x6f412b893d0592 0xc3c11782b905b6 0xb2639b832b0572 0x1a2c3278681058d))) (q (q (w 0x24f43a184530482 0xb2418986e312ae 0x8bc15c802b018e 0x1a6215cc2f5045f) (w 0x2fc1aa80e70172 0xcec1da83250e6e 0x8bc195806d0572 0xaf2036c02b024e)) (q (w 0x20a093c06d045e 0x1d0c0ec85010a7a 0x41c05f82b50002 0x1b4195800105b6) (w 0x5ca000c127045e 0x5ca036c001054a 0x20e49e80011446 0x31c01581090dc5)))) (q (q (q (w 0x5cc1e9873b0106 0x40b982a50002 0x418f81728107 0x41e98172817f) (w 0x140c0af87328003 0x2944084864f0d16 0x31c000806d0e76 0xac05f80830e86)) (q (w 0x2b414840018dc6 0x20e0ab818880db 0xb8a056c36510a1 0x22c17e40bf8512) (w 0x2ca063c2cf060a 0x35406740b38512 0x72c0df8278819f 0x5542858a2c820f))) (q (q (w 0x12bc093c7bd0f26 0x10d4401422f837a 0x7fc14d42a58866 0xb1412e84d4856b) (w 0x7ee31481fb043a 0xae619c8a4f02e9 0xcd406a812d06f1 0xa1a06ac0ff001e)) (q (w 0x88420783bd049a 0x2a096c3f503fe 0x5d413c424d814e 0x10a0bac0a7020e) (w 0x1d02100c2030402 0x6f425781550006 0xaf41b280d8857b 0x6f41a78a3500ea))))) (q (q (q (q (w 0xaf206cc431052a 0xd9400e804d0572 0x7ec0be42b9837a 0xeac15c812d04ba) (w 0xce41b884c70982 0x10c451a84c3066e 0x1440de80d9052a 0x5f614a840881b3)) (q (w 0x3c13080a10041 0xfd415f83190ed2 0xa940be402186ca 0xf0416283a28143) (w 0xde20bec3f50996 0xa54028826b01ea 0x2041bc40f58142 0x13540c180f50103))) (q (q (w 0x36414a805102fa 0x9ca07ac3f50142 0x3d4127829500a2 0xa5402880a10f8e) (w 0x3d60de86f68143 0xb3c03e8135077d 0xa7c259837911e6 0xc9c00780d5066a)) (q (w 0xafc1fa805101fe 0xbac12a81cc81ab 0xafc0a884b30442 0x135403d83f50632) (w 0xafc1fa81510966 0x132420741358632 0xa7c010803d01ae 0xd3c0168135048e)))) (q (q (q (w 0xa5406c80a1077a 0x4f43d4413586ca 0xa1c01a87bd0a16 0x18a41fa8051037a) (w 0x5f410f827882fb 0xa541a283bd0202 0x25c1b280d90142 0x4d4167829e8203)) (q (w 0x88406b812d06ca 0xfd42648101001e 0x82007c319057e 0x12cc1468151048e) (w 0xafc1fa84d5035a 0x364050800f0632 0x144040834e801f 0x2060078021852a))) (q (q (w 0x204212821d09a9 0x2061fa82bf01b2 0x47409c822f050d 0x6b41468379066a) (w 0x3c212801d09aa 0xa5421f8051057e 0x20401080d907ea 0x364126400f801e)) (q (w 0x132010c339066a 0x6f40108081801e 0x2060de80808043 0x84404980e502a9) (w 0xa44142828103c6 0x4f40cb82890016 0x14c4348860101ea 0xd1425787290a22))))))) (q (q (q (q (q (q (w 0x10c421a8099087e 0x1ea414a8a350866 0x3c3a08081032a 0x6f43de80210342) (w 0x10c4040806d00a2 0x2640108a35086a 0x2a010c295037a 0x81c14840818116)) (q (w 0x26600180fc8127 0xa42050c1bd0f79 0x2ba06cc2170426 0x85c14840af8326) (w 0x406045829a81fb 0x4762128239082d 0x366100810701b1 0x21a2096c02b0f51))) (q (q (w 0x27e3ee809f0266 0x4d618d827d0a05 0x4b209cc31d0309 0x784511417d82b6) (w 0x1e9c008815f0f56 0x4d409687a9037a 0x39410d85f90fc2 0x8340be86d304f6)) (q (w 0x6f43d3819f0022 0x19ec096c7a9025a 0x12240e9850282fb 0x60e18f83d30972) (w 0x255c19d810b03a5 0x60c3bf80230f1a 0x18ac2da83ff0da6 0x1acc0af868b0d1a)))) (q (q (q (w 0x2444096873b0e9a 0x1e9c01586f10336 0x8e0be87ab037a 0x75439185111459) (w 0x10143bf826f0f1a 0xac48883ff0da6 0xf8c0be87ab037a 0x1ea4096873b0046)) (q (w 0xc6403d82ee8047 0x4b6229834e8217 0xa420bec1570569 0x841a3418383f2) (w 0x8615f8289017e 0xa24059828f01b1 0x2f403640b38426 0x2fe000874080db))) (q (q (w 0x2fc001802b0db1 0x64e16a86da830b 0x9e20e6c2750125 0x6fc104806303b6) (w 0x18e12682870396 0x6c615b81b104f1 0x2060df82250101 0x33c1e2805d0205)) (q (w 0x20413c81cb06ca 0x31c1678305080e 0x76c14b405d8116 0x6c411282790276) (w 0x334081815700a6 0x6a029c399057e 0x56c03a401b8b1e 0xac415482428103))))) (q (q (q (q (w 0x43c276866302e2 0x17ac327893f02c2 0x126c19886910d16 0xd840b781f70cda) (w 0x61422781970242 0x2040aa80030326 0x2fc01181730006 0x1eda063c1390103)) (q (w 0x120c03640cd80a2 0x16d43e284b90e52 0x1ffc2fc85fd0fc2 0x112c20281a50db2) (w 0x1543e28218819f 0x1b643ff85f90fc2 0x33e22580cf04fa 0x9e2081c27d1479))) (q (q (w 0x6fc14081a10476 0x4e614882870396 0x9e409d836b05dd 0x2b603d8319015a) (w 0x14e0ab83ef00a5 0xb140d8815700c5 0x18e10382090086 0x55e20384090785)) (q (w 0x55a031c0630271 0x89418c82bf00a6 0x20401587b700c6 0x1eda029c103018e) (w 0x1b40684063880a 0x18c0298529042e 0x8c06380cf0206 0x2b2036c081017e)))) (q (q (q (w 0x8d40838291044a 0x5140f1801504b6 0x177c18c82bf0422 0x294412386550c02) (w 0x65c031805d00da 0x39408180530242 0x8c06380cf02aa 0x17f2029c0bf0102)) (q (w 0x86c00c80170256 0x113c0cb812104a2 0x1ef200bc27d147a 0xd0200cc02b02d2) (w 0x58408783ed023e 0x17ec2f388530bb6 0xa440f182110bf2 0x113c0cb812101ca))) (q (q (w 0xbdc438810a80bb 0xb6c011805d0862 0x1ca41b684050d72 0x12bc12b81ef03b2) (w 0x64c20287bd019a 0xb6c00c80170032 0x64c07280810046 0xd405f80c700a6)) (q (w 0xac03a86d8802f 0x5c13f83b28033 0xc2c03b801e80a7 0x7543948511027a) (w 0x5c01180190db2 0xd3c00b401f86c2 0xc3402d803a80bb 0x4f43c981330116)))))) (q (q (q (q (q (w 0x70c39485110382 0x7c02e81ff03aa 0x1bdc3de878506c2 0x5c13f802300a6) (w 0x7c113805c803f 0xee1b58258803f 0x5e00f81dd002d 0x7e0cb84570301)) (q (w 0x249432a40538032 0x6f4022838b0cc6 0x65c02980690f7a 0x2fc00b80230032) (w 0x21a40304053806a 0x1a2c0af405d8086 0x18e0ad801880c3 0xf4c340864f00c1))) (q (q (w 0x6436c815508ae 0x14c00b802300c6 0x14c03186da80a7 0xbc0914053806a) (w 0x26741f28595079e 0x79c13285df0c9e 0x6440d186910d16 0x3c445287c503ca)) (q (w 0x12c0ac814f0a22 0x2674370835b01e2 0x994345864f029e 0x12c0ac80ed01ba) (w 0x23fc348860112f6 0x1982017c0f106b6 0xa8405580b5000a 0x17441ad844508aa)))) (q (q (q (w 0x9a42d688ff0d22 0x3b406e897b005e 0x1ca447f86910c02 0x12c0ac814f03ae) (w 0x5c1ad80f10046 0x5c01180bf003e 0xac3de400580a6 0x2843dc401f800a)) (q (w 0x1aec00f82a7005f 0x5c01180050e86 0x5a4002c03500a6 0x1b14025c15b003f) (w 0x78410287b680a7 0x18e10b82ae80c3 0x24c02f81b5099d 0x6a036c2170512))) (q (q (w 0x1cc01382230222 0x24fc0b0816507da 0x342f388530bb6 0x86c3ea85f90bf6) (w 0x113c0758121032e 0x14c00f80170046 0x6c02581548037 0x674112800a8037)) (q (w 0xa9a025c25706d2 0x8c00f8251001a 0x6c05f801701e2 0x14e0308a22803f) (w 0xcb4013802900c9 0x10fc0bf816502c2 0x8442fc806d0bce 0x5640a780fd03c6))))) (q (q (q (q (w 0x7643948121032e 0x3c403081690f6e 0xa42032c257017e 0xda402582250412) (w 0xb44206404b84ae 0x5c025854102fe 0x92c08d404b84ae 0x10c02f830705d6)) (q (w 0xa44005807b01ae 0xda429f8225039a 0x95c16780610f6e 0x2c08685408017) (w 0x19402582cf09ea 0x7c03080530f6e 0x8c05f800302e6 0x6c0028257002e))) (q (q (w 0x2c40e84005806a 0xd6c11e400b82c6 0x7e0ee87bc8037 0x1932025c1dd0009) (w 0x1ca2029c00503a6 0x1ef400dc1d50036 0x5c025803500a6 0x1eda029c023000a)) (q (w 0x6c01a405f9446 0x5c01181bd0f7a 0x11200dc04b000a 0x2740af405f80be) (w 0x44c18f801c80c3 0x1b6c3de85010a06 0x6c01a805f00c2 0x8c00b80530096)))) (q (q (q (w 0x1a2c020818a80a7 0x1ef43db8a510c9e 0x6c01a805303a6 0x6e02580050046) (w 0x80c06c85f501f9 0x2cc19084b30366 0x60a020c2170426 0x7fc49c4053817a)) (q (w 0x8fc107844080bf 0x7441418793028e 0x8b40a1828900c6 0x139410b81bd0146) (w 0x1a142f7816f0c6a 0x1a442f5893f0c56 0x4841f6899d09da 0x193c4be84db079a))) (q (q (w 0xd6c28885310d16 0x1f4020406188ae 0x75439480610f0a 0x6c0028017037a) (w 0x1eda020c023006a 0xbc020806187fe 0x1060ac814f0096 0x14031c1dd005d)) (q (w 0xa4199822880cb 0x2a40e780b50192 0x2c2ca814704ca 0x25f404784e700de) (w 0x17ac327893f133a 0x1a4434585ef0ba2 0x39c29884e50d0a 0x14c394851106b6)))))))) (q (q (q (q (q (q (q (w 0x1400b8213042e 0x53c01a81210036 0x115c020815502b2 0xcba005c02300ca) (w 0x2c3db804503a6 0x6c00280650a52 0x74c0f887bc8017 0x1ef43f286da8083)) (q (w 0x1040ad801d0096 0x72c0d74053800a 0x70c1668291050e 0x140441781ff038a) (w 0x104029804b0f7a 0x10600d8005002e 0x73c199838303e9 0xa742f981530156))) (q (q (w 0x90c33286690bc2 0x26740b884e109ce 0x58433b83e50baa 0x17bc2f5864f0806) (w 0x1a44345866d055a 0x15427280df0d0a 0x5c020835b02be 0x48400d8005041a)) (q (w 0x2c0cd8023089e 0x16002834f006a 0x1400881dd02d9 0x1406283588017) (w 0x5c0778784802f 0x142c1ad86f7027a 0x8c0de800b005e 0x184002801102da)))) (q (q (q (w 0x44031816c8017 0x2141344017800a 0x6ec047806f0b26 0x1a1440685ef133a) (w 0x48449f868b0c9e 0x219c34885eb08ae 0x3d40c58023000a 0x14008816d002e)) (q (w 0x2c0aa8159029e 0x11409e83d28017 0x5c294850b06b6 0x8c00587b70dea) (w 0x134002400b800a 0x5dc185401b837a 0xfb411583270512 0xe5409e868b0c9e))) (q (q (w 0x14285845706c2 0x5c01a80230242 0x3540a0402f8016 0xbc3c2831d0076) (w 0x6f400286d901fe 0xbe005801b07ea 0x49c019813d008d 0x8c22b852906c2)) (q (w 0x6f400280170a16 0x2c00d802f0122 0xce18c80a4805f 0x3e4019840b053d) (w 0x4f41a283990786 0xfd4002850b0046 0x1e1401a8319057e 0x2c00d81bd005e))))) (q (q (q (q (w 0xd9415d4033802e 0xb0c04a80210076 0xbc3c283190066 0x2c00d83f5037a) (w 0x2fc12987b68037 0x2c0c380050022 0x2fa005c01b002e 0x5e0028011003e)) (q (w 0xeca00dc18f0039 0x12342f1401f87c6 0x2674201816100ae 0x4840cd80070fee) (w 0x1d4c22787850dee 0x193c34885eb0d72 0x19fc34685b50d16 0x14285800b0046))) (q (q (w 0x9c08a4021802e 0x13b41f6810f091a 0x2674201854902c2 0x1bdc090819b000e) (w 0x193c2da802105b6 0x1a44345868d0bd6 0x1ae400b850b0cfe 0x2c22780050ea6)) (q (w 0x2e43ca40178046 0xbe07380710043 0xd5446c81ab0676 0x8c08483ff0546) (w 0x4405f800b006a 0x5c00d8017000a 0x440d380be8037 0x5c00d8325000a)))) (q (q (q (w 0x193c52880348037 0x2c011867f0d16 0x13a019c0050a16 0xc942f0835b1286) (w 0x54003826302a6 0xd34094813f001a 0xf34241848d0456 0xfac08783ed0556)) (q (w 0x2674276840302c2 0x279c49f833d13d6 0xa8c01a81210336 0x193c2da86450066) (w 0x1a3c40685eb0bbe 0x1a14348868b0d1a 0x1400d850b0cfe 0x5c011800b089e))) (q (q (w 0x2c0848022800f 0xf4c00b400b800a 0x1e01a800b000e 0x2e0a4814d046d) (w 0x24e451881e303d1 0x4600880be801b 0x4200ac3e3075d 0x160038005069e)) (q (w 0x41c401400787c2 0x14135824f0026 0x9fc0e5817c8027 0x21040fe80ae802f) (w 0x1e4c0ea8939011a 0xa2a00dc00504d6 0x1436c801b0742 0x8e21380048037)))))) (q (q (q (q (q (w 0x12019c2390009 0xfec002403b87fa 0x11e23a80048083 0x8ca025c2f30009) (w 0x1094002404f800e 0x15631d800480a7 0x1202bc37b0009 0x16400240618ff2)) (q (w 0x18e136800480b3 0x12032c39d0009 0xa64002406d85c2 0x1ce135800480df) (w 0x1203ac4010009 0xa2c002407785d2 0x20644e800480fb 0x1203cc0790009))) (q (q (w 0x5e400240858352 0xfe01f8004811b 0x12047c3ad0009 0x1dd4002409181c6) (w 0x25610580048127 0x1204ec1df0009 0xd7c00240a1824a 0x2960ca80048147)) (q (w 0x12054c1f30009 0x1c03540ab8372 0x1ae0b38004800f 0x12018c0310009) (w 0xeac0024097812e 0x1608e8004815b 0xf5200dc0ef0035 0xb4c0568293037e)))) (q (q (q (w 0xd3c00d8013011e 0x10d41ea401b8f7a 0x28416980ad0526 0x102036c08f00da) (w 0x10609d82790096 0x6c008801300d9 0xb4c056401387a6 0x102009c013007e)) (q (w 0x24027401b8396 0x18c0d980d88013 0x12e10b82130166 0x5d2036c33706e5) (w 0x29c15f8063010a 0x11c04d4063842e 0xb640494047807e 0x114c03c408f807e))) (q (q (w 0x99c0654079887e 0x304027409380e6 0xdc04f409b8566 0x1aa01bc30b01f6) (w 0xb640e28279042a 0xfc03980f3010e 0x76403b80a300de 0x21e047854080d7)) (q (w 0x1b644ae84dd0019 0x203431580e9048a 0x314342868b0f26 0x3600987851062) (w 0x24e4229825f0f25 0x12c40a87b70db2 0x1e141a7800d03fe 0x1c068400d8026))))) (q (q (q (q (w 0x1b6400c80e90f26 0x1ae400687410006 0x1ef400987850ea6 0xce421f838e800f) (w 0xc451a822f05b2 0x5415f8057010a 0x4c3c280730f6e 0x1e4a006c06f000e)) (q (w 0x342298a2d0606 0x1c00987850db2 0xdc3de850b069e 0x114c5168792801b) (w 0x20543db86d91272 0x3428881ff00c6 0x1e141a781d50e52 0x3600387bd0026))) (q (q (w 0x1b6406980f7013d 0x1343a080930006 0x4c3c2806f001a 0x1b40434007800e) (w 0xfc039807700d6 0xc36c804d0122 0x4c3c281dd0e82 0xc20a400d800e)) (q (w 0x1e1400381dd0e82 0xb0402e40318026 0x11c01680f70086 0x34028814b036e) (w 0x640698031040e 0x1343a080030db2 0x4c3c2800703ba 0x2ac1248504800f)))) (q (q (q (w 0x3600382a300ca 0x1e1c36683a10ef5 0x74c28283250026 0x1a241c582a30a02) (w 0x2c0f6402d800e 0x36c1658389009e 0x1abc0b0895d0a2a 0x18ac32287490d9e)) (q (w 0x9401380290bd6 0x1a44345868f018a 0x1e4285815f0bd2 0x2e003838b0056) (w 0xd54005802f0db5 0x45c01a819b005a 0xac1c58689001a 0xc940de8013008a))) (q (q (w 0xa8c282850103a6 0x4dc000400b800e 0xac06186910c02 0xe2c034817306c2) (w 0x6f4009800b008a 0x9f417a400d800e 0x2c00680070022 0x3600380750017)) (q (w 0x40b9800300fd 0x1c00583ff001a 0x74c28040018026 0x1e03d80a88007) (w 0x264401380490135 0x18ac0e480b705ca 0x1a4434586410ba2 0xd6c0f588310112))))))) (q (q (q (q (q (w 0x17c005c00100e2 0x1b641a786f70f0a 0x882003c7bd000e 0xe401e817b020a) (w 0x3600082130c22 0xd2c28a83871055 0x1a3434785b50c8a 0x1edc0af84530336)) (q (w 0xe840ff81c3001a 0xd3c07387530d72 0x1e4c00086d90dee 0x452787bd000e) (w 0x1b3c0058034800f 0x1a1440689ef0ef6 0x142c022848902be 0x1a24118800300b2))) (q (q (w 0x1c01181bd0056 0x8c46d400b8002 0xa009c007001b 0x1c01186890042) (w 0x1e1c038835501ce 0xffc00586db0026 0x1e03e8003800e 0x135c00780670149)) (q (w 0xafc18681510966 0x4641cf400b80a6 0x974138827706f2 0x13340d684b3051a) (w 0x2c093843f013a 0x11400a82bf00a6 0x400387850006 0x40f586f68017)))) (q (q (q (w 0x272005c00b069e 0x70c0528001038e 0x11413f81ff002e 0x3e00380030016) (w 0x40414381bf0835 0xc34045805b0402 0x12bc005800304fe 0x28b2009c001001e)) (q (w 0x14440098793025a 0x1b6400781d50e52 0x1c005827f003a 0x1ef40008a4f0006) (w 0xda2001c003003e 0x774001400780aa 0x413b80828007 0x3e52780008017))) (q (q (w 0x662008c0030021 0xcc19f803b022e 0x13bc00d401380a6 0x5600080110312) (w 0x25403d8a050081 0x284019808d0632 0x6e00180be802f 0x191428a837d0029)) (q (w 0x1edc04a87ff0bfe 0x28400280330792 0x2640b487bd006a 0xc015801b0032) (w 0x6c00c8099002e 0x112422d8012800b 0x27340e4834b087e 0x17fc3f085db0c8a))))) (q (q (q (q (w 0x1ef44e585f90bf6 0xd416982ed06d2 0x20403d80a90f26 0x3c400284af00a6) (w 0x4e01987530036 0xfc169800705d9 0x1f840af87bd00f6 0x4c3db86e90bf2)) (q (w 0x3400d80050066 0x1c00686d8800f 0x27a40048412800f 0x2ec070812f0c06) (w 0x122c15681310436 0x1afc0c684b90002 0x18040cf86a10d8e 0x16d4345862b0d22))) (q (q (w 0x1422982410d1a 0x1c04c815502e6 0x1fa000c0030036 0x2600d80070132) (w 0x1c004800100d1 0x5ac51c40018006 0x57422985f90fc2 0x404b83190f6e)) (q (w 0x4409a801b000a 0x4d436c40038002 0xe00080110006 0x1440f7800b00c1) (w 0x443de803f0296 0x4409a80010006 0x9f41d940038002 0x6c04c86d90022)))) (w 0x780030002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h28 h44 h52 h58 h60 h64 h73 h84 h90 h91 h92 h94 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u78 := (R u14 Z652 14)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1588,(R Z2615 u52 52),Z3619⟩,⟨Z500,(R u37 Z1908 37),Z2804,Z3866⟩,⟨Z804,(R Z2221 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4007⟩,⟨(R u71 Z1167 71),Z2385,Z3307,Z4135⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z1657 u92 92),(R u100 Z2681 100),Z3690⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1974 7) 37),Z2841,Z3895⟩,⟨Z877,(R u100 Z2264 100),(R u121 Z3142 121),Z4058⟩,⟨Z1198,Z2430,Z3337,Z4151⟩⟩,⟨⟨(R u71 Z332 71),(R Z1787 u36 36),Z2754,Z3759⟩,⟨(R u7 Z719 7),(R u100 Z2055 100),Z2886,Z3941⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z2322 101),(R Z3205 u122 122),(R Z4076 u60 60)⟩,⟨(R u91 Z1384 91),Z2476,Z3430,Z4167⟩⟩,⟨⟨Z386,(R u100 Z1869 100),Z2783,Z3803⟩,⟨Z768,(R (R Z2141 u44 44) u58 58),(R u57 Z2923 57),(R Z3983 u84 84)⟩,⟨(R Z1098 u30 30),(R u14 Z2348 14),(R Z3262 u123 123),Z4119⟩,⟨(R u94 (R Z1550 u78 78) 94),Z2541,Z3519,(R u94 (R Z1550 u78 78) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1598 91),Z2627,Z3635⟩,⟨(R u91 Z525 91),(R u37 Z1915 37),Z2811,Z3875⟩,⟨(R Z808 u78 78),Z2252,Z3105,Z4011⟩,⟨(R u71 Z1175 71),Z2392,Z3313,Z4139⟩⟩,⟨⟨(R u14 Z267 14),(R u37 (R u1 Z1678 1) 37),(R u100 Z2690 100),Z3708⟩,⟨(R u14 Z602 14),(R u101 (R u71 Z2000 71) 101),Z2855,Z3909⟩,⟨Z917,Z2268,Z3158,(R Z4062 u60 60)⟩,⟨Z1202,Z2437,Z3359,(R Z4155 u60 60)⟩⟩,⟨⟨(R u7 Z338 7),(R u100 Z1846 100),Z2762,Z3764⟩,⟨(R u7 Z725 7),(R u57 Z2067 57),Z2898,Z3949⟩,⟨Z1027,Z2332,(R Z3232 u64 64),Z4087⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2486,Z3437,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),(R u37 Z1880 37),Z2790,Z3825⟩,⟨(R u14 Z772 14),(R Z2166 u122 122),(R u57 Z2927 57),(R Z3989 u84 84)⟩,⟨(R u94 Z1117 94),Z2361,Z3293,Z4123⟩,⟨Z1557,(R (R Z2565 u52 52) u58 58),Z3531,Z1557⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1627 u28 28) u30 30),(R Z2642 u123 123),Z3647⟩,⟨Z546,(R u101 Z1936 101),Z2821,Z3879⟩,⟨(R u1 Z823 1),Z2256,(R u57 Z3112 57),Z4015⟩,⟨Z1187,Z2409,Z3318,Z4143⟩⟩,⟨⟨(R u7 Z315 7),(R Z1734 u36 36),(R u101 Z2729 101),Z3715⟩,⟨(R u14 Z657 14),(R Z2033 u36 36),Z2862,Z3925⟩,⟨(R Z943 u27 27),(R u37 Z2284 37),(R (R Z3183 u30 30) u58 58),Z4068⟩,⟨Z1224,(R (R Z2458 u44 44) u64 64),Z3382,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),(R u100 Z1853 100),Z2767,Z3780⟩,⟨(R u71 Z745 71),(R u121 Z2096 121),Z2908,Z3953⟩,⟨Z1038,(R u14 Z2339 14),(R Z3236 u64 64),Z4095⟩,⟨(R Z1472 u30 30),(R u57 Z2493 57),Z3458,(R Z1472 u30 30)⟩⟩,⟨⟨(R u14 Z453 14),(R u101 Z1892 101),Z2794,Z3829⟩,⟨Z777,Z2170,(R u121 Z2940 121),(R Z3993 u84 84)⟩,⟨(R u7 Z1145 7),Z2372,Z3297,(R Z4127 u60 60)⟩,⟨Z1569,Z2580,Z3610,Z1569⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1631 u28 28) u64 64),Z2675,Z3665⟩,⟨(R (R Z571 u28 28) u44 44),Z1958,Z2834,Z3883⟩,⟨Z865,(R u100 Z2260 100),(R u57 Z3124 57),Z4054⟩,⟨Z1194,Z2415,Z3327,Z4147⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1752 100),(R u101 Z2742 101),Z3722⟩,⟨Z705,Z2051,(R (R Z2881 u52 52) u64 64),(R Z3933 u60 60)⟩,⟨Z973,(R u101 Z2310 101),(R u94 Z3194 94),Z4072⟩,⟨(R Z1234 u84 84),Z2462,Z3390,Z4163⟩⟩,⟨⟨(R u71 Z367 71),(R u100 Z1865 100),Z2772,Z3786⟩,⟨Z758,(R u121 (R u73 Z2109 73) 121),(R u57 Z2919 57),(R Z3957 u60 60)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u14 Z2344 14),Z3252,Z4115⟩,⟨(R u94 (R u90 Z1533 90) 94),(R u121 Z2516 121),Z3506,(R u94 (R u90 Z1533 90) 94)⟩⟩,⟨⟨(R u73 Z470 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2798,Z3833⟩,⟨Z794,Z2203,(R u57 Z3011 57),(R Z3997 u84 84)⟩,⟨Z1151,(R Z2380 u78 78),Z3301,Z4131⟩,⟨Z1583,(R Z2591 u122 122),Z3615,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1589,(R Z2616 u52 52),Z3620⟩,⟨(R (R Z514 u9 9) u27 27),(R u37 Z1909 37),Z2806,Z3868⟩,⟨(R Z805 u78 78),(R Z2222 u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4008⟩,⟨(R u71 Z1171 71),Z2386,Z3308,Z4136⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1666 1) 37),Z2684,Z3691⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z1988 71) 101),Z2843,(R Z3899 u84 84)⟩,⟨Z880,Z2265,(R u121 Z3143 121),Z4059⟩,⟨Z1199,Z2432,Z3339,Z4152⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1788 u36 36),Z2755,Z3760⟩,⟨(R u7 Z720 7),(R u100 Z2056 100),Z2887,Z3944⟩,⟨(R (R Z995 u28 28) u52 52),Z2325,Z3211,Z4077⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2482,Z3432,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u100 Z1870 100),Z2784,Z3818⟩,⟨(R u14 Z769 14),(R Z2142 u58 58),(R u57 Z2924 57),(R Z3984 u84 84)⟩,⟨(R Z1101 u30 30),(R u14 Z2349 14),(R Z3263 u123 123),Z4120⟩,⟨Z1553,(R (R Z2562 u52 52) u58 58),Z3521,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1603,Z2632,Z3641⟩,⟨(R u91 Z529 91),Z1931,Z2813,Z3876⟩,⟨(R Z810 u78 78),Z2253,(R u57 Z3106 57),Z4012⟩,⟨Z1182,Z2394,Z3314,Z4140⟩⟩,⟨⟨(R Z270 u5 5),Z1712,Z2700,Z3710⟩,⟨(R u14 Z609 14),Z2011,Z2856,Z3918⟩,⟨Z921,(R u100 Z2269 100),(R (R Z3179 u58 58) u64 64),Z4063⟩,⟨Z1212,Z2444,Z3372,Z4156⟩⟩,⟨⟨(R u7 Z340 7),(R u100 Z1847 100),Z2764,Z3775⟩,⟨(R u71 Z739 71),(R u57 Z2070 57),Z2901,Z3950⟩,⟨Z1028,(R u14 Z2333 14),(R Z3233 u64 64),Z4089⟩,⟨Z1447,Z2487,Z3439,Z1447⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R u37 (R Z1888 u5 5) 37),Z2791,Z3826⟩,⟨(R u14 Z774 14),(R Z2167 u122 122),(R u57 Z2928 57),(R Z3990 u84 84)⟩,⟨(R u94 Z1120 94),Z2366,Z3294,Z4124⟩,⟨Z1562,(R Z2566 u58 58),Z3534,Z1562⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2644 u123 123),Z3651⟩,⟨(R Z567 u28 28),(R u101 Z1937 101),Z2824,Z3880⟩,⟨(R u1 Z825 1),(R u100 Z2257 100),(R u57 Z3116 57),Z4016⟩,⟨Z1189,Z2411,Z3319,(R Z4144 u60 60)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1735 u36 36),(R u101 Z2732 101),Z3716⟩,⟨(R (R u14 Z675 14) u30 30),(R Z2034 u36 36),Z2869,Z3927⟩,⟨(R u91 Z961 91),Z2299,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4069⟩,⟨Z1228,(R Z2459 u64 64),Z3384,Z4160⟩⟩,⟨⟨(R u71 Z362 71),(R u100 Z1854 100),Z2768,Z3782⟩,⟨(R u71 Z748 71),(R u121 (R u73 Z2100 73) 121),Z2909,Z3954⟩,⟨(R Z1049 u5 5),Z2341,Z3237,(R Z4097 u60 60)⟩,⟨(R Z1499 u89 89),(R u57 Z2497 57),Z3477,(R Z1499 u89 89)⟩⟩,⟨⟨Z455,(R u101 Z1895 101),Z2795,Z3830⟩,⟨Z778,(R Z2191 u44 44),(R u121 Z2942 121),(R Z3994 u84 84)⟩,⟨(R u7 Z1146 7),(R Z2377 u78 78),Z3298,Z4128⟩,⟨(R Z1574 u27 27),Z2583,Z3612,(R Z1574 u27 27)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u100 Z2676 100),Z3670⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),Z2836,Z3884⟩,⟨Z868,Z2261,(R u121 Z3132 121),Z4055⟩,⟨Z1195,Z2418,Z3328,Z4148⟩⟩,⟨⟨(R u71 Z322 71),Z1755,(R u101 Z2745 101),Z3733⟩,⟨(R u7 Z713 7),Z2052,(R Z2882 u52 52),Z3935⟩,⟨Z976,(R u101 Z2313 101),(R u94 Z3199 94),Z4073⟩,⟨(R u57 Z1253 57),Z2463,Z3424,Z4164⟩⟩,⟨⟨(R u71 Z368 71),(R u100 Z1866 100),Z2773,Z3787⟩,⟨(R u14 Z759 14),Z2117,(R u57 Z2920 57),Z3958⟩,⟨Z1076,(R u14 Z2345 14),(R Z3258 u123 123),Z4116⟩,⟨(R u94 (R u90 Z1537 90) 94),(R u121 Z2519 121),Z3510,(R u94 (R u90 Z1537 90) 94)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1905,Z2799,Z3835⟩,⟨Z801,(R Z2217 u123 123),(R u57 Z3013 57),(R Z3998 u84 84)⟩,⟨(R u71 Z1161 71),(R Z2381 u78 78),Z3302,Z4132⟩,⟨(R u91 Z1584 91),(R Z2592 u122 122),Z3616,(R u91 Z1584 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u91 Z1592 91),(R Z2618 u52 52),Z3632⟩,⟨(R (R Z519 u9 9) u27 27),(R u37 Z1910 37),Z2807,Z3873⟩,⟨(R Z806 u78 78),Z2250,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4009⟩,⟨(R u71 Z1172 71),Z2388,Z3309,(R Z4137 u60 60)⟩⟩,⟨⟨(R u14 Z261 14),(R u37 (R u1 Z1672 1) 37),(R u100 Z2685 100),Z3696⟩,⟨(R Z597 u92 92),(R u101 (R u71 Z1997 71) 101),Z2847,Z3901⟩,⟨(R u90 Z908 90),(R u100 Z2266 100),(R u121 Z3144 121),Z4060⟩,⟨Z1200,Z2434,Z3351,Z4153⟩⟩,⟨⟨Z334,(R u100 Z1799 100),Z2758,Z3762⟩,⟨(R u7 Z722 7),Z2057,Z2888,Z3945⟩,⟨(R (R Z996 u28 28) u52 52),Z2329,Z3230,Z4078⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2484,Z3433,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u37 Z1873 37),Z2786,Z3820⟩,⟨(R u14 Z770 14),(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57),(R Z3985 u84 84)⟩,⟨(R Z1102 u30 30),Z2356,Z3291,Z4121⟩,⟨Z1555,(R (R Z2563 u52 52) u58 58),Z3525,Z1555⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1606,Z2639,Z3644⟩,⟨(R u91 (R u73 Z535 73) 91),(R u101 Z1933 101),Z2815,Z3877⟩,⟨(R u1 Z814 1),(R u100 Z2254 100),(R u57 Z3110 57),Z4013⟩,⟨Z1183,Z2401,Z3316,Z4141⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1729,(R u37 Z2710 37),Z3712⟩,⟨(R (R Z625 u5 5) u9 9),Z2025,Z2858,Z3921⟩,⟨Z924,Z2276,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4064⟩,⟨Z1217,Z2450,Z3373,Z4157⟩⟩,⟨⟨(R u7 Z341 7),(R u100 Z1849 100),Z2765,Z3776⟩,⟨(R u71 Z740 71),(R u57 Z2076 57),Z2906,Z3951⟩,⟨Z1030,Z2335,(R Z3234 u64 64),Z4091⟩,⟨(R Z1469 u30 30),Z2488,Z3449,(R Z1469 u30 30)⟩⟩,⟨⟨Z440,(R u101 Z1889 101),Z2792,Z3827⟩,⟨Z775,(R Z2168 u122 122),(R (R u57 Z2929 57) u58 58),(R Z3991 u84 84)⟩,⟨Z1129,Z2367,Z3295,Z4125⟩,⟨Z1563,(R (R Z2567 u52 52) u58 58),Z3536,Z1563⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2646 u123 123),Z3661⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1939 101),Z2832,Z3881⟩,⟨Z833,(R u100 Z2258 100),(R u57 Z3117 57),Z4050⟩,⟨Z1191,Z2412,Z3321,Z4145⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u100 Z1749 100),(R u101 Z2734 101),Z3718⟩,⟨(R (R u14 Z676 14) u30 30),(R Z2036 u36 36),Z2875,Z3929⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 Z2304 101),(R u94 Z3188 94),Z4070⟩,⟨(R Z1229 u84 84),(R (R Z2460 u44 44) u64 64),Z3385,Z4161⟩⟩,⟨⟨(R u71 Z365 71),(R u100 Z1860 100),Z2770,Z3783⟩,⟨(R u71 Z749 71),(R u121 Z2102 121),Z2910,Z3955⟩,⟨(R (R Z1070 u69 69) u81 81),(R u14 Z2342 14),Z3246,Z4099⟩,⟨(R u94 (R u90 Z1527 90) 94),(R u57 Z2499 57),Z3500,(R u94 (R u90 Z1527 90) 94)⟩⟩,⟨⟨(R u14 Z458 14),(R u101 Z1896 101),Z2796,Z3831⟩,⟨Z790,(R Z2193 u44 44),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3995 u84 84)⟩,⟨(R u7 Z1148 7),(R Z2378 u78 78),Z3299,Z4129⟩,⟨(R Z1578 u27 27),(R Z2588 u122 122),Z3613,(R Z1578 u27 27)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u94 Z1634 94),Z2678,Z3677⟩,⟨Z574,(R u37 (R u7 Z1971 7) 37),Z2837,Z3885⟩,⟨Z871,Z2262,(R u121 Z3136 121),Z4056⟩,⟨Z1196,Z2420,Z3331,Z4149⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1763 u66 66) u97 97),Z2748,Z3752⟩,⟨(R u7 Z714 7),Z2053,(R (R Z2884 u52 52) u64 64),Z3937⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z2316 101),(R u94 Z3200 94),Z4074⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2465,Z3425,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z1867 100),Z2780,Z3789⟩,⟨(R u14 Z761 14),(R (R Z2138 u44 44) u58 58),(R u57 Z2921 57),Z3959⟩,⟨Z1088,Z2346,(R Z3259 u123 123),Z4117⟩,⟨(R u94 (R u90 Z1539 90) 94),(R u121 Z2525 121),Z3512,(R u94 (R u90 Z1539 90) 94)⟩⟩,⟨⟨(R u90 Z482 90),(R u37 Z1906 37),Z2802,Z3854⟩,⟨Z802,(R Z2219 u123 123),Z3095,Z4001⟩,⟨(R u71 Z1163 71),Z2382,Z3303,Z4133⟩,⟨(R u91 Z1585 91),(R Z2593 u122 122),Z3617,(R u91 Z1585 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u91 Z1597 91),(R Z2619 u52 52),Z3633⟩,⟨(R u91 (R u73 Z522 73) 91),(R u37 Z1912 37),Z2808,Z3874⟩,⟨(R Z807 u78 78),(R u100 Z2251 100),(R (R Z3103 u92 92) u123 123),Z4010⟩,⟨(R u71 Z1174 71),Z2389,Z3310,Z4138⟩⟩,⟨⟨(R u14 Z264 14),(R u37 (R u1 Z1677 1) 37),(R u100 Z2687 100),Z3707⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1999 71) 101),Z2850,Z3907⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u100 Z2267 100),(R u121 Z3149 121),Z4061⟩,⟨Z1201,Z2435,Z3352,Z4154⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1817 u67 67) u97 97),Z2760,Z3763⟩,⟨(R u7 Z723 7),Z2064,Z2889,Z3946⟩,⟨Z1025,Z2330,Z3231,Z4085⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2485,Z3434,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u37 Z1879 37),Z2788,Z3823⟩,⟨(R u14 Z771 14),(R Z2164 u122 122),(R u57 Z2926 57),(R Z3988 u84 84)⟩,⟨(R u94 Z1113 94),Z2358,Z3292,Z4122⟩,⟨Z1556,(R Z2564 u52 52),Z3528,Z1556⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1614,(R Z2641 u123 123),Z3645⟩,⟨(R u91 Z538 91),(R u101 Z1934 101),Z2817,Z3878⟩,⟨(R u1 Z817 1),Z2255,(R u57 Z3111 57),(R Z4014 u60 60)⟩,⟨Z1184,Z2404,Z3317,Z4142⟩⟩,⟨⟨(R u7 Z306 7),Z1732,Z2722,Z3713⟩,⟨(R (R Z649 u69 69) u78 78),Z2031,Z2859,Z3923⟩,⟨(R Z938 u27 27),(R u37 Z2278 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4065⟩,⟨Z1223,(R (R Z2456 u44 44) u64 64),Z3375,Z4158⟩⟩,⟨⟨(R u7 Z343 7),(R u100 Z1852 100),Z2766,Z3778⟩,⟨(R u71 Z742 71),(R u121 Z2093 121),Z2907,Z3952⟩,⟨Z1032,(R u14 Z2336 14),(R Z3235 u64 64),Z4093⟩,⟨(R Z1470 u30 30),(R u57 Z2490 57),Z3452,(R Z1470 u30 30)⟩⟩,⟨⟨(R u14 Z451 14),(R u101 Z1891 101),Z2793,Z3828⟩,⟨Z776,(R Z2169 u122 122),(R u121 Z2939 121),(R Z3992 u84 84)⟩,⟨(R u7 Z1132 7),Z2369,Z3296,(R Z4126 u60 60)⟩,⟨Z1568,Z2573,Z3589,Z1568⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1630 u30 30) u64 64),Z2674,Z3663⟩,⟨(R (R Z570 u28 28) u44 44),Z1957,Z2833,Z3882⟩,⟨Z864,Z2259,(R u57 Z3118 57),Z4051⟩,⟨Z1193,Z2414,Z3322,Z4146⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1750 100),(R u101 Z2738 101),Z3719⟩,⟨(R (R u14 Z678 14) u30 30),(R u100 Z2049 100),(R (R Z2880 u52 52) u64 64),Z3931⟩,⟨Z971,(R u101 Z2307 101),(R u94 Z3193 94),Z4071⟩,⟨(R Z1230 u84 84),(R (R Z2461 u44 44) u64 64),Z3386,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 Z366 71),(R u100 Z1861 100),Z2771,Z3784⟩,⟨(R u71 Z751 71),(R u121 (R u73 Z2106 73) 121),Z2911,Z3956⟩,⟨(R (R Z1072 u69 69) u81 81),Z2343,Z3247,Z4114⟩,⟨(R u94 (R u90 Z1531 90) 94),(R u57 Z2503 57),Z3501,(R u94 (R u90 Z1531 90) 94)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R u101 Z1901 101),Z2797,Z3832⟩,⟨Z791,Z2200,(R u57 Z3010 57),(R (R Z3996 u60 60) u84 84)⟩,⟨(R u7 Z1149 7),(R Z2379 u78 78),Z3300,Z4130⟩,⟨(R Z1579 u27 27),(R Z2589 u122 122),Z3614,(R Z1579 u27 27)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R u94 Z1636 94),(R u100 Z2679 100),Z3689⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1973 7) 37),Z2839,Z3886⟩,⟨Z876,(R u100 Z2263 100),(R u121 Z3137 121),Z4057⟩,⟨Z1197,Z2427,Z3335,(R Z4150 u60 60)⟩⟩,⟨⟨(R u71 Z331 71),Z1765,Z2753,Z3758⟩,⟨(R u7 Z716 7),(R u100 Z2054 100),(R (R Z2885 u52 52) u64 64),(R Z3940 u84 84)⟩,⟨(R Z993 u52 52),(R u101 Z2320 101),(R u94 Z3204 94),Z4075⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2468,Z3427,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z370 71),(R u100 Z1868 100),Z2781,Z3791⟩,⟨Z765,(R (R Z2140 u44 44) u58 58),(R u57 Z2922 57),(R Z3980 u84 84)⟩,⟨Z1092,(R u14 Z2347 14),(R Z3260 u123 123),Z4118⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z2537 u81 81) u97 97),Z3515,(R u94 (R u90 Z1544 90) 94)⟩⟩,⟨⟨Z493,(R u37 Z1907 37),Z2803,Z3861⟩,⟨Z803,(R Z2220 u123 123),(R (R Z3099 u122 122) u123 123),Z4002⟩,⟨(R u71 Z1165 71),Z2383,Z3304,Z4134⟩,⟨(R u91 Z1586 91),Z2594,Z3618,(R u91 Z1586 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
