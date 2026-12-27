import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2294949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436144742) (lf 57349) (lf 57349)) (lf 1333091880732508168) (lf 1531274456545771540) (lf 16712007896)) (node (node (lf 5436219409) (lf 12886310976) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681310224) (lf 68725987057693) (lf 3178773)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691372703) (lf 1013431976446263456) (lf 3211591)) (node (lf 87046201075363972919820304) (lf 745549) (lf 62129856929895) (lf 3211631))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 122060287959238) (lf 2072812)) (node (node (lf 46730922074131) (lf 1474627) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 123709890863261) (lf 3178785)) (node (node (lf 121506572230805) (lf 136352864600136) (lf 121506572230805) (lf 121506572230805)) (lf 4362477601) (lf 16040927463) (lf 3211601)) (node (lf 123708011454609) (lf 7315628109) (lf 140203773452463) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 8707655931444491223180) (lf 123709622493385) (lf 17114710238)) (node (node (lf 47830433718291) (lf 1491023) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 69825364451415) (lf 3424553)) (node (node (lf 4228112407) (lf 17047347326) (lf 4228112407) (lf 4228112407)) (lf 5704884293) (lf 1117024664621465768) (lf 3359067)) (node (lf 1351717) (lf 1695943) (lf 132507192074417) (lf 3408255))) (node (node (node (lf 253959) (lf 105564391079976) (lf 253959) (lf 253959)) (lf 12819243183) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 1261021641035644936) (lf 117660227125306) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 173731159162908) (lf 53332689952801) (lf 3277117)) (node (node (lf 53328528793629) (lf 136354475212896) (lf 53328528793629) (lf 53328528793629)) (lf 1646665) (lf 8389533805) (lf 3375461)) (node (lf 100616656707747) (lf 132506252353737) (lf 8121147495) (lf 1491079)))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 120960776315076) (lf 8389615675)) (node (node (lf 11879456905) (lf 1695916) (lf 11879456905) (lf 11879456905)) (lf 106114751783085) (lf 105180088500219139439820828) (lf 3227927)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309487) (lf 1925283) (lf 3375433)) (node (lf 106113677910169) (lf 876611) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 999917878962077846) (lf 2089087)) (node (node (lf 46730922074117) (lf 14228553812) (lf 46730922074117) (lf 46730922074117)) (lf 3959840787) (lf 139103053717661) (lf 3359011)) (node (node (lf 720662262378037388) (lf 14228774996) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953567392) (lf 15503777959) (lf 3375445)) (node (lf 1335331) (lf 14832738501) (lf 62129856946257) (lf 3539321))) (node (node (node (lf 900803498022609030) (lf 116558702215196) (lf 900803498022609030) (lf 900803498022609030)) (lf 1433647) (lf 119311307448473) (lf 140203706269886)) (node (node (lf 100615985504407) (lf 15033876576) (lf 100615985504407) (lf 100615985504407)) (lf 3959840811) (lf 105785658223678075989245982) (lf 3195179)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 13691846853) (lf 7449976939) (lf 3211615)) (node (lf 95119098552483) (lf 53331750395977) (lf 8892402629997261095088) (lf 3539327))) (node (node (node (lf 647215) (lf 13892911144) (lf 647215) (lf 647215)) (lf 12819226791) (lf 122060556427418) (lf 3178761)) (node (node (lf 119307280507029) (lf 138550948364346) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956091) (lf 1585320401457250336) (lf 3350935)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 1477224663142154308) (lf 13429788193594314408012) (lf 3506533)) (node (lf 100617059360931) (lf 8855446076609906966728) (lf 7986798679) (lf 12886007872)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 120960574849172) (lf 8255266875)) (node (node (lf 1543675923) (lf 15436447846) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 123709890977949) (lf 3408153)) (node (node (lf 18143888236565) (lf 16643981379) (lf 18143888236565) (lf 18143888236565)) (lf 140200551866527) (lf 23891640356) (lf 3490121)) (node (lf 106113677893785) (lf 1925327) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 136903762043093) (lf 69826975096895)) (node (node (lf 117108525703317) (lf 16107602032) (lf 117108525703317) (lf 117108525703317)) (lf 12148048020) (lf 9298154428528259072156) (lf 3309861)) (node (node (lf 990879889489035404) (lf 15436734566) (lf 990879889489035404) (lf 990879889489035404)) (lf 565315) (lf 132506789404841) (lf 3490133)) (node (lf 3422871587) (lf 15906480269) (lf 1657386792662171728) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 136904298930329) (lf 3227907)) (node (node (lf 963857191877664902) (lf 16912924796) (lf 963857191877664902) (lf 963857191877664902)) (lf 12752216218) (lf 123710025162911) (lf 3211569)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 56630687899719) (lf 1941739) (lf 3342687)) (node (lf 94569275629730) (lf 62128917192777) (lf 1007735) (lf 10470088732))) (node (node (node (lf 1433759) (lf 126455112319016) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 53332555816989) (lf 3195149)) (node (node (lf 720660063086346376) (lf 12885549120) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705567) (lf 123710025212065) (lf 3473729)) (node (node (lf 53328528777233) (lf 138554572243056) (lf 53328528777233) (lf 53328528777233)) (lf 110514274869385) (lf 139104396091597) (lf 3424615)) (node (lf 1384489) (lf 6107619411) (lf 25233924214) (lf 1105999)))) (node (node (node (node (lf 2483200005) (lf 12215058456) (lf 2483200005) (lf 2483200005)) (lf 1342130966160039970) (lf 12618104422856248672278) (lf 8389615725)) (node (node (lf 3422740499) (lf 17047060606) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 123709890928845) (lf 3522841)) (node (node (lf 85837127537679366701088780) (lf 117661166649416) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9371810785588483047582) (lf 1892455) (lf 3260747)) (node (lf 123708011454621) (lf 6241787981) (lf 140203907735783) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 12080873500) (lf 40134926082057) (lf 40134926082057)) (lf 130304007577765) (lf 123709622509721) (lf 14093884496544902398014)) (node (node (lf 116558702772373) (lf 12483739706) (lf 116558702772373) (lf 116558702772373)) (lf 12752183462) (lf 53332690034719) (lf 3309863)) (node (node (lf 4228128799) (lf 16644694136) (lf 4228128799) (lf 4228128799)) (lf 46734412161093) (lf 136905372803273) (lf 3424599)) (node (lf 1351843) (lf 647239) (lf 1657386792661942320) (lf 3506557))) (node (node (node (lf 112161729937549) (lf 11544100904) (lf 112161729937549) (lf 112161729937549)) (lf 7449468967) (lf 9150562459341049888920) (lf 3293443)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (lf 8389140539) (lf 9371954918371161129118) (lf 3391803)) (node (node (lf 14966841503) (lf 138552827412566) (lf 14966841503) (lf 14966841503)) (lf 127008023060679) (lf 1941613) (lf 3473761)) (node (lf 56628003282983) (lf 101553310987325458780586000) (lf 1007667) (lf 1409159))) (node (node (node (lf 3288473609) (lf 139649252048936) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 68725987057749) (lf 3260687)) (node (node (lf 972865490711134344) (lf 123158187999296) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405487) (lf 1013431976714764496) (lf 3178821)) (node (node (lf 53330676293657) (lf 139654889193596) (lf 53330676293657) (lf 53330676293657)) (lf 8560262138234951729288) (lf 1135039063399416012) (lf 3359083)) (node (lf 26940786647049) (lf 51132995624981) (lf 2040040) (lf 14362001415))))) (node (node (node (node (node (lf 286725) (lf 16107044871) (lf 286725) (lf 286725)) (lf 1333091880732491784) (lf 1531270608053633044) (lf 8523849851)) (node (node (lf 9731940489) (lf 1409091) (lf 9731940489) (lf 9731940489)) (lf 11216124826914795094032) (lf 68725718556749) (lf 3195157)) (node (node (lf 10404369013426501148690) (lf 139650862661696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117047) (lf 1013430876934635680) (lf 3227975)) (node (lf 88521357631641) (lf 876621) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 999917878962077846) (lf 2072796)) (node (node (lf 46731190509587) (lf 13423247432) (lf 46731190509587) (lf 46731190509587)) (lf 132503030800529) (lf 139103322218653) (lf 3211553)) (node (node (lf 121506572230797) (lf 138551887888456) (lf 121506572230797) (lf 121506572230797)) (lf 1441187619047604256) (lf 131407277777095) (lf 3244369)) (node (lf 8265006124671624773784) (lf 14027432133) (lf 8855513644349823500462) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 109961632350236) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907596) (lf 136904298930389) (lf 17114710206)) (node (node (lf 47830836387863) (lf 1695926) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 69825364451359) (lf 3457321)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 5704818693) (lf 1080992019110232232) (lf 3391835)) (node (lf 2751766563) (lf 1827023) (lf 132507191877809) (lf 3441023))) (node (node (node (lf 385031) (lf 11274838056) (lf 385031) (lf 385031)) (lf 16040468655) (lf 14967087323) (lf 3482023)) (node (node (lf 1261025489527685128) (lf 123157785346106) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1564735) (lf 53332555735073) (lf 3309885)) (node (node (lf 35736342749209) (lf 138553498501216) (lf 35736342749209) (lf 35736342749209)) (lf 40136939708425) (lf 7584194637) (lf 3391845)) (node (lf 127004935774371) (lf 123709085524113) (lf 8121147479) (lf 12482723847)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 14026940553) (lf 14228488276) (lf 14026940553) (lf 14026940553)) (lf 132503030849709) (lf 105181121531399715726917660) (lf 3277079)) (node (node (lf 119857371906203) (lf 15033172035) (lf 119857371906203) (lf 119857371906203)) (lf 105015911309471) (lf 15705358498) (lf 3408201)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 122060220711062) (lf 69827243663455)) (node (node (lf 10182728842672787832836) (lf 14362771542) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12148048020) (lf 139103053652125) (lf 3457315)) (node (node (lf 990879889489084564) (lf 14362001487) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115624206496) (lf 1071984270166769830) (lf 3391829)) (node (lf 2617548835) (lf 15906480325) (lf 62129856946225) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 117658213859356) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719403) (lf 136903762026649) (lf 3162371)) (node (node (lf 118209782161559) (lf 15436529766) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124557991190806554) (lf 123710025195735) (lf 3260715)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 14228717765) (lf 7449960491) (lf 3244383)) (node (lf 99517145063587) (lf 62127843418185) (lf 1085498367919390896) (lf 10200743943))) (node (node (node (lf 9961593105864873607174) (lf 116559507521576) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 1810525) (lf 3211529)) (node (node (lf 88520954929289) (lf 139650460008506) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956079) (lf 1585320401323032608) (lf 3375425)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 1477220814650114056) (lf 139104396091627) (lf 3539301)) (node (lf 127005875298467) (lf 5839167571) (lf 2039929) (lf 1105987)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 32438747488291) (lf 1761367) (lf 8255135803)) (node (node (lf 1812111379) (lf 16107536496) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 139103053766869) (lf 3424537)) (node (node (lf 2214830101) (lf 16912449603) (lf 2214830101) (lf 2214830101)) (lf 140200551833775) (lf 23891312676) (lf 3162443)) (node (lf 123705863938201) (lf 1925339) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125925) (lf 119311441764505) (lf 69826438225983)) (node (node (lf 117110136316053) (lf 16644472952) (lf 117110136316053) (lf 117110136316053)) (lf 12148048020) (lf 1826911) (lf 3326245)) (node (node (lf 1302559) (lf 16107044943) (lf 1302559) (lf 1302559)) (lf 581699) (lf 136904835915977) (lf 3539285)) (node (lf 10699336765825203077155) (lf 8707854109071898083468) (lf 1657386792662171696) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (lf 4228243499) (lf 136903761928345) (lf 3252619)) (node (node (lf 1253401) (lf 17047142526) (lf 1253401) (lf 1253401)) (lf 104466155389082) (lf 140202833862815) (lf 3309873)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 98530627489893313900199942) (lf 15906726059) (lf 3375457)) (node (lf 1368103) (lf 53331750363153) (lf 974931) (lf 11274616839))) (node (node (node (lf 927837191354318982) (lf 131952670539816) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 68725718605909) (lf 3162383)) (node (node (lf 7969714099905612644488) (lf 13893107776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11732417495893935505438) (lf 123710025179297) (lf 3506497)) (node (node (lf 53330676293661) (lf 139654083887216) (lf 53330676293661) (lf 53330676293661)) (lf 8560262142083443769540) (lf 139104396091565) (lf 3457383)) (node (lf 26940786663461) (lf 5839151123) (lf 25233924214) (lf 1695879)))) (node (node (node (node (lf 4630683653) (lf 102264782405656) (lf 4630683653) (lf 4630683653)) (lf 96218878664867) (lf 12618104419007622332438) (lf 8389501021)) (node (node (lf 82814444134824463330082835) (lf 1491124) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607917) (lf 139103322218709) (lf 3195163)) (node (node (lf 88521223397525) (lf 123158724870216) (lf 88521223397525) (lf 88521223397525)) (lf 1581121) (lf 1612353545167495238) (lf 3293515)) (node (lf 106113677861009) (lf 7315529805) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 12215091228) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739076749) (lf 136903762043081) (lf 14093884496544365527102)) (node (node (lf 116560313417877) (lf 12886392896) (lf 116560313417877) (lf 116560313417877)) (lf 12752183446) (lf 69825498701911) (lf 3326247)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 5167980613) (lf 136905372803241) (lf 3473751)) (node (lf 11476983971) (lf 778319) (lf 1657386792527724592) (lf 3539325))) (node (node (node (lf 139271) (lf 12080971816) (lf 139271) (lf 139271)) (lf 7449600047) (lf 1794139) (lf 3326211)) (node (node (lf 18143619751945) (lf 12482895930) (lf 18143619751945) (lf 18143619751945)) (lf 8389091357) (lf 1843297) (lf 3506491)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 963883583378350214) (lf 7584194667) (lf 3490145)) (node (lf 10846892702916925472774) (lf 101553901283135817486237712) (lf 679987) (lf 1474567))) (node (node (node (lf 5435957257) (lf 1474732) (lf 5435957257) (lf 5435957257)) (lf 62126769446953) (lf 53332555767837) (lf 3293455)) (node (node (lf 972865490711117960) (lf 126456722931776) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3195205)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 3391851)) (node (lf 10920688686960707141640) (lf 46734814781461) (lf 2040024) (lf 14362402902))))) (node (node (node (node (node (lf 155655) (lf 16107233392) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 12544200348022960848916) (lf 8389615723)) (node (node (lf 10805715085) (lf 13423181896) (lf 10805715085) (lf 10805715085)) (lf 11216124835161333678096) (lf 51132995575837) (lf 3277077)) (node (node (lf 102815008792731) (lf 1695811) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 1925351) (lf 3260743)) (node (lf 106113677910173) (lf 745551) (lf 62129856929839) (lf 3309935))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 122060287959190) (lf 16980476124)) (node (node (lf 15944596496389) (lf 1474639) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607889) (lf 139103053717709) (lf 3293473)) (node (node (lf 88521223348365) (lf 139651399532616) (lf 88521223348365) (lf 88521223348365)) (lf 106115624206496) (lf 128108608413863) (lf 3293521)) (node (lf 8265006124671624741008) (lf 14832771277) (lf 9372022478413690945710) (lf 3473785))) (node (node (node (lf 110512261243017) (lf 10469629980) (lf 110512261243017) (lf 110512261243017)) (lf 1062944631225090188) (lf 123709622493337) (lf 17114579134)) (node (node (lf 10256524826167014998022) (lf 14228570196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4228341811) (lf 69825364418591) (lf 3506473)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 97926090784102505085681668) (lf 1117020816129196200) (lf 3178845)) (node (lf 2751766533) (lf 1958095) (lf 1085498367919587536) (lf 3473791))) (node (node (node (lf 385055) (lf 109962437656616) (lf 385055) (lf 385055)) (lf 11745452199) (lf 14832853147) (lf 3514795)) (node (node (lf 1261025489527668744) (lf 126456320278586) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356244527) (lf 1585320401457348688) (lf 3326269)) (node (node (lf 53328528793625) (lf 139653010145376) (lf 53328528793625) (lf 53328528793625)) (lf 44535120453641) (lf 68727060930637) (lf 3424613)) (node (lf 100617059377319) (lf 132505178546321) (lf 8523800679) (lf 12483354682)))) (node (node (node (node (lf 1335431) (lf 16912539772) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 120960776315028) (lf 8523833435)) (node (node (lf 11879587985) (lf 14362706006) (lf 11879587985) (lf 11879587985)) (lf 106114751783081) (lf 123709890978005) (lf 3326231)) (node (node (lf 119859250970779) (lf 15435874371) (lf 119859250970779) (lf 119859250970779)) (lf 140200551866551) (lf 7315431461) (lf 3424585)) (node (lf 123708011454623) (lf 1794253) (lf 69826438324327) (lf 3441009))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 97318390292621) (lf 123709622509781) (lf 69827243663423)) (node (node (lf 10182981046450943836164) (lf 15033860192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1482916) (lf 8265136760400524181660) (lf 3522851)) (node (node (lf 990879889489084556) (lf 15033172047) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115624206496) (lf 136905372803303) (lf 3424597)) (node (lf 2885984291) (lf 13758931085) (lf 62129856716849) (lf 3219847))) (node (node (node (lf 1207006482650996740) (lf 123155772080156) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 136904298930377) (lf 3187075)) (node (node (lf 118209782210711) (lf 16107618416) (lf 118209782210711) (lf 118209782210711)) (lf 105015911211163) (lf 140202833862875) (lf 3309867)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 14228750533) (lf 13355992209000642732074) (lf 3277151)) (node (lf 99517413499043) (lf 62128917192781) (lf 1085498367650955440) (lf 10201653272))) (node (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 53332555817045) (lf 3227913)) (node (node (lf 119307280507017) (lf 12885450816) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956063) (lf 123710025212121) (lf 3408193)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 1477224663142154248) (lf 132507057873069) (lf 3359079)) (node (lf 127005875364007) (lf 6107603027) (lf 25233924214) (lf 13422362631)))) (node (node (node (node (lf 4630585349) (lf 11543969816) (lf 4630585349) (lf 4630585349)) (lf 58827831861283) (lf 52232641372183) (lf 2072701)) (node (node (lf 3422724115) (lf 16644407416) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 121510733455517) (lf 3473689)) (node (node (lf 6241394717) (lf 13422420040) (lf 6241394717) (lf 6241394717)) (lf 140200551833759) (lf 195720318058532) (lf 3195211)) (node (lf 106113677893777) (lf 128657491869900) (lf 110621361574202983892762670) (lf 3539313))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125901) (lf 123709622509769) (lf 14093884496544902529118)) (node (node (lf 117110136348821) (lf 16912908412) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 53332690034775) (lf 3211559)) (node (node (lf 2214846491) (lf 16107823216) (lf 2214846491) (lf 2214846491)) (lf 680003) (lf 136904835915945) (lf 3359063)) (node (lf 11208532131) (lf 1695823) (lf 13577312605488510795824) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 7449468971) (lf 9150593986187843240136) (lf 3260675)) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (lf 12550750362) (lf 140202699612375) (lf 3326257)) (node (node (lf 12819095703) (lf 131955757547606) (lf 12819095703) (lf 12819095703)) (lf 98531217785703672605851654) (lf 16040943787) (lf 3408225)) (node (lf 25841275035683) (lf 62127843385361) (lf 974899) (lf 11275395112))) (node (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 51133398294557) (lf 3211535)) (node (node (lf 972865490711134356) (lf 116561118134336) (lf 972865490711134356) (lf 972865490711134356)) (lf 11732696719070832476190) (lf 123710025113761) (lf 3522881)) (node (node (lf 35736342700049) (lf 138555109113976) (lf 35736342700049) (lf 35736342700049)) (lf 7969930299079227113608) (lf 132507057627309) (lf 3506535)) (node (lf 22542605918217) (lf 1744981) (lf 3080313) (lf 14227767303)))) (node (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 12618104422856248573974) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 12483723322) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 123709890928797) (lf 3277083)) (node (node (lf 88521223397517) (lf 126457259802696) (lf 88521223397517) (lf 88521223397517)) (lf 4362592305) (lf 1612353545167495206) (lf 3342667)) (node (lf 123705863905425) (lf 6241755205) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 102265050841116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792728653582860428) (lf 119311441666201) (lf 14093884494345342271550)) (node (node (lf 1237015) (lf 1491011) (lf 1237015) (lf 1237015)) (lf 12282282134) (lf 53332690001951) (lf 3375401)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 5704851525) (lf 132506789159081) (lf 3490135)) (node (lf 1368227) (lf 909391) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 253969) (lf 12215189544) (lf 253969) (lf 253969)) (lf 11879702699) (lf 6376104027) (lf 3350935)) (node (node (lf 10330320810210796666888) (lf 13893058618) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8389140509) (lf 53332690051153) (lf 3195197)) (node (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 1035941177416278150) (lf 68727060930667) (lf 3514795)) (node (lf 10847144907794593103878) (lf 132506252353741) (lf 1666398940255895602) (lf 1474695))) (node (node (node (lf 3288604689) (lf 1491116) (lf 3288604689) (lf 3288604689)) (lf 62125695639569) (lf 68725987057741) (lf 3326223)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 1013431976714764448) (lf 3227973)) (node (lf 87045020344130017658339344) (lf 8560262142083443753096) (lf 1135037413930401964) (lf 3178861)) (node (lf 1333091880732508196) (lf 51132995510293) (lf 16712007896) (lf 15033171975))))) (node (node (node (node (node (lf 286727) (lf 16643981319) (lf 286727) (lf 286727)) (lf 1044931881915957412) (lf 1531274456545656852) (lf 8389615707)) (node (node (lf 10805715081) (lf 1409103) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 68725718556701) (lf 3211543)) (node (node (lf 120407194837147) (lf 14227767363) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117023) (lf 1892515) (lf 3342663)) (node (lf 123705863954589) (lf 876623) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 118761685827734) (lf 16980476124)) (node (node (lf 46731190542357) (lf 1695924) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 121510330736797) (lf 3326241)) (node (node (lf 121506572181645) (lf 14227767375) (lf 121506572181645) (lf 121506572181645)) (lf 12953567408) (lf 16040911047) (lf 3342673)) (node (lf 8265006124671490523280) (lf 15906513101) (lf 1974385) (lf 3506553))) (node (node (node (lf 756688309946753158) (lf 13892812828) (lf 756688309946753158) (lf 756688309946753158)) (lf 1062946280693858444) (lf 136903762026697) (lf 140203706269886)) (node (node (lf 10256777031044682629126) (lf 14362787926) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228341787) (lf 105784551419033653416149022) (lf 3522857)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 117111747322053) (lf 1925227) (lf 3277149)) (node (lf 1315073083908046852) (lf 1712209) (lf 1085498367919587504) (lf 3506559))) (node (node (node (lf 647199) (lf 11274936360) (lf 647199) (lf 647199)) (lf 12819226795) (lf 14967070875) (lf 3547567)) (node (node (lf 84122774184073) (lf 131953878499386) (lf 84122774184073) (lf 84122774184073)) (lf 35738356244511) (lf 1585320401457348640) (lf 3277119)) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (lf 44535120437257) (lf 8389501005) (lf 3457381)) (node (lf 127005875314855) (lf 132506252353681) (lf 8523800663) (lf 12885426183)))) (node (node (node (node (lf 1327238) (lf 17046757502) (lf 1327238) (lf 1327238)) (lf 1044931881915941000) (lf 118761551593620) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 15033794656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 139103322218715) (lf 3375385)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 23891640388) (lf 3457353)) (node (lf 88521223381137) (lf 1925325) (lf 69826438324271) (lf 3457393))) (node (node (node (lf 1630343) (lf 136349643374616) (lf 1630343) (lf 1630343)) (lf 130304007577771) (lf 119311441764553) (lf 69826975227967)) (node (node (lf 99516339658901) (lf 15436513382) (lf 99516339658901) (lf 99516339658901)) (lf 1482900) (lf 9298167940976811278492) (lf 3227941)) (node (node (lf 990878240020267148) (lf 15435874383) (lf 990878240020267148) (lf 990878240020267148)) (lf 12953452704) (lf 132506789404873) (lf 3473749)) (node (lf 3422855203) (lf 15906611405) (lf 62129722499121) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 123709622395033) (lf 3195139)) (node (node (lf 819742003801809030) (lf 16644489336) (lf 819742003801809030) (lf 819742003801809030)) (lf 12752216234) (lf 140202833862871) (lf 3178801)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 16040960235) (lf 3318163)) (node (lf 99517413531813) (lf 53331750395921) (lf 1085497268139327664) (lf 10469212167))) (node (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 68725987057755) (lf 3326217)) (node (node (lf 88520954912905) (lf 109964048269376) (lf 88520954912905) (lf 88520954912905)) (lf 69823216705583) (lf 123710025212113) (lf 3440961)) (node (node (lf 35736342732817) (lf 136355548954736) (lf 35736342732817) (lf 35736342732817)) (lf 1477224663142137864) (lf 139104127639725) (lf 3408231)) (node (lf 8486285992611741450374) (lf 5704933395) (lf 25233924214) (lf 13422878792)))) (node (node (node (node (lf 4630618117) (lf 12080840728) (lf 4630618117) (lf 4630618117)) (lf 1342104577880973346) (lf 12618104422856248672326) (lf 68727732019293)) (node (node (lf 1812127763) (lf 16912842876) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 139103053766813) (lf 3490073)) (node (node (lf 6241361941) (lf 116561655005256) (lf 6241361941) (lf 6241361941)) (lf 9371810785588751483038) (lf 195720318058532) (lf 3244363)) (node (lf 123705863938193) (lf 5436448837) (lf 140203907735787) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 11544002588) (lf 40133852274697) (lf 40133852274697)) (lf 97318390243469) (lf 136904298930391) (lf 14093884496544902529086)) (node (node (lf 98966516727957) (lf 17047126142) (lf 98966516727957) (lf 98966516727957)) (lf 104465886920854) (lf 69825498701915) (lf 3227943)) (node (node (lf 2214846487) (lf 16643981391) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 128108608430249) (lf 3408215)) (node (lf 11476967587) (lf 663631) (lf 13577312605488510795824) (lf 3473789))) (node (node (node (lf 112160656195725) (lf 139648446742556) (lf 112160656195725) (lf 112160656195725)) (lf 4228243495) (lf 8265118743802991411352) (lf 3285391)) (node (node (lf 13745439023113) (lf 12482797626) (lf 13745439023113) (lf 13745439023113)) (lf 4362559517) (lf 8265145767599913156766) (lf 3359035)) (node (node (lf 14966579351) (lf 136353804124246) (lf 14966579351) (lf 14966579351)) (lf 98531217821735768159698950) (lf 1925291) (lf 3440993)) (node (lf 56627600613411) (lf 62128917192721) (lf 1007699) (lf 1409031))) (node (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 62126769446959) (lf 53332555767885) (lf 3244303)) (node (node (lf 972861642219094152) (lf 117660629778496) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691405495) (lf 123709622460577) (lf 3547567)) (node (node (lf 53328528744465) (lf 139654620758136) (lf 53328528744465) (lf 53328528744465)) (lf 8560226109437932765320) (lf 139104127393965) (lf 3539303)) (node (lf 26940786663433) (lf 51132995625029) (lf 16712007896) (lf 14228185172)))) (node (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 119311441649815) (lf 16980476124)) (node (node (lf 15944596496403) (lf 12886376512) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 139103322218701) (lf 3522845)) (node (node (lf 86322065875085) (lf 131954818023496) (lf 86322065875085) (lf 86322065875085)) (lf 4362592289) (lf 1612353544697462822) (lf 3178833)) (node (lf 123708011454617) (lf 7315497029) (lf 140203773485287) (lf 3408249))) (node (node (node (lf 92919001391241) (lf 105563585773596) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907620) (lf 136903762043033) (lf 115457101795695841518534718)) (node (node (lf 17044108140563) (lf 13423263816) (lf 17044108140563) (lf 17044108140563)) (lf 104465886920854) (lf 69825498701855) (lf 3408169)) (node (node (lf 6375596059) (lf 17046683727) (lf 6375596059) (lf 6375596059)) (lf 4899512325) (lf 136904835670185) (lf 3539287)) (node (lf 1400995) (lf 1712335) (lf 132507192107185) (lf 3383707))) (node (node (node (lf 647185) (lf 102265856147496) (lf 647185) (lf 647185)) (lf 11879702695) (lf 6376087579) (lf 3416479)) (node (node (lf 1261025489527685140) (lf 116560715481146) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 173727132631068) (lf 53332690051105) (lf 3244349)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 1035945575865442438) (lf 8389501035) (lf 3539297)) (node (lf 96218610196643) (lf 132505178579089) (lf 8523817079) (lf 1490951))) (node (node (node (lf 5436088337) (lf 12483657786) (lf 5436088337) (lf 5436088337)) (lf 62126769446929) (lf 53332555702301) (lf 3391763)) (node (node (lf 10404224882845128286226) (lf 136352327729216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691372719) (lf 1013431976714698912) (lf 3162439)) (node (lf 87046200935750735069642768) (lf 647245) (lf 1957999) (lf 3309933)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 16712007896) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2294949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c52a850e96b716044cb4b5988f210025abc53916ab11342ff4b538bae10025a8c33d0a1d2d3e1e8836e969b10dc2fd4b4b83ae147a4fbc1e113ed29761a8851e931b0a64144807285030a044c6806a8d331a64287476782da13aa34cca5d0ecd1a4e3d186928ccf199c34c46758cea01aa5a4c3510a352d1e05a82ae82a7054c08646c38a6617da331c6630d852d1622685fa8cbf197c3764b4388a617ea5a0c06b0e3e1eac3394b3f8f3a17ca3b1c1e70571197e32f8762967b17b459dc9910a212ce62f18b3787d62cd62f98a1b08011b063d186c09667029c5884b3193de13aa332c1d30d2e080433286c49347080c19189a30d812cbe1e8817906de0c8c4d1870c965b0f442754abd957a197c3cf85f30ba6144c52a84028e2f1c5c1c54b2b93d22c5a594c20301ca2c9e36187910d292c9651e86be9647032c2134b21867a145a58fc1d303f92c760bc80de963711ec58b4b19867a28d258bc33d080d2c5617182b8962710fc2fd4b1182da2c3e01c80e4961b11442fd4b0b81960aea584c5e10be503ae0758204960f14f42e74b0583c20ae238cc7470caf0e2c32b87189607074c28f4b0180aa091a57ec0390bea2bf40704aff8bea037c57ec7a715f71d7434b4af993461a4a4e4c18b13912bde1e8836c95eb032c15e47638ec6144239ac7bf0e692bce17b82d095e3119408542f580d60bd4373c6790f061b9a577c08d00e52bb60648072851f0a3c0394aeb8a0e003a148c2a5052201ca574c3050c852b9e2b58ae58ae20e52571c0cb08492b861ac84208e27177c2f74263811a098c039464d8c9a1c4c1c54adf8196299a56ec587097618ea56dc7ad0c9d2b6613f83d70b75069e16884670c91068e0d1806d034d2b5e03c807706452b562a4850e95a7054c23384d895a30fac20c463d86d601ec1b4463b8c7a174431d45d58baa176431c4acf8f6a1cb63d1872c955b0a4c5564acd85ba20d2565c21f059d2b2655b8073158f041418582d0956f087455b4ac58b0e16c2561c35908552b0605c82ae957f197c55ec7630a252aee05c82b295731c541c54a89816a2a2255bc309059d2ad62ac861e95671fa44ef4a23946a288c3974ab1861e0c440394aaf899e1912556c1c904092aae20688a89553087c16a4aa781622a2232ec30b05750bee346838b0cba1c7217cc2f905f52a9625d863895030b4416a814b15012a8e05782ae95430c3c1674a9f83ca2a7618482b6953714e42fb4a998946188a54bc7f713bd2a561948a93860a0c1c0394a91841a06d410749ff93fe1db2547c2f705752a3610f823e95170c3415d4a8989521032543c50907292a161918a8385c60b42540c26700e529fe1d4834c94fb07341594a7b839a0ab253cc1bd001d29de2ac8a7588d6187a539c2970ae6173a538c5e30be129be0e78297041d29b61d583a90c3d29ae2b9861e8e0b1e0c38246638cc61e92534c9850561299e1ac8426943b28742f64a6594461e92531c303057529861068a01041d297e3e689de94bb1e443db4a5b888e17f252cc3030c85295e0f0800e85f70bec0394a558ece1e443974a539166294640489de949f00b40074a4383ca290a526c1e1056d292e1308a49829601ca523c00f148b078415e4a4385fe0ada34fc6670d3d26fe2f089be932326443b14a41851a01ca3ecc7d913bd28fe3c58a3d8f661d8a51dc1cb055928e629f85fc946f0dec1bc83a30699198627586610ead28d61f58402946715cc31049a5934a0c8a518c6610f4217ba4dac3230deb26d437a469b8f5a1a6a517c805001d28b6404800e93d313ac395c9e90e5528ae50d8406945328a4149829711f928a644082a11125289e0e48a258fba003a511c6630ece144a4dfc513137e1d8a510c7d9001d287e23d84068d931eb43644a1d8806286e4ce879e9433114c3004a178fee24a40394a158fd2003a3b2c7a30ec9284e3f2800e8d971e0c3654a1188a610f44ab4a0f85421732506c7bd0ea5282e0a9810a94130ea41a44a07886217ea502c00f140706e41564a01836a003a4ffc7bf0f1127f62c4858113f701ac1c5867513f31eb438a49f785720af40aa80d093eb0cdc20749f38952188a4f8c4b30c8927be379875b8eba1d6a4f6c44b0bf927ae3d889e98f661d524f3c9b10f1527963de87888ee31e8c3b849e381660aba4f0c47b02e6139a3dec7bf0f79277e4c282ac93bb1e8c3d049db8eda14724ecc9ab0f39275e084846893ab12ec27349d3883227463e187398f461ce24e7c5590c41273625084910729272e18186449393067403947978f2e17724e3c06b007a19cc3d58668938b02d415949c3809e091a4e0c7070cfb01ac32e867c937f197c4dec79f0bdd26ee24084e69373013c04749b785360caa4dac5f30cce1ea24d9c09d055d1cc633287308457091c12181b7045526c63d987b0935f112c2fd49ad8ec226ae3df876c935306e428549a78a7617e24d2c7a113471e8c3774653801601ac32787ad0ce9194600586530ca126863c88766933f199c37a499d8f661caa4cdc09d056526661a0899780160e2c328879b0e2d196e005865d0cb526562f789938f6226463d9879e931f01ac141898d8ce61eac367498b839e0ab24c4c197030e01ca4c3c199065526160e5800e9307236446f8981867a0ffa4bfc1b7001d25f61e6847f09d525ee23884b509cd) (q (ReplayFast.packedGroup 6 0x2a962f38aa4989317942c38636988f304c40a4c45839a1e42621c6590e060d52616c53918593106386878c987f0cf42894c3d8e1a1f0a61dc3c70b7530e634a86cd8e1e16ea10cc06b0cf21b3434e821902020b2a61bc4b7097e27ea61ac03502ee0392572c039040522264448ae5112530ce1f78400986310dc2fb4c2f8a6630b621d85f6965f00e413d8b2e8a97183c31b82cb04aa152c03587850b2530ae5c38638985320ac2838790984f29ec3a74c2594f628ba611ca7b0f0530861e689fa982f1c343ad8c16983f04340964c1d8a5a17e260dc179182d30660e082ac982f00e41e88b0f06de0ff42754c158382266a609ca7b0f21304642a82d711d1303e4ac843b1245303653d8a12981729ec3bc4bb794f628b25c4cb8909cd2bde01c8af696c31a4c5b04b9d877227041ab4b8d906e2e0e16b887e957314b42fb47fb921624b43fe86528fe70f043a086528fdf0bdc1928b8d13191f5614983248fa30ebc1d584108f7f041418582d28f670c3416747ad88ca0b523d5c21d043e1ba403947a3848615b41ca479b8ffe003a3ccc80d001d1e463e6800e8f1f1f8400747838fee003a3bdc7fb001d1de63e8800e8ee7203c007475d8faa003a3a7c7ef001d1d0e3f983948e831fc4007401f803e003a39ec02f001d0f063f5800e86bf0f041af435b87820d6a1aec3c106b91ba63f9800e86af0ee41ab435587720d521a9c3b906a50d5e199835686ab0ccc1aa435386660d4a372c6e90dc91b5637486d48d771ba435d46b38dd21aca353c6e90d4d1a36374868c8cdf1ba4337438b8e9e0e2a035c74f00d5002e3a7800a8d4b1d3c35247258e9e1c9232ac7830ca91ade3cd86b68d5f1e6c35746898f361a22381c79b0e051bfe3d68ab88c9f1eb432746fb8f5a1bea36ec7ad0db91a0e3d686828ce31eb433846738f5619ca37bc7ab0dfd06ce37b81b28d8f1bdc363470d8f461c322eec7b30bb91aa63d986a88cff1ecc33f409b8f66026a36cc7b30db11c6e3ae873c8e231d7438846778f2219da387c7910f1d1ab63c887728d571e44387454d8f7e1532230c7bf08c119ee3df867a8bbb1e642ee454d8ef21532354c77b0a9911863a084608cff1d0c230438b8e360e2a0d9c6ad036519ee35481b28cef1aac0d9409b8cfe026a035c67b00d519ce339806a8cb319dc035400b8cb2002a32ac655001527365ce8bb68e2b0ef438a49c78042271a2d1c53d1705165646e89cc83bb00940ee41db804a076a062c02301890f6e1db83da8b270ef42c944c9877a1652263c3bb09910fa61dd84c6868b0cc41a2403d804200f201dc02100750d5e013835686ab009c1aa4353804e0d4a1ecc3b707b1031e01180c6878b0c343244263878a098a023c029008d01260148048877f0efc1f440d180560342067c02b019d07be01681ee89b30f142d143c38786136226bc3c309ad16961e285a4809700a402540ef805203ba604c12115e12b4e1e18ad297b32a4c269864717b213fa603c3030659301634586798cf201aa56dc00b15b61a1a373cbdb0b710bce37382f293f30e2c4fc87488c9f193c0054c03867a0daa600c07b04050886110823e97ff15fc28e4bfd88f226525fdc38d072615e236bc7bf0dad292e0468a4a932b265430e4bf9899a19121d3c3a7011d170e26984ff0b86191a5fbc29d051601ca3cbc7bf0f2d0f9602083e48e2b0e2c2c987150f5a1e025fac7bd0f392fce259842097e3033415d4bef88c619123b6c7bf0eda146a211c0cb08451f9646e87e497db153c32049938c061c4c4c9861c8f631ec430e4beb83d6003a5f4c02b005a0ada3d0c6030bbe1e825f3c5f513222c825f2c23d0ab22f8e0e0851097c3131426089fa97bf2ef41ff4bdd89662f6e2bf86488d431a840354bd580d605f4350c6730f561a823d0c5ef0f421e8c5ea4bd9878e2f5e2bf85b897ab1ed45e84bd38b0e1472214c35908512f462b0861c8dcf1b9c03546798f0619e25e7c5df11a52f3623282d09373178c46343e587ca26e25e5c29b065d2f262ba85ca978f0b8c19542fd85fa0caa4e6c9cd10792f1629785990b99276e3df89da9787165c2b685ca97832a4c03982890655286e1f58a1b0be12efe11182ce977b0fec2894bbb87d61002400c801001d2ee60218bad05712ede2e685cf075e153c1ca4bb58afe18da5d9c46308412ec605e841887530ea41d28372975f02f415f4227844e0b525d6c30105fe01ca5d5c33706e52ea6016802f0a552e9e267842094830a7c5204ba586260c540394ba3819603e25d0c7350f392e7e01f808e973b0f141df85cc9737175c1ff47b18f621ecc5ccc79f0be92e5e1f5841a972b0aec5c9c02b001d2e461e885ba971f0ae40f28073171b032415d4b8b83ce0af23f2c7e500e52e2605e8b87896610925c2c1c9043e08f25c1c2a31703010c1064b7f87e212d420b4b7d8f6a18725bdc6030c712de6027818f0261192e3d5864b00151bf63cd86fc96ef1e843d1878c96eb02f420d466d8f3619b250dca1b07fd2dce1b484170e6a1c225b8c5710c3d2dbe149832681df021c07780488d7b26ac35e46018a76180238ec71d07152db60e982c08d2f1a5c3ae87a70be12dae1e9836c94930af415d826914912da62aa85c896cf203c5344b65813a03925b1c3d10bea198633087a096c31d5c2754b5f817a2bfa5aec3eb067a) (ReplayFast.packedGroup 6 0x16c031880f850a0802163c7bd0c1212dc23082c716f508de407894110ae2264098823711a52f3e2ef8bcf101e250442b8899126b08dc0984805813a201449a8851112604c411b88cc9b0f0fb41ff4d038bea1e9c3ad879f133a1ea43338c9b167230d458b86ff0e421d241ed84eb09ca059426343f787ee1c5c353803501ca01f46af8d63199f333c32846a78dfe1d2438e86a70bea35742ef879f133a1ea4333879d0f7a35cc0c082ef15fe039431c803307d20fac0608d0287ef17d43ce87bd0bbe33443f388ed11e21e7c3d486670d8e1c6401a80e500fa357c164c201147a358c28783f70f2e0aa4164864f0d521ad42c681dc8e3317d46ae879d0f7a177c38c8cd185de163e2c786368e3317d43d4866719ba19d432c80e500661e7c51e8cd10a2108de0278bad046d122638c8488846f0aac11b83249b0b120c2b2861c9b0709f403f85ba9b030edc1dd84e49aff0cd419883fe9afb050409e82ca826b35dc2fa879f147a34dc4ce87a90cce321467b81349af71c7c1ec4d758bea1e94387879f136218242b0861d08f211cc2418d751af30edc1de85b09aeb17d43cf8a3d1aea35de1fe850e9aeb17d43cf8a3d1a6e1ea43338d1b133a33dc6ba4be397c60aca09ac09b04ea09f466e81371aee038204dc5f50f4a1c3c3d486c70f3e358c2dd85b300fe35e409b813515fa0f64391865105520fbc04d4d798302337435185850dfd35d62fa87a50e1e1e7c51e87a90cce2c3c57f80e5006600d46ba8d7783f214426bac5bb0b660f6439187210e3e194437f80bf0b0a19ca5edc5b905c62f6a6b9cc8519ee27ea6b8c8870fae220c4fd4d6f886a13f26b6c03701c932e608f81bf047916062c0851a97b30cbc65c83288b870cac2e1829097832f645e04d6b9a2a34926b4c1750cb1320e64180e29acf0d4c28f4c6d807231b26b2c4d3099a01cc0278c1e9ac700cc0e282029ac3175c30886130e8e1c726afc203035608026aec7a90cce1e743de85df05e1356e2898215068215a26acc2590401355e33e86590ca2070c66b85130c22184c1a0871c9aab00d46a7c1dd040133463ce81c31a9e33421d9c0550765320e64182009aa7028405f8afe84ab09541654d518ac6156c286871d0cb60fbc05084029a9f0aa43284d4d8b6616ec12c8b4196820f6249ec93d0729352e25986389a93013c5494d4792520e520b4c03502d203926a2c5730aee24d41ca4d438bc62b426a0c3e109fd34fe01a82029a7b013c549832a9a7715bc63a4d398966190269bc1c30a2134d61718b6c9a6700d40ba80e49a63043c05c4d2f82e213aa625c5bb18960f5c33a4d2d85520fbc2ee4d2b8406080435b81ab03b9122e3a3848a9a5307f400982009a4f193c32886750b0a1c5a692c20301b60c8a691c1a91429348612886369a3f00e40ff4d1d88da139a68dc0230042038a68cc4b909cd345e1018d1583820aca689c3db09d534461db83bd0b71343e1cc8397080d2ad655a85ba9a1b09ec4d2c9a50be9342e3ab89dd0be9342657d87a70be9341e13a85b90b76096428681fc9a0b0a9c30882150595340e38e865b054e1e5a680c3b7077613a267fc033003a080a67ec3cd08ee13923a3c401073a100a245c6570e8e122a3a2cce70ce619e43a2874d07d20fac51a8401073a122a67dc115080133e667383e899ef0cd4198840299eb0b8c679c2bb113533c63a483e885e3183c66f82f101bd33be0d48a2499db09e40ba832299d7058c674c14301bd339e1f6845d0801333e1548cce99cb12ec0634ce3814202a466b864e88c30fb423684b708c133861f583ef15b72b6c06342f18c1e050c1784cdf827204ec31c4cdd8d42060266dc3bd077618d266bc2a719ad336630784bf05e1335e0e18bbd0f2d312e2dd85b3079a312a66ac60f05de162c31b4cd388060d0c3274ccd993a33342894cd1838607143278ccf87de1e5a666c3410dfd21a64348394999729f43ae4cc98f8a1ab428d4cc790b2331653d875c9987158c38b4cc1867a2ad42874cbf85d218e265ec2e918a932ee3118cb499730c041484cb787b613a265accad116932ce1818328996309c41974caf87a22caa361c44d0d8532b61568cab912e32a60e68798994f28f461f4ca5836a1e62651c1d3057132862c385e50c69327e27485ad0c7532762ad851099370fb423684009933160c2ad85b285e30bc431c4c978eb61b1264ac5e712ad324e4f285b29923141c5164c8f83a6323605e82bc9917268461f4c89865e0ca4180898c883f107c15e4c8791e60e52642c02300420382641c1d3175d2e265c480de99031bac3de863a98ff0bac176865898fb0f6c326871e957f2afc35f4c79814e11ec63c8b3298b7316c1b54c7b947a1c2a63cc691133a2c5a63bc60f05d22a9263ac8a7072931ce10182010382074c15882bd013a02f40704c718a9e1362637c2b9057a05540684c27984e2212636c33d06dd31ae0bc816b109931a64618394983709ec0bc8c1b0645319e20c87350d1d319615d82bd04d2318e0da81ee982f0f442dc87950f1a1e4c3338c16947f28fc2d94c61857206d450a4c5f8eb61e4a62ec0a708f6100262dcabf0e15316613481ee98af183c5524c53947a314a62ac60f1891306e379875b0dde1c343498c1a98a72ad42884c5188da11dc38e4c4f878e13fa626c3d3079230da625c5830dfd))) (q (q (ReplayFast.packedGroup 6 0x143c0e281c30ac6156c4cb492f86860d0449783530e02193c0e18ccc925f147c28d81d716b524a657d875b171124164e08352918723444b1892f12e211ec0b680a701a624d4482892909d60f44491853311861ccc33380df017a22d463282b0926b25c429f892307a227a4461492f934e14e449a8876920b258c418890510ee24bc29c893598f2248a497c831013a258c0b6847b120a21dc494893b1226202c4b884eb07a20f5c4918533087625ac4ac88c30bd21ca439989ab0cce037c05280bd05760af40e982690a3a07bc2c481a90ca524a63aa899d118524164b1847b106205b404e88f38a7614fc4b88caf1245230e5dd8b17181d221e058840c904b0d2420440a5806602940724805975a0ae415d81ed15d9194e06180c10ca50f7e14e83df17911fde19e850f18f60dba3f8c2e319451fae349875680fb01f444e47cd8bce12ec31a478187c2113428146a7814e05ac58746a38d561cba2eec5bb0b660f5c1e689fc8b8711e41f585e709762d6420c80d509cd0ed61568389839a2852164c299065d07ce2f285b303e6147211bc8a30a6622ba09ac17908f213ac1ff839707b5017602e81351139084e0278130830315845fe413580ba01f6606887e80bb017440b805d115232ec02e8d8f10f601f45e588b080fb226c2b085f50f4a1c3c43d87dd114e1e7c4d882db107218240c088ad00fa22dc6c288a511421f6c18d861d08e6084c11b8583026a1c7405080a91b2508de3d2870f0f3a1ef42d983890c6d01f6181807d130d084e2ef85e3116e22ac18184cf130e13fc1388c3a83031e7c4d8847917a1017665d805d1b2e20943e688151912206209bc1370286139a03ec27105322f0202ec05d00fa24a43fb888b1912231203ec05d1b1a32ea02eccbb00ba01f42b085f50f3e0b6c03e85590f4e1d6c4ce879d0f7a1824109809d0c362014164818119b60ed43f888451b02221c496893f0b86352409841818bea1e7c16d8213147a1e74304899d00fa156404e87a90cce186c05485670142157c40282c919ae060418d86c70f7a36241f6823707fe143419e87970f020b1431b8b7b0966130426182c70bba016c01a864f04061a1c69145dd9aae1fec6a087ec858f096412881fc846f0b1c3518237107621f43f088c302620a6c69e42c98ba6177c2f08bcf07fe1a8c465833d117e21f42cc852f0536171a109c07d0ace157c2fa87a70eb61e7c4ce87a90cce1b1c3ce87bd135618242ee8401080e31b42e983ed067a084c1dc83bd00ce01a46c08cdb0a3623ca109c5f50f3e267420083ed0f521b1c3338c6d19ee32143ce8717042635cc6ae8d030591177630d807c81370a9c2ee407d8bea1e7c4d88a3d0c12187416d847908e6120c04d807d1aee1a9a38cc2510e291a9e2fa879f133a33dc3d48667190a28f43ce8d371b361fac353805f199e1c5a353c5f50f3e1ea43338d9b0fd6267467b8c8506361e743de871919b61a9a479cd731ae224b4499893f122a24bc14d83e117891c6667b8c850e311fae4ce8cf7190a177c38ccd9d0f0101f62fa879f147a35dc03e438984e22f1a164c78115fa04dc587407d8bea1ea43338c8507120e1c18d879f147a1b1c3ce87bd1a6e143c19e87810bbe1c64668803501ca01f416447818d46233441d887d11a623243f088c3117e26dc1828d651a811a8e659832f11320a6c4b94181920a1fac4418841126a22f209ac5f50f4a1c3c6bc879f1362182430e848308e611e416d899d0f52199c3ce89ab0e6a321467b8d751b221bfc6c187010d461c843c0818100ca04ec09b8d4315fa03841a983d90b6216ec26481f70bc2147a04dc31b0bea1e943878d790f3e26c4304861d090611cc23c82db147a04d46ba405d8bea1e7c4ce8cbb0c12026c2b088f305b20b6c47e883f1102157c2b3805d08b60fb41ff8401067a027447781310256015407e8c870cfe12cc6a088f9096e240c145c5970c8101763f388f10bea1e7c4ce8d7f147a1ea433386c70f3a1c5c34482130516017401a8c6d014202a43288cd71abe178c691c07d1b2931b601a840701ca143436ac07d04050a2e2fa879f133a35fc478871d0daa1c5c44087e70f521b1c4fd82851ac60a2c0508d230ca10a2e47e88f10bea1e7c4ce8d7f1aba240c681828b11f1084e4ce8d7f18da02840548651054e070c1094c6d933a35fc20084071b36176c1f7850d0ca2084e0ea82130cf523ce65d861b01351f3e65181fc88b31f3c42089fa87ef3454289409b8bea1e7c4d88a3d0f52199c363879d1976182430e82d905b611e4239848311e223b43f38881107e23e46bb809b11fa0a2c48185df07ed0a2e3f488f30bea1e9c388845905160f1c1f08c6d11dd0a2e27f8bc30516359222cc5f50f4e1c442f58d6f09fe13f41e383e108b223bc01c8afd06da02f41a7842a9adf13342698c8700aa307a04dc5f50f3e28f44d8860905b2187424184731aee11e447c82db0fce23b447887a50e1e1e7439a8d751b0628540d4809b04ea33746ae81370276240c57e8d4311de23dc2678d6e9b3f07345094d9d867a2bf45878403026e33826cdca3d1b330d0c0e285129b2f0b6440e4d95818e038a6c9ccef0cb536462fa879f1362182430e847308f236143d2870f0d4e360c6ba4d8f85b2227a6c6c2d911e9362e36982848eff0e2c3bf4d898e3a1b5432d8021004a) (ReplayFast.packedGroup 6 0x295e52b82bc9ccb28ec3cc4d398e6a26ac28d841d0afe34e26a0cd410b612826504840e9cc700ac01682bc9cc3079418982b89cbf30542894c0d981a106a72ec7dd13ee289272dcb0514492c0e4d58b0293ff27fc2d94bb99c7a0af252bc02d14ad03460a480d088bf117c5dc4d9d8bca161c2b08ded0b660b8c6ce878893cf158423c85b313ce18725e7c587179d39662f282eb0b2218da6aec17308f635726f6c6031bd92d5629f8b549caf28ec3cd4c239846222a720ce41057139561568e5383961dea728c1cb1441393e15681cb0f1d39363da85158eca1452667c1cb0f35274e1f585e90976333c2c381d313a5392e5488a14999f161c2f3851d199e1dc405e87c305760b8c56e4bb997720832724cca50571289e513887a88bf00a4016820c8207117c0814e4785ee0c9a722c5610a2135766ae84e693d7180c25d8e450f9a16b42d589ea9c8b1f043e389b10eb618742d784e49c8717945e94e4183c21dea71fc4bb08f6283271ec1e11449333e25d85870a3a1dd43b8871b0f86333c20c4e3b8086083a71ccc210b5a153271bc179161d38d60a780d09c6707ac15e4e318eca1442717c4871775374e10380890415107e0f3841f1ba5211e42383948e571cac2724cd186a2179c25d8cd095df10b424d8824828f051c5774ae792722b9a6a5c5d71a9611a2716c00f0ef61cf4015842a9c571d0c00742218ada0882714cb530c3911c623884b709cd389e1e884e49c4b156428742bf81920afa711c0cb0866109a710c113022e13aa70fc471096e139270ec1fd0cc617ca70dc64b0df20d12574c5a115d138661ac843d1645385e07d814901ed385635b865896e312ac5b84e0d832a3832709c2a1040d384614b8b009c1f1bdc38f4e0d830a01ca705c42f084138262b586209a7b118c5f78d3d0c81381e26786409c0b029c59c4e03886217f2700c271041937fe14b85c69bfb195c3a684c697932f241564c6782ca12f463380e2987305dc13e8c3901c537ee06980ce9bf315842874df782f21e0623c84e6808f11341f0837b008e021c04487810a02118c4e64df582f22a9407186670f91283631c8a0d09cd37ce2af81c3132d324e64986369be30284054864e988316ec620836e9bdf15845a84ded9892161c2b08c9298f7143c63d83689bd714d42fe476f8ede37a64ce83fe9b8f28f46e34b73867a2dca25ac4bd096a27ea6f3c6ad0e5d37962238a9a8b83170452c4de381a20aea6f0c149057537060ca8185175a37025b0cb6101c9377e4d58b03057937761758ddb85da27ea6ecc3510bd2147a52dc53f14b5375e2c5858313f537561e88ac49ba714d429546a38d460dba6aecd5d0ea9374621d8a38925302744944dcf83822f1a062c091018937361a8836c93d718744f584e49b970fcc34480c482b3109415e826902b20c5a6e4c5e51b752d262f385871691371e19b850e9b8b07ac1604dc3981a10726e0c98d064d2bb61f68aec9b7f0f4427440cf884e033c2104dbd8aee189a5dac7bd1769033e0ab80ce9b77161c28d4db98b5a3084305863693a70ae415e82e3017a274c31d4d9f9b3e21fa2dbc32316b216da395c72b07fd36ae3058daa9b6f0fac20b4db586d2146c6d9c9ab0e1136c617582770645330e2ad8cc29b5f34dc10b4dad8b0e312431d860b186d36ae30689fa9b5319d436e82e09b4f20f4551889c9b4b00c413882049b47124c2064da18c1a18d26cec9ab1b3930861eb8c209b3b328c28e4d9783f203926c9c9cf16a1364629a85f89b1b190432184b305c613a44f7c9ef0645362629f85f89b070f442dc4d758926188a6b8c3af0c4535be3c58d65947a2d426aec99d0801355e0bc83229a93111c2fd4d4193fe146a69ec30509b1348e23586229a071cdc39d8a3d0d561ab4289836b03ea147a668c51b0eea1dc438d87c3082e333e2eb87cc99630f44595c0a702da11ec5954caf8b561442639c50f14aa0ffa636c56f072930ee22185fa981f2d642d9469582f209ec01c83d101ca1a54349870f0dde1d5c2dc83230c6613a2606c71b0ee92f462a78620979f324c3e64bc98396284a3acc6ab0eb12f1e13d8ae4941328242064bc594da0d225e0c9ab0a3d2e2624d862296bb0b6444e4b5b85b201f205dc0f901ee063c05d4b598e1e1bc2560c8d51b1e288e1da888093fb10c4210426b84d209ac32149358e020d4a151c265037608a2147c2a3051d24162fb852d0a720d72461c0a7118624144b8893510ee14fc29a892312d627f419e85e906a22d7451a87290e5e26ac355851b0b520da24f4c0d3158124d648289711186029c49d8913101627a44b5853312460cf445a8a230d8a1da449a87330cce1a9c4808039161e056c6588c7311a124d619e80a7080e30fc23a81c512692bb66a8850e9447029c3988a3513fb2d344ac49e983e224144618519168a150a4e0c353130f1c0c38b49358a1e24be0e18d50920b230c29c8923067a029c45a8b4d1832288c4ac48f38a3a146c0ec89049187258c23d816d014e230c47988769187258c4618c79124614e44b8853312d605b423d80a7125e3174396875709ce12cc399866701be02f427580e50e5e268439489ab101a24d42f4842512b124d61e38031126a0cdc1ba842506bd24d6289850f03ea16a428e492f9276244c40585d307da0fbc1f5895912521dd43b4892f0a26)) (q (ReplayFast.packedGroup 6 0xa7a520c391148131b61c88c6c8f470e443d141478722051a6e0c3911b8138361c88e0c900b0e44402428f87220a3a5ecc39117b132261c88c88931b0e444c6439587220e523f7c3910fdd2eb61c88bac94970e445254ba587222e92558c39115612a4e1c88a92971f0e445c74bf787222fda524c39114910a461c8829093930e444e44a8187222a0254ac39115292b261c88ac885f30e4417c4073872201ca4c4c39113113cfe1c88aa9001d3cf61c88aa914293cee1c88aa90f31250624b856f12813ce6565878e9e6f124c2528938978b2f142044f358a0e1e3a799c8531e633cac03e4f2f8bca3a0a536c49b14da1022796c43b0bf53cae1c88aa914593ca60f58a2c981f141c5174b258afe303a577cb25178d29b65368aee9e4f141c3cd4f259296214c25489749e47139c1cc84e89e4315242884f1f8d12031a78ec4a9092612944234f1b92ea2254535896e9c03199c4cf82bd057202f417180e3064600c47004b938a0e10bc5c98a669e3325a429d896694eb29d42734d6f9ade16c25accb5906453c5e19b83769a5f0f5c6974f158026271a743c46b132526b65848e870f391ac62b08b49135a2d42005c00b0d62071a789c351082d3c461a0850e9e1f0cdc28b4f0d84ae07f2785c6551e131a140564caf995e18ea783c1170226139a782c57b0c4d3c0e1eb817109d1385670a81dc99f7044c67d4f01894632ea77fc3eb09763572631c53318c53bf64ce8b18959f2b3c30e4b5996b216e277dc0bd083926a6251862492630ff428948a78bc22cf2374c1bd03dd0e4637488a70a320e444d482ac8dd324c428386e89df30b8c76f4ef7806e0dba71cc5b31c7216c277ac49713ad3bc65a888a29dd3223c4468e7511093b4e0aa8e7900e539161e885b09553141c3d94a878282037a43cc87910e221cc43a85870e2628fe5bb85b28f7f28fc28847b3801a087c7698a8715521efc7228ee90f6539165fb857504851ece769821f15521ecc6368a7b1c8a0704458823d04e23bc2722ce4511612aa653d889a950f2aa45434ef3815e0aaa778c8af1bda22da722ce45115d13b627686409ddf07141a18ece9ddb02747144eeb933e355a593c03904022c9c0704edb993a195a6bdc5e7115531b610f8ed31db62aa46bd8c6d04720ab445a4ee985c62b2a772c9ab0f7a3724650834f17e53b5632586689af7087c7698ee497cb0cf43268d7a8f47141c3d18aca938b2f9412147a39da6087c76d8ed5138a09c43d188b105c622d44578ded116e0c3444d4e45916e180c62487c1147a3912773c8b104f6216a3d1c21f059e0b540a88ed3001a2aa45fb87a29dcb06e41224ee3902e228c572885a9dc325cc4b88edf8c062a9276ec32302f2205a76dc1b904793b6613d85b69da72aa47694ed791f223f447789031cea23ea76acaa90952189c636c57718d93b4e02a8a868f47090c2ba87a2938b07344e24ed1916231244574ecf8ac2145a766c347094e1022765cd710c412f062fa8bc10f392aa60848aa898670284619427584fa09d461b4ec98bea38a43cf46638bea198c5724b3b967617d251fc587147d3b1e4e0851a9d8b086c11e4c0181023002761c04b011d3a9e44d887d1d4e0ab2760c479080d3afe2b586249d7b393c42e4ebb8c72096c31a4eb985de0b1c31b4eb782ee3ad601a80e29c5326744d88e289d6706fc3c74eb1836e1e3a757c10905a13ab62a982ce9d5702440714ea98c4618845b884970ad631a2753c1cd0f1d3a9604880c69d4719e434580c69d4300e407146a19cc62baa0bfc6a102fd392672482ac96432c94590476b8e661dac72fce5f080539b6249861e9b730edc6dc4d4d804a353261cc0351871270619989c0908b0cd44224a1b8bc6286a20fc535083d38e61db8e389a9b34446a6474587761d1261cc3d71871177668885dc9a4f0ef4693441b8bd2106a735c3311cd9352e2e98d4a989b0eec6264e1b8bce39aa69ec3931a79375e1de8dd698430edc61044b5877612d2329c0230ca52f861dd8be08fe7007c3f94c37877630da4e0c3bb138133861988e1a908b008c6704459908a1162524ce63149127de00689f69bc30c546f04e118aea3842023c539008d2416017890495832d6c56044618c1a118274fc2d919692e760138b9c911335144444e9d816a1e0a74dc0af0f2135162b78d4491bb23741ca493992720e521afc02f06bd0d76017835c8e0f0fb41f7865b0e0d3a660dd81ee8e0f1c1c38e8e9786a616026f3c27b03f907ee0718b2703f51da61f58351067a147c398cde70805106e1a883eb067a144c3b087690e6a1c44398841b06d6100c05e80311d2b027407b4de99bd21c2a749c56f0c413a461e8836895f32be406f4e8f839a1dca4a0c94107293a364518e75115538e62d78e389d171bbc1914e898ade1892743c3510ed93a1657886269d0732444b44e81867a100a73ec2cf043e28b222fcbbf0a150a7e22f829f051a39f24e0c4bb096e270222fc1e70a6e117a73fc02b005e109a1adc02f06b539f65d68bf100e539ee17b82b89cf3079418482b88d471a8c1ff4e77895618923f8c9ab0f7a14743f88adc9ceb161c6684e739cc6003a20fc41f0bf939c61e9817b09d539be1e984e89cdb0cec19f89969cd712ec55285d7082d055615e8155057139a630186349ccf0cf41e886a3162d2f461368bd109b1) (ReplayFast.packedGroup 6 0x197447f86a111f6285c05e80cb11ee34d447a8449153e23ba69ac8f71fda23fa5d0c7351356105c2eb86391a6a147a50bc65d0dd228465228a148cbb22cc50886a1142e197405e80cb1fce22bc45188ab153f0d442f68ba10839285e22488a88cbb197450886e90d423e4c22a8fe70d02285c0588fdf153e0aec171830b00e620347ec8b7a8cbb284437486a10cba02f401580cb019203b46ed84491286251c25d85f10f3a1cd43de84190bae32844a4853d1f970a3c54887829bb711544f98fe7142f376c457465d94221ba43508fcb087a11244a189470be21e743de8c7711be2a7c32e8a170f06078452685a305c62b744a44fcb94223f2c25d8fe511553f2e35088af14223f2c7f28ddb8fb6228445288a3107222ac1a881731fb217b4668879d0f4e16342c887350eb6386c5bf81711e46376a7f2c43311513f2e50886e91f263f2a7efc03f031e03c27c9c433148a1e0a65fc2dd1169284637486a11fbe3f9405e802b019232fc4b48a1109762b4439a87390ea61f0c63b807d1f2601cc18482cf044a28b27c9c4bb100e244449b80751f2625bc56e8ca119fa3fa27c9c0450a7a0a3c7c94cbf8dd23f7c7f2802b01921a8421e80bd197e3fc2105c1c104153fc64a98fef89763fb66a18feb974217c265fc5f1197e3f9e25d88aa997f1e743de87351fce01cc6a18e79197e23827f3c0750f3a1e9c39a87bd0eb60cd47d28d4312563f9c4aa8587194233f431d8fe98c1618346ee4fe7808a14f41478a910ef53f9652b86e89fc718dc72c858d186d3f86315851c9fbf1ba41fa84551fbb032c52b4cbf8c1e32fa7edc2d700f93f6651887c29f2f17d45fa8f969faf0abc0598c228dd31ba43508fd69e9702f41f584bb1546034c15782ad013a35744278779018a06d47a54fd3855e0ab40748fd29faf0abc15680e918c93f563bd8a7b11193f4e15e81b51ce51ba637488ac9fa33b2c4af856b1e8d1ba637486a1116622dc457885b087e114c22588ab11463f3645484bb07d60d447e684169f9f11e47e34fcd9152340e19e8d0298b30af462c82ba9f9727cc22a4e9992ae112c4a14265859e0ae41328e989f9301d45644fc796f63f1618f84e6866b0ccc19a89090976105a7e1c35d08551ba645688b70dd2032c05e86a1115e22ac25d85f50f3a1cd420e8d4306a222a422488a29f8301dc0bf4faf83763eba7dcc023004e1072062c3b906660fac25d879f133a1e743de8add154a18ec305860d0b2203141dc87a70eb61ea44cf83231e463ee413983510e293efe63b8fbd97ea1c4a062c16702f636ac33c87470d1603127ddc309056e09941674fb986463c8c274827918f93df60148f7c9f6f1a2463f46e9857a1a8415d82690dd106ee16081bb059d3ed641c8fb385ae22727d8c49702553ebe16082cf04ca07ba534ce6314d12ec625d8d42967f2cfc47b84bb03ce2ec27d6cd430e6a1e745384e6f8a0e28925d8c7350f7a2c542eb8bb10579323625d8735191a350a58ac1e7162a2a920b8c1711cdd3eae2738f2308da1bfa7d4c4bb1b6d310e1dc8c429f4f1ef439a83331c3624227d2c023004e2e5c3fc4fa3916a0b7441c4f97909631dc41e4ef9838619426acc65918fe09cc191436589761e9c3ad87a90d8e1e743de87351ce2139427383c90642059c18f8aa51c3618ec6d583651ab12de676f887b063e3e5c3d1c0b10f462de4564802b005a20343bd8ef905813e8655487829a8f285c4458d4716f13ca619e8a3d133a2f7c58b4c5782ce139a340cb5d1169192e0558cd70c961a025f5ce6317d5305e0658f2893a312ec62b89d115a12fae5f582bc953b3aec38a8634894f07b4563807283db07b454e4495892a129c63a462f82f2216c4588ee7183618bc60b4f9f929e179c4a14f9d8ee6179c3bd4c95992a25da6bdcd7b116d3e6e39e8e229f331094259840d1f2f11ac2734e15804a38527cac18f01e53e4e5488a2c9f2301f47c6cf8d11293e3e1818b0a9f1b3cac4294f299e520af27c5c0cb084e14a415e4f89833606240394f8792e6179c4aa4f8581962a3a7c1c9650bce25427c0c9790bce25626ffc5311bfd3d3e41a8f4f10b10f9614e818f07c93dfe2b78394974f398c5d28b8e8a4710dc2678c310c82148c5d34f7d808201ca7bdc27b1b0526062e989809ef3234c2f288ca9eef234c2f388c69eeb032c2138f738bfa14d429f835c9ee3152438c4f6f91f6141c50a4e0386ba2c8a54dcf6f1c0525063118ecb0c42215c4a08898906720cc7a4843f0196109c54d835c8a4b10fc06585fd0a4a109a7b7ce230a4b149457a4f499e9217942f38952906720cc2f2882a98db31b43c84e778aee39da7b6c2950aee270a49cc497095624e27b5c10907293da61ce83689ecf0c341604f65868e0e52766c42f1d992cee2b08b3a9ec70f6c2724f618c423d842b788949ec33cdc31145c587c217127afc43515c13d764a985070ef53d6e35c81dc9eb307ac63745c58b3214bc2e24d478956125c6a34f57817a038a7aacd2309cd3d4e2ce80729b8337046444f5190d215bc42c4f4f892e15bc4344f4d8282038a79ecf3d11013d267a4896c9e970b8c15b4f498bd2256a6a3c5051a8d3d1e24b83949e8b12946434bc589362f125f9c35917e53d0e554878e9e832aa43ae4ed395521dca1c8c3911da52aa61c88aa88f670e443d9429f8722)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c27483c7037a0dec53cc53d1161298629e828f14c1297607680cb16460d3c15e81d311662f0445749d993b217b24bbc02f01da259455388b3115622a42f6879d1c7a32324b9c0ed06ba2c8c45988af114622ac4b6c35109761dc63b885ec92cb032c5918a450e791dc63b8879c924b24844a58fd300f91ffe74688ae8fe312cc17186388f4702cc504479b940639ca3b8c7351df62e8238cc34f1b921dc43e18b8719411ba659188f68cbb29741a88dc2894f141463a41bd8b0e1fc2043c27b1b3900be07685fb010e00bc350895c8283124c7a240bb82821062017c02f010e3dba017c02f010e3a0a017c02f010e03b40de80af016602ec389879d0e6a1ef42538f8b1faa2fac25d8c77017a2b4446f44a7909e0b5c47240bb8e261e9c3ad86a1109e251c05d89e10976254a0dec1bd092b1a041b8ccbf06cb20e419aca25155221ea0dec5ef066a06f43ce87bd03d90cd62f781bd005e1e9c3ad8335016220e4455817309763d5219ac1bd010e0cd445488ab09761e9c3ad89e110710cd673781ba837b021c07680cb084e1cf428388ae805f0abc42d85f1055e00bc3ce87bd037a07b644e8c77115506f63ce802f01961ef4076889d0c1e0ba4615402f855e00bc389817301da1e9c3ad81bd0976139c4f0846b155506f63d3875b02e622ac06581bd1f3222a20dec7a70eb61972017c5f1107200bc209879d0f4e1d6c3de81bd116a390476f88a905c621ec5df84950f4506f6209879d0e6a0cd425d8fb9010e03b44f981bb037a222c56880bd0fba129c452818f01e6010404188a3026211ac1b241bd810e1e7439a87a9133e104c4f981bb158e0cd425d87a70eb61ef40768ab7037a02f46a18d46837b2adc5638d4709763cfc014802d01e60b040ad82e31e4609841918d0d154a18ec3058718837722440c1c7b3100100be017883882b339bc457402f810e03b47ae8ac701961ba421381ed005e01cc0c780f3010604a45698424810f021c0a6c8ad018b1e6c53d888e810f021c47f80c5037623dc44f809d015e02cc41f88f508f62cda062c2af113e021e04380c5029a01f449280b105ae214a0a6c0c5010e03b40a680b3016205647d98f9682b3032c0ac82ba829b0314043851901da0534157896c818b021c0c180b31166021c0c180b101663e8c0c18087016602c40dd88ab097603142fa41bb81960af47318a78830724940438183055e3e8c58487a70eb61e743de80ed06e222ac25d8b791169060e15780ed06e2021c2fa89f3115612ec062c7a70eb620e40b98f54810f03140438183129601f40dd8957097631dc3e3875b13c2214c05788b2837703140c180cb037a28b20c1c965030625b455181bb0ffd25b64558fbf1139259607680cb084e032c39e81bd837a0af2062c087013a146407680bb018a255c4a584bb07d622cc5518d5d10a5031606281e99fae22a2062c0ed0a3202ec043809d018a2a8c0dd886d1dfe20d20ddc5190bde1e7439a8fa51faa12ec5688f4b1f51031607685190176034c389879d0e6a3e94455885b09762b447d480bd018a0b8c0dd8a248177032c2138e6318b20af415d835d03d206d418580731efa0ab405d494f80fa0b644ba418392863efc46f408781da021c0c18925855e22ca0c1c2af03051ffe42f883510da183c17481731c7d060e076889d1f7e0dc44554087855e22cc15788a906e222ac58484bb0f3a1e9c39a875b15a2278405e883901ee03d40148183010d1db67958894810f03dc07a8fbb010e01ca1b8c0cb01ee03d40438a48829b032c213835d084a1034207846306e20f0c0a680f28dd3380c2138faf005e0c2c18480731efa3e5232ecb8713c111561e384ea84c312dc68e420b8b0e1db2076c6a10dd209844b2896d0ffe256c22a8453124a0d44225894f0cba02f40768b970e6e1cec51e86ab0d5a25cc19e8a5d0a26074c10549738a7625cc19e8e9090af36cc1b5445584c21ba43ff895b12ca25dc45b84550892253c1f58b67013a02bc42b847b16692d9e374826116ce22da22ac45501662d9a534c1c9040a0a1c14a80728fff032c32eca450ee5098632e82610dd21a844ae87ff1f251cc61f5833d0e622d223ffc43f12a2114c48d8351089625143ff80bd019203b45cb873b0d5a29a46b7828f1b76257a6b7ca910f3529a629d8b4912bd0986374826114d2398c0748a46856b1d3c73a89a7145d098632e8453087e1ba43508fdf00560324076826111ee3b5c29d828f1c95098635088af1fbe03b4064802b0cba112c22986e904c20ad448b8e75129214ec7e542b5897602f42298ad10e761ab415a82b903a635bc2fc4e4189763f3a6b7c53b13a6147c1a8891e856b032401580bd09762b4439c87c318ee01f473c80730e6e28f4076845305c60ad456e8d6f041a0a3c14a88929adf14ec7708d93123d098607680c908a610fc2f58e991ade390401582b5041a09841478073052a3ba26b7c9190a7625541e885871ade15642b0862112b13a3674688b09fbf2ee43744fd398ee0d443e3871b1f513ba677489549f870794102465d8dd219747e18fdf01d23f4a107c28f041d3f7e32e8f930dd13f4e66782b09f8719744564ba18f7a2e827c9ca450f35394e51887569bb72a7c7f782b11a6b072c3c14a9f9ca60ac250bc75b0f4d19767e986a10cba285c25984bb11ee032c21e8fc2942f) (ReplayFast.packedGroup 6 0x12b272acacb0ef138ae73b8aa9177e0b440848e2a9ca70d042034e4b88ee0f3427545b79bae2c8c58d827709ba16da64fcdb106462c8c25f8c9e9c7f12fc6eb4e279b5627ec6eb86a89c07042438d812f009e08d40d2814b05a531b663688109bd3271c01e80bf1da9376e335803c9b4b0a0c31b4ce581ca36941914c6d98da2052602cce5154a18dc06382511809339623b860b1b563144128868d19ca18ea636c61518d9370e30684b70c7136ee30684b71f8a18e23e7c2e3063a1f3a6dcce8f055936ce76988989b3b34dc30c87969adf07240f182089a8f0b745aec839066a2d72694c8cb119a231c73a88be93fb3dcc6e889fd084e055c1e1838d0926209268ecf250c452a465488a24999f39544554cbd85ba225a646c1cf1de532064558dd11145316651d8aa30ef1315e25f8c5685070c8c2758251050530f60bd8323010213aa615cab3113d30961de83bb0c752fae19885129783393c44d4ba18976389a5c7c2dd1075042e167810b05a91c5641c8173123a0c8a1e7cc210b261c543c383cf0cf92e2e4ba89ed85ba27b44294b87912e0b6443f431980de0c625bcc33707ed06f60de85ee96cf0e6c3bf4b3f91fa28cc44049db8b0e276a59bca23113d2cd619e8de906d12c8e6eb8dab0c6d2c6e31d86390c1a375a58ac89114f620020a8cc251125042e0a8810a9557161c13d84bb097e0c8c5ac86eb07a20f5c4d588f2805f00bc7534aa787220b3c75882ac951b09ec2c38c8106452976605883694af2a8c19a4a4790f628cc4584a399552289251bcb710c46188424b856b18e928d62b58888945b28cc4664283810201ac6dc86d3050528460e68a8c93df12ec4f0496d85c625cc1c8462b896e17c43cf8a3d0f3a1ef44d58513067a0d043158637189216344b6462b8c1618ac76349ed912a0b64798498585b23e8446f403b840234a401d496585b225924bbc07b09d525ce79c887c92db2cf428983410eff1dfc2b449658d4222e24a9c27b13de36fa4a8ca7b001d249613c816f0645247643d8a331dcd246616e88d091f7186c1ff48f99e8221623d1c6031b0a375a3b4c33d133a3ca458b83ff038607141f786550d0a02aa28bc39707fd0e861a08a1b0742145a38dc1091f6105fe03f817e8e0f180444246e98ade21f21c4c88107120aca355c1310c4e0ec402c46a19e8621f232ec1cd14591806554874e88370cf4442439185d222e2107c33d14c906f63cf818f947a0fda017c79b005e22da076c3ed098d00be076802f041e03dc2fd818e81ef0e4407b418f831e23e447f802f01da29740c788ff11f200bc07688fb037a0114477835d12da1ba20dec0ed005e063c47d88ff11f223d44b2835f11ee12ec3b888ef0cba274c47e418f841e00bc076818f00520e4457581bc872301143d141bd81da00bc0c7804506ba2c8c018820f037a25844ae8945123625441a8833d0bda0dac15ac6ab0f4906f6022803f005206f415a8969124a28b40f08390856b12ec15a89470ee2245a15acb8f05c60ad440081e1148a0e4405e89d111c90ad61f584bb0ee21d3c20d8a45017a376a0dec77b148a039c54f418f841e00bc07680f70d42063a07bc0b301ee0ac40158984831f063c076802f041e398c4b2835f0cba06f44af896112ba333c2c385ed0f3a26ac3de851d197a074c471820507220a5444741bd856a12ec0de8969128e180453841bd8e0e252c4a48b09037a1e72383c4bb13a625bc2f6879d0e6a350c05e8a568cbb14f451b42b586be0d844ab892b0ff224244a98943056a2a7c2f6884b013a1e743cf87a702e611ec51b877b135626743ad84070a7a06a420084eb072e0d0c38389548c031e9c3ad89e10cb9106e04e80af1aba210a0c7c35d01da00bc591818f12c225744a2891b12a20d442f6879d0e6a2e5c05e8f92831f03b4017835d1646398c107818f0c0212ec20d8947123a259c1f5833d07a21cac23d865d9546213a20dc41b122e274c48f441b897639d43b8896e831f063c4b48953128e247425d833d0bda1e743cf8735133a350c51a80bd1d29063e30084bb031e106c4908843122e394c4f0441b8e3602743b480bd01921974147841a8ed30af452281d30ed21e0a38dce1701ee0a3c05e865d0837074c10281c1083634d20c7c0af1c2e03ec07b818f017a01cc73c8ddb124918064ab894312320cf42f6879f133a28f428981c1056a212c4cd8b1a856b02bc54f420f913e03b401789731bd622b44b9802f0c02083c018803f008a0ad2300c9ed14b6284429d87fe841f00bc4b98e6301da3dd451c88a9115622bc45187ff083614ec52381c10192083a15ac0ed005e25944b98e63056a02f406480731cf201f417486010e36254c4a1891912aa0cf41e88cbd187a0dba15aca450ef60ad4400471b897631dc4e887c7128e1c6c568897694c318842bb856f0c46124c1ca4a11819629147cd4973915a227c459802f01da25cc4b288ab171602f4530879d0e2525ce4b98fa312e622d45ae887b0f6628924b9c02f01da25cc47f8a1114bb259459f4a11805e23ec7ee88f709761dc447787e90bda1e7439a87bd142202f4064841914ba175c65088fc8ee30d443b84a6189761cd43de84190bae2c524b9c6a112e529760228a6092ef10741a8891692e700bc0768973008a25dc52e835f116622bc4558839097605cc2f6879d0f4e)) (q (ReplayFast.packedGroup 6 0x9ec34b493982f20c8c37586ed0dde1bcc3de899d0d261d6c62b84eb127201ec4d980e4927313ac13089b306cf346c61280e5080e2d4c687833106cd1a5e516887c8cbf294443a409981321e5a2c7c2ed02f217c43d4879f0f4e199c4ce875b1866340427384eb0976163c05380df01ca031c03d8fb68b1f05e42f887a70eb6139c25d84eb0f3e267461987a90cce0bb4174858f00f6038c06382e10dba1a1a2c7c1790be21e9c3ad8d01079f0bac17682e91b510d9e1b38e3f0b1d0a0e0bc85f10f4e1d6c130879d0f7a30943cf899d0f52267c6bf84eb05060f34253428382f217c43d3875b04c21e743de8c250f3e26743d48667133e35fc1418c5709d630f40538a1f1a1e03941b3858e870722543118e9312710a0e2f887a70eb605e427384bb09d6315c3cf899d1afe1ea44cf8c3d04c20c8c3ce87bd184a145c31b85ad050609446ac86750e061a2436e83830072197c17043838be21e743de8c250cea1e7c4ce8d7f0b1e0e0c1cb83cf06a61a5a28bcd7f0bae145c4f74ae18d123652569c5f11e521e7a539c9ef1a42263a4f7c60f0c161834170869d8dca1c7228ac397073614522c7c3db0e421c7c37f86730c16163a2a5c5f10f52199c3ce86d70f3e05e468084bf0cf21a7432c86890cea12ec1308fe31a5a04042a582a7018e37c406f46978be21e743cf89ab133a101c5a58df08cbf17c43d4879f0cce34b46ca420f900e1a5c68d414f841e053c42d88ad188a00bc10888b10cbe0b8c174889b00fa0aec1688e35082632041e88c97165620e232fc8ad188a053c42d820f042222c40bc88a10fb6197c41c80a708f627443a9875f0eaa1ef44cf899d0646101c13f8c5d19363bea4e8c47b02f227bc5968c808cbf22b4622814f10b6083c10888b102f2229445087db14e611dc236865f0ea61d7c3aa87bd133e28f41918db104fe2b4c591465f915a31140a7885b041e0844539846d08ee11ac08788b102f2229445087db15c2228c32f807d03da1f244cf8dd1115627440618b688cbf22b445888a511421f6c30a82c30c4e156432f8179094e1f041708a3d1d612b864568c45029e216c107821114e611b423b846b116205e445288a10fb60f446df84b3097e0cf443d8ae100fa183c5b486eb0dde1ef43868ef71c7d2da61918db1094e09fc4fd87c1147a3272570c6271dea39dc69d4a73821e22c40bc88a50fb6185453987530ebe1d543de899f147a0c8c13f8ac706c207b4161862b15a712fc6574ac79e52228a539c1790e37139c59684bb190118ae0bc8db11b51084651b853b1072029c77f88ab185a228c59583c714e621ea107c8ad188a05e445987130f4e1d6c13087a50e1e1ea44cf879d0f7a1e7c0a788a511421f6c10788b11b62392c25382e305d20bb444e82cf0422004423586270ab22b64713401185da05e438987a9133e36c43d3875b0f3e267433384e709d630cc5b184bb07ae31fc34480c701c6037c00889c6894f0c8c13f8c9e841f22b462288b30e261e9c3ad879f133a1ea4333814f02f2169c1078839014e11ec50f80e5002a3b52107c8ad188a22cc38987a70eb61ea44cf879d0f7a053c42d8179041e228c31582e305d2226c44e82cf05a22b4c38d846b1d7e129a38dc7dd158e0a3c29e84eb078e129c2b58b688c5718ac2358c53116518ae45688b304c2229445087db0c2a315c27384b30c5622bc28284a7113a183c6d244a79dea2dc463a420f9166083c38941ed914601f40f6860f05d210ec7688bf30c71053e2538c4503e222b40bc802f0e3620e4053847b18723b9c4588bab15560b8c174889b00fa0b445698eff115610ec57082d1115e3ebc3df814f0ab23a12555caab115930e60538eff18f222ac61688a28e37129c62281f1115a229445087db146e3b9c4588ee308d611dc236871b05c60ba417682eb113601f471586270ab23ab4167821105460b0405e8c391896389c3c5471b916207c47738179114a1f6c6ab8c1b0dd61bbc45187350f7a1b0438d88af046e3ce40fe81d30a5615fc5ac84dd0c753ce61a783591f5222aa771c8ad188a129c51b8aab05c60ba403e8c979c5621ea5d5c8b11dce228c7718c9716592aae45881f11dce05e445288a10fb6355c60d86eb0dda1bcc45187bd133a1d6c13084eb09ce0f1c1e683d709762aac71f88ab115e08dc2eb843b06b22eac1ff44a7988a22b445984a71e3f17c43d3875b0f3e26743d48667133e05e445287db014e11ec0b48eff01be30cc62b8f1f1ab1129e4568c451166348c2f8879f133a1ea44cf81f102f230cc2538ee706460b8c70e8ca31135129e41c81f119c60b8c174889b113a0b445b882650212129a671c7a70eb605e427384bb18ae1ea44cf88a50fb618546ab8c3d04e6356433c86750d121b84170860f018e1e7c51e87a90cce1e7445087db19c62c72798c2ad1d36073440a4f2b9fc620aa629c5f118a61e7a792c339164531160178817055a00bc62288149df7175c1a08e3e9dd319f461b87271ec53b862b28dd69db715dc6434ed784ae147276ac40709d6039403d8d0f06ce0f6c01e866f0e4d3b4e71f803d0c163b1e32686689c7f18dc71f86389ca711dc7294eb19db61b8274cc2dd109900ce01980e48e372aac54641a582121c6c097804f03493a561f683ef02012f367658bcc9d1f15bc111823e9d1b08d416a4bcd979a) (ReplayFast.packedGroup 6 0x12ec0bc82e3000e223443e82bb057202f40e98f2d110a00e418e81fa800f0ab40e683c1063a159415681cd02f2340417682eb003e1452002c4790c061d4c3af87550f7a199c4ce89b119b635fc619861d055e027464d8bbb163a101c063839f0abe0bea000c62906360fd42c782dd08f2180c314831b07ea053c24a8179141a0b641dd84bf00fa0abc156809d11062d2c4018b6100022cac3af8d570cce09cc13d8c850b85000623c817909d6180c1578883013a283425b84bf07762d841b38d5704e609ec28a8001000a001c3eb81cd0fe5220e44181cd07811db655483c0806702a401943678dde1a4c376899d0dd61ef40bc8b6106cd163e0a7858e88ab0b744088b5b055e115440a458f805e20c416e881110620b6440a855d80fa2aa43c8438b85ba0a0e51c8838841f00bc0a78ac707160a0c174876d02f2083c2ae8a5108f2180c0bc82eb05da07c42f88bfd0f3a1ea43cf87a70f7a199c4ce875b19b639046bf8c33002211e42c7455d85d2225c2ae88e908f61ee679d88548edb20c440a881b05ba073c4088727855611565548e9a850707c422a8179041e0a0c301847905ba0b6434487131f211a2650684b707761e743d4879f0f4e1ef44cf899d0eb635fc64f428382f2083c0f88913127625d444b82830e26073c23d847708da1e743d487a7195e1ef44cf86670eb618e419184a7097e29cc03c854b9336039222ac81f0f9620c441788150c0611e42f88bfd0f3a1ea43d385590f7a267c3ad8b7b0c6e30f46dd8c570afe3b844168dff0ace3caa1c5c02f029e0e2c22a82e90a9621dc42f82dd1005163e13084eb0a2a159c2af807b15c21c5a2a5c54b08f60b742aec179041e163c4ba454b82f2083c2a5855d112a0ba479945c388f2180c33a869b0a2a1d4c3aa899d136230cc30e80ff0ace157c23089fa8a2b19f439384790c060984275851513f60f6c2af833d1c9a187228ac5670a2a2df22b2c4790c06158430e89e70f7218cc3ad8df68abb11e4301817905d60bb42f88bfd0f3a1ea43cf87a7063a1cd43de86670d8e26743ad8cdb0b8630cc6bf826109d60e6c2ae8d3f05d60bb463f867d0d121c9c0638ea107b515762ae8c208a9705e410782eb05da0ba449d880d112e215446888e905c21b847e4867888ab0bac1768823103e1f2c418882f1026180c23c85f117fa1ea43cf87a7063e0c74363875b09d60e6c2b08f290abe080c03d8ee8871700bc0a78c9702f2083c22a838b08f60b74141897488ab21dc43a886310ce180c23c85f1141a1e743d487a7096e1ef44cf875b193d0e2e2b28179041e115437586ed0dde1bcc3de899d13621b044ee875b184a1c4c130891112ea25bc30184790c6e187461984eb0afe15242ac83c70736172c1c5871d04e21e146b182c703fa164c0eb865a88ab15940bc8d5704e2152c42a885310a2180c2f88455176a1e722a5c5651aae09e4139876d0a961f0c4ee8713129d152e5ad8179041e30946578639097e19e4370891312ea0a0c170871308ee1e9c3ad854a8edb243c3e189dd0e261db2487c2c31aae09cc13c827102f2083c6128caf0c6e18e42bf84bf0cf21b841708d21122211544874d2188f218e431b8d5704e609e40bc820f1a4225bc2f88bfd0f4e15243ad8c37073613aa690c1791aae18dc2bf82710eda115623c85f117fa1e9c2ac875b08aa172a657c603122625d4141847713dd15960bc820f195e21dc43a886310ce180c23c85f117fa28343ce87a90f4e159425b87bd133e1d6c2534caf82f2083c686827b122225d46ab860308f21bac3768a0d13be1ef44d884b71b0a38fa64bc823103e1f2c418882f1026180c23c85f117fa1e743d4879f0f4e1ef44cf86c70eb636ec31b8c3d18ae3b842a48f290ace0b1c7744ac7902e22d43ed88a1114a22cc0bc860308f217c45fe887b0f3a1ea43cf87a70ab21ef44cf875b1b7613ac1e38c9703e2327c00888b1052e173c29e8ac6993f315c6d24c97902e05e445988b50be21e9c3ad879d0f7a36ec7e387a90d8e267c30188a10fb6216c64b87cf1135325e275839b1a1a30f431b8edd1fc63dc25d5c07d0fd72eac167414f8fd603140a74af995f20c8a245c48b16a5314e56b87449897080c16380db0e8931165a58cc698732eac759497792ee2cae379875b02f22dc459547eb829e1fac5f9c2e305d201f4167897317570ab4731897e96c305e461a82790d263a2a366c3230d9a1bc23f5c02f188a053c69187ea94e730945394b3190fa2c7e7a1883a91f32c7c15e480391f220d23f5c179100626cc4bb8ad70fd630f24bbc6ef0de61a4c3ad897701c9277e13f83d716620c8a19cc331002a09ec6eb83390079200e5a5880300fa1e6c0bc89de945b09ec42e49df93be05e4516832293bf183c50684bf0de61d6c4d98b2a9273183c50684b71c9635fc71f480382f224e44d98b711006277c040807916c11fae3f580e490071f5c4c58a330fa609ec4014b71897e315c506875516d326745a949df9272277c5168b4b9476262c51049df9272398c4ef82af136605e45b487530ebe1d543de8667133a3094072840716a60cc400a8a0d0c6e12dc5a58251138e3c944c74b69855e26cc0bc8d0104c22cac5a5885910c628cc4398e4b16d12d2e161861504e619e43708d3105c12cae27582610dd61bb437787bd133a1a4c1b34a2d90ba))) (q (q (ReplayFast.packedGroup 6 0xb6403e860305ba09ec28c800109b61b0c45087db10f620e464985830b161ebc6c2861d08e61b3435c81c507951b36450864d0e3e1f6c3ee827b1f9227ec1ec81630d991ebe13d87bb0f6a267c3b283231a6e058c0ba806b1eb61f121e5c60304f6324c2c5858300720cf435c8c4103860f2c1ea87af0c3a11cc38b89fb0ca2058c48747af8f5e1eec3da87bd133e1c345bd832306d62f840b18b9c8d870ab436181c10d721c1c42146b996422f1a06ec6d905ba021c174807d16621584174807d063e0bb417582e30c060b7413d85190002136c3d988a10fba1f6c43d883901ba361430e84731f921aa206ec7bb0f6a1f14333876503a634dc16081dd017a1ad435c8df100d600d406e47c58f761ed43db86c70e5a1d943878d63040234dc2dd80350c5619d424183411be2193c1f784048f670aec15782b90d8602f404e81d303d61d56593874e8e37087438ac98902591b6e01080db1a1e18aa36cc6c905b20b7403e8a570d97297441c46c985b20b742aec8150aba2042354c2eb05da19d436482e904f637746eb8c990f121e2c2a68a3d1b5d1996757893c8cbb0b64401807c8cb709ec6f3820303b218ae01a8039168107d6287861d03ea0ff4072418399b627946884087810e234430080871136060c16e885111262d6c3d98a2e842f20b45518216830718ac16e884f1122060c5ad462b84f6158460c87be810f021c43b8601800a216a043c0870b872c544574087810e16de0a888b0810f021c65a458f85c60c7c15c866501c5145e30088428a2b06d43bc44a7800a21da211c45510610fe629e828f0672079410343398a7a0a3c71d80728667127c30f421785ba2142108cc4917ea2c220fdc6230c42123c57341ed8872108a0d7c3330a3506961f58f12829f23ec5a8413383ce37ac21b8c6e82030ac400bc01701fb073c728401783f62162009c65d112900460ba867480030534314831b005e000428a814f102e1f6c45088a5002622cc08080110be21e740bc858f014e02840548517001611dc1fc81af13de1e5a008c14f0c520c6c080885b005e205c00988b30be21e9c3ad879f133a1ea434f8667114a1f6c28a88b50002070417182e9113a226c16880fd002220e443d82d1177e04ca008c179014e11ec08c8a1f002e0042099c7dd02122b247b68c7482030c6c314802f029e205c00988b30be21ea4333899f0f3a1ef40bc88a511421f743ed8515116a00040e081f11e3e20e4080832304e23b9c0fc827910f6226c2b980e501c6091c050804f19c62b246028cd911390406314831b0a2a053c0178817002622cc2f887a91e3e199c45287db05d20bac1768cf5017a3adc6d44013829e18a418d802f0a2a22d440b85b710b600044418211116205e445288a10fb60404099807d0c1e0694236847700261bac37787bd0d2607b46b68e3e8027183c42d8179114a22843ed83231b6209fc71f87c90f8e1f14333875b0e1e037c0728013042e12fc0618dbf1901085e4fd8dd7138e156c72241a582f22dc419c41338202053c314831b10f6000401788170a2a22d444185b710b60844458865b107205e445288a10fb60b0c73b813308d611b423b86270ab215bc63a8109034a1bac37686ef0de21ef44ce86930e1e352c072840300260cf456c8ed2834b05e41918db105c227bc13f86e11c7e1b2c32b87c10b061aa40d68216826705e45b885c313be18aa080c14f0c520c6c43d8001005e205c28a88b5110616dc42d82111162196c0bc88a511421f6c04e80a1015204cc03e860f020211b423b83f90016026c37687550f82129a080c17913be040437586ed0de61ef44ce875b127104063078179141a12dc25f89df014236c433a869b1be2040415381ad05961b6c36c875b0f82327a099c14f0c520c6c000802f102e145445a88830b6e216c10888b10cb620e473b813308d6189c2b78e0318e904ce28a86290636053c45a8001005e205c44185b710b60844458865b107239dc0bc81c113be04cc379875b0e3504ce1618839102e05e445287db116a0c6c191862b04e204cc7478c75092e069232dc85b02f2229445087db014e11ec4e88b710eaa2da419c45b7829e18a418d8515116a00bc40b800111061c5441c81f102f2229445087db146e22c47738d570dd61bbc3788aab0f7a1a4c387846b08da11dc01986270ab2070c64c8ad918a216dc32d890f814202fc57c471583e2043c053847b0e2a2d84595488385c60ba444e868990f62b2c512458f8be21e743cf87bd133a309467b858e8b8705e44bb45178f4e1d6c3cf899d0d12145c275458f82f21e9c3ad82610f52267c19186670f3a1ef40728ad70b1e11ec23b89ef094e18e425f8a728b1f1e7c4ce8b530d110ce60bc89df165636c433986690646283425b858f0ea61d7c3aa87bd0cce267431b80e50672101a2c7c17913be2cac6d88b2d1c96129c3e486671e2a0392008c17900223b522b2c3f5017114560a78d4686cf0b7459842fb933a266c203414f98320006314831b07ea053c24a80011959083e1718e4911a1001e0118ea2800b0b745ad8b4b10050006314831b07ea163c314831b07ea083c00082ed08f2053c24a8179000a37dc27584bb000e020403d8e7106ce0bec4468f2d11090d9e157809d1651001e171800705f6216443e8b0514410bee4c58cc483f707343ae40079bee) (ReplayFast.packedGroup 6 0xe9431c8ceb091524161f683e891f7027408046a982d6029c06f407b80f61aa4441cb4b11691aa635485b690f308fc580821d04461d0c4c44727850e01ca354c6a90a961c9c2f887a90cce1e7c4ce86030f3a1ef466d8b7b1362361431b85830b16267c3df87cf147a15846bb8992905707c408047cf99d6339c6b947bf82ea09fc191472780f60ba43938bc911391c9e03d82dd0e4d1aa603d82dd0d521efc16c8681170e323441e47bf85ba31641b247b3931620da354c6a905b2206a354c07b05ba204435488168e8b214c55188b28e4f07c462283648d5320540e78726874b182c30683a4891718dc31c858b0e890e962eb848a83bb161c28e863b0b72076409d817e80f701ec4b881dd10ee202c489893b008e25d41d2862b8bde1ea44cf827b064605d40b1816b0f4a1c3c3cf8a3d133a1b1c3ce87bd0002136c35486370c72162c3a28c4b0022070c6f843a5808e25d449d891310162344170c2ed05d609ec2f787a90cce1b1c171831f190600d433a86dd00660ba43d2870f0f3e267464c82e118fe0bb417180a715fe02f416081d303fa070c328884518661d1c23a8ddc83bb01ec43b8971116a077402389750bde09ec3d2870f0f3e28f445a893b1226202c1d285d70c1a18ac354c6a90ac627ba354c5bb0a1e0e5c4f7462b8bde1e94387827b19321ea44cf83230f3e26743ce87bd0002136c0898115124a057c2028b3906821bfc6788b1a874b011c4ba85ef0f52267c13d832310621b1c3ce87bd1276000426d86370c72337c2c583a510aa12c606b80af1a2d0e96259815b1276202c26d83f5021e044c08a8925167219f44ac875108720fa427e850108b60e9425841dd808e25d42f787a90d8e0774468407b80f616da300c61d0a1e14441fe8d9680f701ec30041f586ca22720c1c1f510f9035e0108fc080f7035c2a586030bde1e7c4d88d850f4a1c3c51e87a90d8e267c3ce87bd04f6060c000807b0c720c8c259815b0ac2264c2dd846b189d01ee13d8c9900f5077615681c10f9d01ee175827b0c0615844c986cd1a6e16ec239871d0d760774100802100f61aa22a5c04713d915062c3827b16121e9438785b30b720e6c3d486c70cce1e743de82111cb20bb4315865b03820c7c2a541f5963e22e206bc0d703ea011c00084db10ee202c489893b12ea25c413d85ef0b0e1e743d4879f0f4a26ac3de86c7133a366c3878bd3193216e42d981d903ae0e6c2a0860d0e2e1bfc6a886510022354c32d45418736084465082ed0cb614346a883ed08ba0ffa0fac1f50b6d115624185670c3907d63018519008e18a42b081f510ea21e418e821083eb15842c3860304f637b42d987bf063e1e243ca878b1356199c51e89b103ea2f4a06bc0d711a2011c46686030b0e115418e827b0c6e3f6443a44558ac2161c2d9878d1462233a06bc519008e150400080d710ee25d44b88831116a09ec2f785870f3a1e7c3d289ab133a28f43878bd30b72074c1e3845515ea256222acdc9069e0fac5a48923089e0dcc19b8e5e81af035c30180470b0e11541fb88b30bde158451f4455863a09ec108887487ef0b7422a82179546297206bc2171161011e06b8001008e0fdc06987b3115e04cc44d47c782d6029c57c47b3808e36444c5889087ef3644586882a81af1f1c47d8001169a011c00083f701ae2d5445f47618aa2142a06bc3f7008e333c72780d687ef00040238b5507ee1cc6451898b11090fde0238ccf07ee035e1a883eb067a22c43d98b490e62035c60643f787d60cf43948883013a1d841fb47c780021f1c5a687af0002011c3e38b55199e243c0008351120a082c3b08d92921f2c344104905961a20b2394c3eb1632220c39448fb934e011a441c3510e6a2dd46ef47c78f8e1a043e383708023058c0084857947628ba3e3cb4b008f000402387af008e000442b87c700f9215e54c86230c423b2c401c48f1efe15ec2a9810a8f8f0b5c54c87c5971a1d963dd86230eca18823ddc49f1b791afe04386bf0dd11ede2bb8c688dd3188c3108ecb091e1ba463446bf8072034c5a682af055a027463781c103a6083c0ff89551dfa1afa3d9c8b111562d241a888568f5f18843118ecb0ad61db624783948ecb15bc0ddc48f108d021e43d86210aee15bc311848f18e9011e65a8601010e3074023414f832e2a02023c76501a60004043814f089a2414023414f8eca1db40a78001086e0d746fd414f85ba0b6403e81bb117e00e40a788c6837706ec427476d8eca00043b688af114600e40a78b4d1155053e19e83eb06a20dac385899d147a053a3b6c0d300022d343b682ad18de06d43bd476d9cc61db44a888848edb398c01c833d12a222441a88d0306d62e5c05e8ddf0e111d960008765161a205a3b2c001161a115236cc1631ad11ae66af8d4e879734b4327420f867a2afc5e340dd841e22d2043ccb5010e303c300860304f6060c36c80870a32037416c807d0d72158430182dd04f6324c2c1858b10fa1d946c2861d08e60f2c191816302ea11643b687df0f450f2e3768a3d0d9a1f7c13d86f10e1e16ec3768a3d1a6e3bbc37786c10c06324c2c587650c3a11cc6c285830002136c1e5871d0dfe1aec3908d5507b11d9613d800109b61eec3da87b7133e1b1c39687650e1e0c8c69b85bb02c605d436d8e1504011b36198850e8d73021c36c80dd0ac2)) (q (ReplayFast.packedGroup 6 0x162c36c86db1a55083e06b815f03d6020c2f887a903e21b1c4bb879d0f7a3094686816b0c2a210431541ed810607c42f887a90d8e25dc3ce87bd184a1e9438789ab1a1a05d40b1816b0002136c13d80d703da128c24f848f109e211c2c385410a8e16cc2dc863b0c1a27941cd81d908b107b653480d683d707ac0628c9083d7000406280d70c2a07ac03e82d71e02214a0f5c0c512d220240af8001041e104c0f6830b061207ac0394213844e003a0f5c075126e244440384db03d63e32105c989042507ae2c3808304f605ac0f583230dd61bc4105870f06a6383c1ec420f818a25a40af89571f1a020c13d816b014e0c8c57c8a8d0dd6105410541ed818a24e20afc15f0a320bac17180c5010609ec0f88c910be21ea43d286670d8e1c3c4bb8d1103da083c01a827b1a22035c30a83ce841f320c35c86b70db107b613d80830be21e943878d1103e21ea436389770f3e267406b8615014e33dc17041eb814e0cf4353820f0d22070c0e2899d147a2bb420141af9c6a37140b7ca4f0581057e174807d01ae07c417180c5010609ec30a816f0be21ea43d286c70e1e25dc688815f121a0b820b7c8951596117a0afc27b010617c43d2870f1a221ea436386670f3a26ac17582ed0002136c2c381af0b6616e42a0839b0cb636ac0e0899b1a65031602385e5162a057c6178c2702be2d343148083008e17940b7807d05d2306c062415f8c52020c02385e502be2c520b7c27b03e20ab415781c1013a05bc0af8b4d185e1fac171827b041e246c0bc8d5715f21bbc05e86c111f105be7a48265169a0b8c4ae817915f202f463240d781ae1a041b880d781ae23445ad80d706ce234206bc5a700f6177c2f28e8302de035c6c884a682df05bc74f807c82df035c04185a700f618a40af8c2f02de0ab40e0820f0e0d05be31480830b4e01ec06b816f03d6057c61788551086306c74c85610d8507ae16e88c30bf105be06b86290106169c03d815f185e09ec17182bb057202f40e981eb055e02743aa415f81a63d647ce40d78b4e01ec2f28b14810718a404185e50bbe035c0af88b3113622bc2928d7a82bf035c04185df0c521e6c7bb8b13119d035e06b8816827725a460b88ce81af0abc7988565055d020e06b80831781035e06b813b02be090c42c885b015e332a0afc8350f6620e209dc15f04f6035c041800109b62544023883b119e230440c85ef11721e743d4860f0f7a267c363863919aa0c8c09d84b11135057e2d3807b01ae020c0008629063620ec40c8193094625cc44d80af0c4e04c4159812b0476041418c86aa81af035c37789dd0be207b2089c475090a28fa06bc1ed1fb2020c4a880d7064605bc0f6808312a20c8c089811502be0f2e5e0885c82bf057c4a8800109b61c4c59c879f0f4a267438783e90b160f2a1f4cc250c7618dc2d985b90bae182c306839b080a0fa419889f8879707c438987a90d8e25dc3cf899d1672057c4a88c250002136c33e875119f22d4c31c4243810620620f6c08302ff011c46740d7978228b2041ca5f0106035c37789dd008e17c43a240d783da297c06b80830002136c2d3895100f6011c12188b3113a20e430784a30bde1e743cf87bd147a335431c86371da2160c0f3817f04fe16ac57a81dd91421f6c4558f1117c105fe191860f0fb617bc3ce87a50f7a1c3c66a8cdf02fe2ad206bca730dea07b40418a5f12a229ec191824310b6000404181ed113a183c4508a5f14f629cc26d89510bde1e743d4879f0f4a26ac3de86c70e1e30944bb81dd19aa337c06b82031abe1ae435a81c50795090e5518243171929ee2d3827b1dce2a8c41a4a738106297c023874483db169c0f64429915622bc45180cb0851020e2d380831fb5297e00085a700f6297c54c881094d3185465d4a5f94be0b5c40d4a5f8b4e01ec0418c6c8cb70edc32d4a5d8ac238c2245c5df0915295e6c08ee8947f309459143a58c060e9251ccd011f5528c60618c6682ff0edc0bf49fd876e2d9a4edc5e513b5082e2f2820a93cf10c44fe49e58ba23f824e4c00d14d11db61d78f4e834b17a40d24577804e310a1d6c42f15bd0a0e1d6834883db020c03d8c6d03da0a0c121caa3181507b643d8aa30fd60ab41858779036e0b540858af1071a0e4c7824089988a216a041c07b12a2011c000876d010607c4622897f1cde17bc457879d0f521e7c2c3820b0f7a267c4ce86370c760d3c2eb84b303da22ac2628cfb064636c413f81f1188a21ec2f7879f147a1e743de810f0112127c079c48f12da31d2044c6270fb6228461285590aee15bc63a845b1e222c8a041c07b008e00044bf85ef0f521e944cf870f13be2adc4f28ee70fba0c8c4e4811502262ce445584390196279c24f848f18ea15bc1118bbf05aa0c2c604807301e60224041824293cf279c31349ef8ac63c424f3c5590aee15bc2dd8c75078e132c27d49e594f639ca4efc87b13a3280c510497f912a2edc459476d8eda2496409881f94be205a3b6c047105e17bc3d2870f0f3e26743d4899f0f3a1ef4087800104f6249419188150226057c40f848f0eda25b6111810a903f208c40f87cb0c4e15642bb856f0b6616ec1ca858b08b6343c591495192a225b24bbc021004a1f4c13d820087b316cc2dc839b07b12546174807d05c61fac344494f92fe0ab23b6c49f0ed924e673e8894921f) (ReplayFast.packedGroup 6 0x2812292c4b10a2e257c4a48179008e0cf42e982af0ed602743338b0e8a2f00e4041827b0fea241c4a28d5702f20f4459786f11346254c5ac833b0a1a1c3c25f84b715b2375a28acb4d054512c648b8083123d129e69488c8854707b400282a30189122e0bc88c888bf3e0c023894488bb090c023894885471174151845f090b3b2c31086230ad611d62498c7488bf117415183f7114622c442d88ab115a12ec0bc8952854711745c480d30546217445f88c7119205e425d89530d2d117631483cf01a618a415184239eee011c46242a3855a398c5008c6e83db001406282e900fa18a40f68bf305460adc2188bc513cd0ade15b88a8854707b45f982e30546226c4d387630ffe107e5c488ac854718a45f983ce83db07b45f982e3140e22a404188b1146e188c0438bcc83db0b8c18e831f17e6228c3148d7b008e034c44d885b115221ec0f6803914660b4441c88b11c6a0b040e982010d8a2bec3ad80e5022e2cb415141ed9c5612a41688627059e38d475681ec87ef110c5e243e9882207047874005800a2e2a15ece6305790f3e4548d7b008d09961db83b9080900161328a0700090d9e7328876800b00144688005116a031406982ad194a31ba15ec9f7001d001616c807d057a0b740028364857b0b6403e836704ca281c06282dd04ca034c1f48c3b079e0fdc45088a5114600e425d81790bce180c20f8edf141a37d43e487c10c3602f44cf86c7147a0af41918d3703a609cc13c81ff038a194a20fc2e3063a0aec05e858e880b13a43ac836c87ef0b741568b470a2a31ba1f4c8ab168e212a1e7c8ad168e21321e4c45d07e2105a1d9c50d06d50de61ee857507650996062826506f20f2445488b5114622b40418047067a11e40bc88b10ba617941ff853b115e226c39981e71c010f265a5837984ca03141bc85d3079e22a43ed88a1114a22d4451885b115a00e419e847902f2260435187330e5e1cb41e4866713421d5c71b8033187e143c13080a11be50f3e6118cad07d20f3c16e851716b50f3e19e83cf0ba626cc20143e9910a223c23c8981079f0ab439781c119150de6023894d05c3222c16e89851091099613289a704ca0b842f28243086e17f46f5894701063c62170c047169622a2132c0c504ca18a41708c1d169a3d22170c0471152011c611426584ca0b8418cc0830b6d0b860e088a9129a222c16c82dd11be21241598aa91d3909962db8083122e2534435856115de1442121c6291f3e020c7c3424185060d241d58240818b031412188b2818b090c13280c50c520c6c170802f1a8e2e2445a42e18c5217946bd88af1536226a062c243018a22a2132c8170487311c4f180c51845083e16c883c83bb108c0ee83f70275077616e8cac82772a8c42a4133804e009428f40c58c5204cc2f280c5105e04ec64a40c58266179c2f280830c5203140ee8c1d1065077641689550a4a259a099c0470a9625d402381138002020c0fd896e81af159c28740c59032233c7bc8f77119a10fc55c40838486044c0628083114222943ed889d0c1e035c2ef85f100021e743d4879f09b61ef44cf8cd50c721efc16b82650266058c008867d1be21d4404d83eb120904ce04180c50226090c06b85df0be21ea44cf8001113a183c3ce87bd0c6e160c3df863919aa1e7c51e8211115e0c8c2d58b51114612cc7af81dc81af090c062808301a618a445980470bca179c6bd88af1136035c09981e7190214d420f88ad07a215fc0bc8b5904e2289c10340d7818a22cc02385e5115e18a46bd87db114a228412180830b4e3b9c42d80d7115a05e43178d57046e228c37686ef0de2083c37940d7818a216c45980470bca18a46bd80d70106169c61886bf046d090e08980c505d22272089c0c502260d920bfc2e30d11044e041816b014e05fc0f882e10bbe17c43ce87a90f3e1ef44cf8667133a28f46d88d1b01ca037c67b83190f7e0c8c612811319d618e431d85d70c1618342d587470806193400a866916a200f2089c0a719ee090c61281131866001a1b8c13d012e001a18cc2e3018a1a22170c17f018a22cc15bc0470bca3644457417f810605ac06282b702fe343442d42b781060314053816b05c605fc2ef85f10f52199c06f80bd19e505fe06280d71166011c42d817f0547021c45642658bbe020c2f8879f133a1ea43338c8519ee020c2ef85f10f52267c3df879d0f7a30943cf899d0cce000426d80d70c2a243a121c0a70186044c5dd423b859e155c0df850a83db0a8c15b41eb839e0aca062c0c51889057e17182e91755031606b8615010607c413d80c502be177c2f880010f3a1ea43cf87a509b61ef44cf86c7133a1c3c4bb8d1103d60c8c3df816b02c60abc04e8cf7074a122a0afc0c5010609ec314815f000217947bc8f77117a1f7c46088cf119205e40f68c1b1aae22fc37686ef0de21bcc299820f88760d644ce8a3d0d261b04387875b0066392c1308c990dfe1ad4107850f125e144a107c33706f20dcc01883c71a0e1ae20f6c0c503d70b8c553417f8106174c13d80a718ba357439986311dd5057e062808301ae169c314815f1ef23ddc4678c310a661afc45f415f82fe03160af85df018a3cba0afc00109b607ac0af8d0d0be21ea4363879f133a1e94387879d0f7a30940f8897703da146411d855901ae26a4107423b8106058c13d85bb0b66))))) (q (q (q (ReplayFast.packedGroup 6 0x3cec1058f6b000a15644c9846b0bbe17c43ce87bd0c06336c55487a90cce267c00080830226007c1718b7b0c6e3a34096812f02b6027419180e519d6094403c898e841715d42b68f6b000a15644c9846b0c06177c2f8879f136228f43d48667133e000408982e31d1a04b40ad86010645044e75782d30e8608d438d4029800a177c03d82b700523cec089801715521d7414b8247024e0aca089c0050bbe17c43ce87bd0c06336c23589930f3e26746198d7f0002128455489b1147a1ea4363899f07ea0d3400f8d9b08aa157c0898b7b0c6e15fc170850d067a0b1c3a7823b07c2349413885ca822700142ef85f10f3e366c39e899d08d630cc3d486c70cce000417182ed05d60c7418f8113190600c401c80350e9e1fcc1f08377038614bc70e81d7100100a655480050bbe01ec15b85f10f3e28f44ce879d0f7a3cec014820b0212041400b875d1c220a5c11f89c304461d0c3d5420b8c062aa400285df00022a0c31b857f002e266c3ae829703d21d3c19e816f96a2186c2034029955200142ef800100520b8c18f816f013a1e3c5f48eaf045a041410582ce845b0b4c097812b046208b443c416f800a177c2f887a90cce037c05e816e84f333dc5dd86530c3634da0b7caa902de1e3a014c603000a177c2f887a90cce1e743de800116f618dc259857f0052321412189d715520fd440085051e7e1d0c5d483790a5e0d2a014caa9003e00142ef85f10f3e26c43018aa908aa0f0439e80a901421e743de863716f6336c51e899d0f521b1c0008f3f00520b8419b833d07fa1d3c4c983e106ea157c2868435058e1dec5f0803504f2080a170c15f15aa1c5c77c85128417087410587aa856f020c15b8a47197d0ade00285df0002020c1b28681035f06bc458426984ce1c52121c0050bbe17c43ce87bd0c0618dc5bd8e590b1a08ee00285df0be21e743de860319b61e7c4ce87a90cce000426d8d3319d619e43e7874d09062eec67c41fb90f61ee434041ef85b2284a0f6c5090729011e29e804683d30f8429e85c883bb02dc0f48826818b22bc1ac88aa816f02dc06240f3931622d2062c0c50dd203ca0afc4731b0d03ce48c88d112ca20ea05bc15f016e031418c80f303ba06be41c84a3035d077655181bb8c423b2c311856b037503ce087879b10f615cc7d987bb01e618920d7ca6b10f5057e04180b7018a1ebc416411387220b8c16e883b0922128443e8bbf18d1031600285df0c520c6c0178001104d02de0ee8494808f0114537401399b61bfc6788a9c800b00140098f61000a252c041896f002607ec7978000802700144ba89ed000b004c0238dd10009011e0098d91000a004c52d86291e92011c54b83ce8027044c0af80051726022406282b7000a004c0af8c2d0226111c06981af03da22b405b807d0c1e22c413d8d570dd61ef476840b79cfe02dc2548ecd0c4e003c2a88aa90af502de0f7850b037e02dc6d1810a83df0e4c2ab810a83db044c0af8005088e15020d7c2e305d208ec03e415f82be226c0af885b000a044c6f2815f116206bc0028243018a09ec6ab86eb0f7a3094379875b0de21c3c39a817903da14641b08c9904d212ec70d8aa51f4e3c8c0f7835484d3057c455424383da0adc79341af818a07b406982e305d201f40d782d083db0adc00281131bca057c0f6885b115a22c4062827b1aae1bac3de88ab15ba22ba0f6c0c501a60b8c174807d05a238d47d7415f800a044c22380c501a6057c42e8f3503d907be306898683db044c0028de5000a044c22380131512031406980050226111c0af82b718d623240f688c7119a232c25d8a8c83db0b8c11d839082bf0ab42fe8c6f04d2318a089c0051e5a031415b862903da0f3c21181790226034c156815f055e0274637826916c206d40f78c1d04861174023827b12861fd44838e9d1aae2be425d88490dd61bcc06187bd0eb625f458d42b7968a0012009c0051e5a004c45a8d47002700146a4801285470b6416e81828027004c15186291eee011c17042a3818a034c1568c6f036a1e0c3148f9d008d09a6637807104d2378a0f6c62908bd044e151886a802718a44a68f81008d00160f688b3056e004c1fa81ed000a185468e800503da004c44a8fdb0c46124c79b84a912d9004e0f68113124203144a580010ba621d44b08179067a1dac3338b0f013a004c159411383da00140fd896f0106252c089842d14d9044e0f688b302260ade0f68a50822707b40028629192a044c1fa8615056e01f416b8d1c856f07b415b8961000a03140bc89570c52325408984bb07ee25bc30a88951e3615cc79b85050976248443a8039101225a42a2835119a2233c202857f078e17245df830b17ed0fde062817903da21d449086951b7e0274459875f05661b1c6e742b7800a18a40f68c950226126c490887512ae07ec313896f0ab209ec15b8e82857b10443e88348856f2d242c389fe822707b40028113129507b600281ed056e0af45a6862913cd0af60f680c507ee269c6c884a701a60af21fbc2b707ee001215bc1ed0a2a0ada1e7c629079d14560f689a71316222c04180470bca36444b344b18aa60b520f6c1ed10b607b466342a38106011c43985e5183a21c20f6c2a3140e07b40028a331116011c51985e5183a22420f6c0c5054607b428a8525140e12c428b88b08a4b149421885419cfe) (q (ReplayFast.packedGroup 6 0xb5c03e8895146625bc13d87c7017a2a2c4674231870606ea116c1bb14a608b41188d8907ea034c11d8a331316021c45888ad114632c441c423b8c42188c76589a70bf615ec22b854f09d908c66e886210462021c45688a3107221ec5198cb1116108c651d8d910ec108b60dd8623092e18847658f7f169621ea0ddc1bb03f6351c0ddc22d1d3e06ec03e422d91a20b6403e81bb054507ee65f81fa844f36e444c42259abe08040ec86528447029c717421394761d84310420b899e2abc5e8864082430484267828b072a123c3114205861a048a006c00d1c5907be2fa88b283db128c2668bf90c820c4c2bf8989189e16d20f5c551072907a60bc8b2d08d633020efc765106d02e65d280b883a3070c32741bb9cc60c344a782ce836f37c466941b589222f0c49e416f9cae21ba028c38d00a101660188f16802f016400088b700b20004171816f055a005c15c41a78bea1ea43338aff186a001a0b7c0590002234a0afc2d71281053e4c88b50825f18443cb4129814e11ec59c412787ae13aa02cc05905c6048a092c4c70e8e32da06ecb5f1f5d016602c80dc8247190c3118bef1d9618842a78394824315c4199411f8386357c66680db023b0fb420041078776041a08dc139150d007e495801e820f0ee46db892a8173191432184d31ea5016602c8b5a80a312840288c1e8133178c03dcfeb1b6d0166171802905c60b3c0df8a2080930f140d38a0a80532b2c5ca878e803f24243fc89fa802f06d43b94001800a177c0008083056e005c0148049003e262c44986230c42123c51a404985ae2e0c51988e6803f00a400285df0002020c3d78933112621cc00f82e3159628ba00fc0050bbe17c43cf899d002e029c67b87a90cce05ac07282dd003d00a600285df0be21ea433380170d5202f416e805910ee012401481c105c60c7470e8b6d11a1016600b82dd112e262c15b4049802e043c15b83f501a62aea014c005002e0b7449d85df0be21e7c4ce80a719ee1ea4333816b01ca007e51e899f01060c8c0fc82730a260d0400f860b0c1a1dfc288401f800a177c2f8879f133a28f428983410f52199c699879d0f7a18dc31c8f210f9d005e00285df0002005c00f883d05b21f1442a401f800a177c0008a99002e0adc5c3801f195200a400b8b87000a177c03d8049003e0a5c15b8799197207aa024c029002e007c00282b707ea034c43b804900ba046c159404980520adc09082b2805300142ef85f1002e007c47482e9101a2e1c15b87a90cce267c0008029039e01240ad8989055602743cc81df19c9012600b8b87000a177c03d82b70052073c7088297003e00040698799044224f4248812d009e01244684029800a177c00b801f101a2e1c03d82b700020fd406988770052073402c805d030e26245fb821b047a04941594059892212840f640298f32007e00b8b87000a177c03d82b70be21e7c51e800105b200a402c81cf052e007c0068099023a02e204cc1cf1c220a5c1108395020e07ac08f8247047a156410d8b510fca23641f38043011d016601482d9002e2e1c00285df00f60adc00083f501a6217c00f800d039a026402e8187023a016204cc0050bbe17c43cf801705b2366c01489b10c06115446b87e30f3a1ef466d8b8700f628f44ce87a90d8e267c000846b0b2a048c619861d0a8e15b408982470a1a04bc1388b7b0c6e3494163823a8053001400b82d90bbe2e1c03d82b70002007c00681cd00520a5c11085950566026409280b99d8a262204cc0050bbe0adc5c381cd00f60a5c16c80d3025a013c45c804983c20814103853d009100a60e6800d07ea034c42f8a7d005201740c3812500b326245fb8ec4805314242ca401f83de005e00285df0002020c00b801f0376214200fc017000a177c54c8000802f007c41b801f000a177c03d8059112e041415b80050bbe17c43cf8a3d133a02e404e816f144200340148859002e0fe443e40298fae057c00285df0be21e743de860319b61ea4333831f0052037c1f7809881730abc15b4059800a177c2f8879f133a1ea4333899f0f3a1ef400084db017224ec489880b101a0164093809d0f320e9411381b705c618e46758129094204b40ad898901ca09246294129901a24f416a849104d1049e0a7812880b3007c05c880d122624ec00285df0be21e7c4ce879d0f7a000426d8059013a1e6409383a503a2014416882d504ce01cc18588d083a3089c33287f103a1016640680050bbe000402c84a100a22a040954059901a00142ef800100b2065c0958491042624f205cc01f000a02e42ac899308d612c42be83b1025a00142ef8001032e28840068a808173007c00285df00f602e442c8603056e17c43cf8a3d133a1e743de800102020274510800d05a20b8c31b857f02de07a4147830b10f905be20d816f110907462348394836f089c0068eaf05a60e5411284a10e2902e605c8a21013a1f5c16882e302bf090c2838890817307c415b82b303a206dc16a4099800a177c2f886030f3a0264014401f803e0adc1fa80d30ef202e453e412f800a177c2f8879f133a28f44d8860308aa366c08987a90d8e1e7418e8029040638741fd80350f2e31fc0d886508227057c2898df30a1d00a600285df0be21ea43338d330f3e366c51e899d05da0bac18f80df04f2001a00fc0050bbe01ec014856d0aea) (ReplayFast.packedGroup 6 0x12ac24b87a90f3e1e941ca899f0d8e267451e870f0a8e004408f809d1ad5047e200840713de0fb45f28d06802330cc1908d6302f21ff4496890b02ea058c008811f0ff503560158a99010e003400b80d51a1a05bc06e81211316218c3e985f50f3a1ea43cf87a70dae267c333899d147a1d6c19187bf04ee23ec07281250bb60aa41538403002a0cf40db8dda824b392c3e9886310ce39dc00b80df01ca326c06c8395092e189c0f485590a1e005401e89c70cd619bc09e80bf0c9e33346b081ad059504863ec885881bb21fc4c5885e81ab0354015402d805a226a028c10f035d00b60158a99091600b4006802b00a221f42fa87a70eb6340472580170f52267c19182770cce346c3df879f147a267473b8d0d055e027406f80e501b21e3c0d48c6919ee125c313855916a2143c1a18de881b334042a3856f0f9e29d2028c051005503563118621092e090a043c02b040a021a05cc7b31069021e350808702d620ea043c89b001a005c4d2800d0d4202e4157809d04ee09fc04388c1107611ec2fa8aff16721e7c3d3899d0eb630cc0914087810e232205cc6970055021e374802a80a32a6446440338066188a024c8ad18ea139c259828a805b00b401540339fa21882016cea9119900ae015802d18220b74107402d8056003400b802d10aa05ac053889700660c3416880f310ee34344b880dd061a1664024403380562344016c2dd106e2e3c1868e54805700ac01688e91016244c49d8681010e2e1c006801700a2258c0bc80b910ee34342fa879d0f521e7c3d387a5133e199c4ce8a3d0eb60c8c676803304e60354050812101c603641f585e31462194c04d8673038634dc308877d074215a2090c0a103f207dc01c8bbd024224c427384eb07fe12e41cb83db0a221c8c4fe8651042a0a9c33b41218ce619d43be864f054e34dc6ad867a81b3048c2358cba81ab05e400b85f50f52267c19182730cce00cc676879f133a2bfc06a83eb0bc6030c329867d1ac2026a06ac17915fe17d43d48667161e005c4cf832304e600cc67687a70eb61e7436b8d0d00020dc406a8d53026e33ac23b84e907b61c8c39086511a0a28e206ac5f50f3e267464d87a90cce2c3c3d3875b034e19e433983ef0e9a1c7c09240b9839e0aac04e879916be2912028c02b005a23a40438b87021e003400b84db01aa21dc0288d0d04f6058c0ba85f519761ea43cf87a508d61284248899f0d8e2674387893d0a8e02e45dd8a1b01b63494100850d06820cf46a640b9801a17d43d2870f0f4e1c443d486c7133e005c686817502c609ec26d880b122624ec4ac84cf0172036c6928d5f040237c438087210cea09640ec85b307b20d5c1d940b98bea1e7c4ce8c330f521b1c3ce89ab0dae202c49d8401080e2d4c2ed85d307da33fc05c8afd124610d4210834f06b225ac28f81d903ae086205cc0d91abe2112028c80d12e202e40368197053a0f9c65d805103690356015868113162e1a016c02b0d02021c5c3800d002e0b643f188d711b617d43d4879f0f4e267c333899d147a1d6c0d8885f01aa33b4471817908f2355c6868033186609cc090813501c604dc091867307d6286c38f802c826b09cc23c8c33002e05e46868df703f200e45de813507fe1c8c390871f068219443398d370972157c37f4123826e001a090c2d90bea1ea44cf80171aae09cc3cf899d08f230cc3d3875b1bee05e4676866711b62c740d18ceb000d035616c802b001a1a045c380870bea1ea433381b110be1e7c4ce86c7021e0fd4069812102b60c8402e846b0b2a151c0dd856111ce048c14588e109662eec06a8fac8377267461989b111b6235c3f18e290c3a02a406d85d70c0e357c4cc83fe8363073c155809d142607845228155017a272401880e08243003401582d90bea1e7c51e899d0f52199c4cf879d1356236c46b87e30d02021c5c3801707ea034c19182710242217c6868ced04e6239c09188e107d6178c0d180a1037634dc6ce85590c3606c44c183e10b8a172c5ff88e48377178c2fa87a90cce00cc3ce89ab0e6a193c329870101c63eb45cb81f7007212cc1aa8bff0c81068e16c80170bea1ea44cf832304e6199c0198ced0f3e28f44ce88db04f22bfa091c10f099e381c557828b0b3a0c542ca87e5032e0172090c017039e0aac04e8a1303c23392043c02b11a20b6445c402d867a04d2015c33513a22aa4007802b005a3d9c3f0400d801a08ec0dd86210ab2188c765822d002e01f45c682d7146615bc0ef883510a2211c635827b08c60c8c5928640801b08ec0dd82310c42188c765822d002e0fd4006885b010e12b4456887b08c62fbc5198641061e22c46388c1b0a32016611b85f8801b08ec0dd82310c421564311846b1d9608b400b83f502460c3c186800d024231ac256839308c6119432082d50afe06fc1148a33046631c415985330a4e0274466885d04f63b6419183c70dda1bbc4ce8693080e016407241218c42188c7658b57100500360dd8231024608ec31086231d9608b41fa831b01a6003409084ad08ae118c2fb86410b7a14842a141218376048c18686e8801b0c3c31086231d96104c09081a3095a0e4c231846505aa00340df8ab1045228cc11a822f077e3b0a090c1210a46082a121cd45111215ac449423b8376188c24b86211d9607aa118c22d0376005c43a823110a6))) (q (q (ReplayFast.packedGroup 6 0x1c046b34295852a0a1c03940eb872207940758a42876329546fc41e3807e2e9a0e5c1cb03c608c470943ad8ba22cf20cdc19b04f10eae0f385a306ba0b0a177c487159e088a006c1f100190b3e2a8862084ef0bbc0c4c1890521083e118820e84bb10bc13b414785ee0b3c57980a91c8e09740a342ef86f20c9c17f839084bf2d34456413d8c1e0bbc2c8813c836300dc5b5414990ae22c2046c32904be052404680728217087c554810a815306c405441af836206ba1d0c1b11b8100ce0d8803282bf06c40af40498362012200bc1b1002d0ce60d88338873b06c41fc42e183620b821c8c1b11f110a7e0d8829e871706c452041478362051a1c1c1b11c1909e60d8827886f306c45ec4375836232221b8c1b113190d7e0d887ee86bb06c45d643598362292a1a5c1b117490cce0d88ab0864306c4549431d83622fda131c1b104c50a460d88290863306c454a42f983620be2039c1b100e50c3e0118ada837f12fc66f84e6801f06c400740dd88f20cf42b081bf0bae0372176c5df00090ba66b785c285c32bac2e142d5875a170a169ce330b850b2e7ac85c285871d8c2e142b79bfe170a153cc1d0b850a8e6f585c2853f0a7c2e1429d9586170a147ce190b850a2e57485c2850b146469e427f9b22170a13cc8050b8509de53385c283c7078c2e1426986b2170a125c59b0b8508ee2d085c2846b167c2e142338a0e170a0f3c1e70b8508c629885c2845f14d42e1422d8a6e170a115c5190a8908a629985c2843314bc2e142138a321362107c52b0b85082e29485c2840b146428542038a0a170a100c51906bd07e628c85a483db14641ae41e98a5a170a0efc3ab075e10220dfc33d08f231ca0ddc473023901e670e807903fd06de453801d0a1d05de0bb84ea836b15842d841b19cc61f820d7c7ef156e3e220d3c33d0e5505c61eb827d0b7505861e88e1f174212ec23f84e902e205846eb80b90b71068e6eb80b90b6505ae21e8ba282cb0bdc16741638926090a06dc60708de187205bc4870f4102a6197832906022902032c001016d00be017890102c623d405488d50c120192054c90102c623d423c802f021e23c447682c300ca17442eb86050c0e17bc3cf899d07fe0d0434e82de80cb11e43d8402f910224040b188f508f21f9c47888ed005e019440e85f50f3e267451e89b11b361864619816a80cb11e408780d30ed22e62017c9010ac223bc017890111fa157c054856700c902a60b188f5113e071405483e502ca22ea054c343103a02a455e406581b601920b2c7e9174a318477940db942a227c0578a7c80cb00bc314816311ea240408787e711e223b440e84790bea1ea43cf87a70d8e267451e875b1866044c286816f00ca068c142820302ca0f6c63e871f193619cc06d8d1882cb1e9c3ad84eb02ca069a0d1c6cf0da619cc39281651a25019623c85f50f521b1c3d3875b02de1e7c4ce8c330f4a01940d1824b049a07fc0d383db0e461c8432886dd0cee0a9c16f41a78f4e1d6c3cf899d09ca13ac06d8c9b177637f20d1c16f186607f410181d5132e194464d872301b6344a017c90102c623d423c84db0fce23c447689030bbe180c017881d0e261e743d4879f0f4e1ef4363899d147a26c43ad8c331b36115406c856102d6044c286816f03460b1c31b824f1e19068e23c8a57186e05943c0416f82ee00d42758081040505ae22a833d0225058e44f803d1175054e233815282bf0cbc193819b05f104fe29c8a18827b332431f41358bc622aa090c1211101049601b817701c5048e6ec86bd03fd04862b78eda823f3cf441f40f38c5a1e5a06ec6990c390366302855f0c3900460bc801081ab12ec20e40b98c6a18ec1278daa810f07844e44051812a1e5a01ece63001e02d40dc82b2806706747c4802e805b04e47a6402b873a143a006c001001a00ac016886b1d961884311856f092621a2016c00d00562984000898b115100ae015887716b600ac43b800d1e822b32015c00d01e62d6c006898b0715005e6e98727040d0036006885880230f445eb8d8c801b003444a887b1b22084a006c00d197a20da006c87b000221641568b471a6900060068001116e0004006801111d60b640af8978802300441fa89e8802300340008db2801b021c0088fb5010e00445c6802b001a28cc0168c6b002e00cc16b88511a1a02e2019c01711ce343406e402d971a1eec3e286230c420b5c247856f11b90046015800d005a00440198179115a0c8443d84a30f76014474486250ab21f7463a85f516ee07b2019c087002221ec015800d00662a6444e803d115902fe24b8c74809308ac0278072807b005c2fa87a9133e0c8c13b87a70eb6392c3df879f147a267433388a1114a1f6c6868e7703d20124313846b092e30cc2738c750a8e036425a80a90246038c01e89c70cd612e437f40498bea1e9c3ad8e4b0f4a1c3c3cf8a3d0f52199c3ce86d7114222943ed85590ade31d422d8049014202a4287851107fa002c27384eb054e06b42d680bf026e04fc07182cb007a184476340bf9c7218444fd40498bea1e7c51e899d0f52199c3ce86d715fe03942878015007a271c335866f017e193c6668d61054e06b46be403380560044028887b001a22c4535846b0956125c6858048802300ac30a800d002e2a6406a817502f20c840b78033121624b465d85f508d6) (ReplayFast.packedGroup 6 0x78e7ee81e2857f00fc0ce80f883c71dec0f081e311190a1e1f3808e83c70afc0f18155050d0afe05488f712b6034c45581dd01662a7a146ca4d001d0a1e043877a83730a1c7e140a9801e06e405440eb86020afa054c0a9051a03aa29fc443089a221a29bc19d031601ca29ac4450c4514ce20383e1094514c601a86d501c503ce3de80f306aa1f34380860b06fd00be017883e851b0a341c8452d8a5a139a297c5490b2514b603f84e4846302a4118818d07160c9a070c2a104620c9a03bc0df00ee0382295c28b072114a61f583511669105601c827b07a21e543c68793133e199c363870d0eb6355c71b80e31ac62bdc274802d1c42105404880c70d0e1a0c05640fb872203ea0b2cc3902c9081e1c7820686fb28f46fc416b8a7a0f841be403382d6032c0198a488a4f308c454452589660f1c2534523832e01ca290c35d064d146625d83f68a2f1af46ec45158a7e100c2ff44ad8b66096c0da423186ba06840544207872612b20e7c1cf03ce08c414b8206800f0f14003450b852e2c1a284c32f04cf091c11f808504cd141e0e08ece84cf052c1334505891e188a176c2ed16f5140e18e85ca8a0306340d0807289e32fd431a43ad8ac229743da83ad0c39017e02f85f486f70f841bd426784ce01ca269c53d09e1010e02182088753180c7ec8c48869b092c2e4426980820d74585403d87c2086421a826909a600f425183a90699134e0d0818d09a50eee1a286fd045105862b787b680ef01dc1dd401f803e058227fc01f1c2913f600f8cc28173007c05c44fb803e31f2112c01f0449044e00f811289ef007c4cb4489803e37721d2c01f0749116600f898e800f007c00343fb803e36aa179c01f05e50f9600f8bd48503007c14043d9803e39aa1e7c01f1b590f1600f86528783007c47943bd803e35421ddc01f19b90ee600f89fa876f007c24443b5803e33321c3c01f1ae50e1600f865686ff007c37f42f5803e1c72151c01f0cf909de00f867884cb007c33a406b803e01aa117c01f0ce508a600f871683d3007c32c41b5803e0bd20d3c3dd0945041e0d0835c80f709dc1bc4069815e01a41da80af00d200046094069902a00044404067898e007c3a587490e063a5c37f405f942e139a00fc01f078224da01ec269086a0dca00fc06900ce245400f892700f624ec1dc83b7007a219c02f84791b021d4c3ab87350e1a041c1b68b130072208a02fc06700be2452034c067122a01a402fc5fb0846017c49540698ba6019c48a807b1276007c49383bb076e11e40d340679e5a24ac2fc8539045224cc2f483e480bf01ec49d801f124e0ee41db83fb067a17a463d82a70ac224ca01ec01f124e0f6413f401f807a24dc2fc805f10460f1448a801f007a24dc03d893b077a0ee41db822f10ce00e41e7836d03d21c34499878d0369017e1e2803d126e2294059844b1411007e1e28915007a24dc4528387070a0dfc034806700be278c41184fb09fa007c21882a310ce00e41e2891509ee22944f18823070e0e141bf806900ce017c1dd8b4708b205b413244fd914a278c20988c105961d0227dc03d126e0e1c1c2837f00d2019c02f85e9140e007a1e2c3c5007b13dc1c3838506fe01a4033805f114a230401e845900f624ec2408d0b1b0113de1e0893709eb106c2fd44d7891a0e521f2c07b12760ef41dc83b707c90fe61348e0a80f70fe403d82e109ea13dc2f2893309f624dc26b85ee89f7108c2fd44f988a2189227bc3f909db382427644f587f201ec49f862108be2fb427643f987f2229451d874087f30fe41e0c2e10bc20f021fcc86700f60ee449b83f912662c4c7968823122a2bdc386878d077a0edc4e785b087f324dc03d8c2d122a0ee41db8a07124e0cf44e78c7a878b352449b407b85c224ac03d83c50ea60eec1db8d2309c901ee170892b0bd20eec1dc83f9126e136403d892687f30fe449544f3886e17ea1fcc2e10bd217ec201841b07f113c61f085ce878b17a41e243fb87760ee41db83fa89df09ec33144d7939e135a276c62309b73b2c247839489b3110431144d78f4a1c3c6bc44d380e60a4412585cc834735e40d144d18bd21ca21fbc5e50ee104f62f4813c845f0fdc11744cf8bd23c4a06ac5e701a900ce0378032895f136c25744ad89b612b21e1c4db0785133626d84d6829b14040a644cb89f6053225cc4ff029912c627e814c894f13e40a644a38a0605320cec19d029906860d0814c830f061c0a6418b831605320c6c18d02991286265814c892312440a6448f891e0532246c48d0299067e0cf814c893f13cc0a6442d885a053221cc439029910d621a814c889f113c0a6449d89ee05321f3c3e70299126e27a814c87c70f8c0a643e187c2053224cc4f102991256277814c891713440a6447f89a60532233c4cd0299117e267814c87bb0f740a6445d8932053222bc4a10299114624f814c889b12740a64193832605320cbc19702991116251814c888711140a644418936053221bc4510299108e21b814c8837110c0a6419983320532203c44102990ad601c836d056a17ca201c44d02990fee1f58b7287f324541ec892687ef0ef41dc83b70a7624cc1f2c5611a810f661de83b9076e0cf46da43cf87720edc01c836d078a1c221e0c9d907810f164d583c187720ef428d41bd93ea17840de43bf8bea264476743b383ae)) (q (ReplayFast.packedGroup 6 0x22843ed84f308a2205c3018561007217ec211841b115635ec45483b105de0cf4025846b090611cc41c87370e161e2c3e0819906de0f1c1ea84b909662b4406181a2827f037405f800d116e11442fd8423083622ac35888a881f30dd44ef40dd827e03e440b80bf135e037209fc00d116e03e440b80bf07a222d458988ab097626bc454833d07d6078a091c3a1113503e6091883901f222d431184ab092e166207cc0bf01f2037606e88a8824703e44548cb1017d03e644d800d116e281c45580bf01a603e451240f188f2012205fc89b001a22dc2fd88a3088e22a421d88ab080617e411b853913a622c2024c33d133a28f46cd804880b3267451e8d9b0a8501262a183fe801b003440b80bf0092227c09188b100b217ec2cd844b086e22ac45483eb01ba0cf445a827f10b60f4469183ff0e561cbc259870f0c8215fc7bd40598bf6048c458800d102e02fc024889f0b36112c21b88ab07a201640c588a8817f2d0c4514059801a205c02c89af1151016609188b101ba22d2024c00d102e26bc4548123116217ec2798453087e228c45580dd07a222d40c5852b13be0b2418c400d8bf60034024889b1396127c659404b947a37ba024c04900b20124451843b001a048c112889b0606272c02584cd0726084c13582b88097055c5314049827e09c4006812311620f441b080d301e209fc42d803913be08942bf823b046a02fc45480491072012c45a86231d9611d2025c56101f6317c2d8404993e60e0c19582fd06420c1c0258049009e0e9c2bc40bf93be037410d88b5107239dc05f862281e304fc13881a5115210c445583510bd203c43ba851b0afe0896112800c81e322ac1a8800d024622c43888af710b6226c73089cb180e378452c80f10999069600681231162037445a828513bd04fe006812311620f4409f885b034a090445a89cf0b6a15fc112ca591135069613f812311620f4445087db0f121e2c3c68735135628f438681a51152281c4558dcd06a217a46ec80371d22160428d8259067612d420e41a581ba2d444e788b4827f048c45883d1007206943c6813f0e1a37341b788ab067a10c445441a58072048c458800d07a2090445a89cf034a1fdc45441a58862273c2da857f1aea153a09fc039024622c400683d10f1a1c341b7833d115210c409f88b50c46124c252854f046a31d209fc00d024622c41e8828b0f261d6c07d883907060034659889a80232ccc41c400d824617ac44f8001001a22a42fd841b088e004445141238bf6048c44f813f0bf2226c2e08326827f048c44f83031135048e153813f1146048c4d3885a827f111c09f85948247166c4558351034a205c00088a91136106c112817900720d4445087db0245089601c81790695048e20282250246316c0eb81d9067e0f12112c039038607141e2822503b2145a202c5e901c634e4347422581821944112434b80ea0f4c1a589f10809089606181e904e608922cdc431087e1656454848f8002205a20ac29b13bd06962fd84f308a6112c21f88a3115222ac15383eb067a0d442f481a48023216c000817911623b9c20a801088a322d42ca848f08a216661678c748b2b188c45a45258c061ed43c687c30c3a16c431a846b0a490ec61f5833d07620ffa0d6c1ad038d164e56088b48a5314b475d8a56850b3a4c7658623050a31d20c5c351067a062c294458f8c463a4c78e407f8f4e1c443d48667006e0db403f80e2883b0d44267841d07e2030c1dc457d896e36820bdc16702f609922bdc46d07fd15c61ff83ef07da13da2b5c25b1dad076e12b81da8a47061c29145698b0e183c2b2c5f517ea1f322abcc9b09ed153e3208643060e133207dc4810ecd0106059804101f5152e2d38a290a7a171a093c17b024d0d1613286fb0a1e00561a2801b002a03922a2c0d90c3a159c17a454387de035e06b81128a8317b428fc37d0f3d02062d980810b6110661948419064d023604683268833063414840c983ce08b4064408181020a02207c1d30a3a079a1fbca03001d0e2e51e8e2482c7188c0b1862086f716440ec82eb1cb2279431d430180ea0d7215fc60313d62f3a120c5611721086e23d80a71ccd08361e88d8317ba13920f1cd230e5507260b98b2c834b340c0d284b30c8215fc6da851b09ba1dba0cec4930811062e53b8c7a81f3104c73a82ca81e30e4c10940e98cbe22ca073c1e7045a0b0c064c30106ba0e2c5c040878a7a0dea018c20d006221ec0648087057d0326018887b041a067401f808701e203a45dc403181a615040188a250a9600c41068443057e292407c4031819228940d488a103c6104c0f88031008a00fc07388a3174e0b4c6bd88b706a200142f983f70f3a1e9c26089ab0e22147c28d836b0b22163419d81db01eb1aec17a40c9841a110c20c803f039201cc064818b01e9072620c8045041a110c43d8a2500e20a540e4821b0482103a20cc20d0886385c2a28a2486f70114227837a841b2ee4064820d0aae01ca106c1e30a9e22dc25d85431166178c5dc80c9017a08342f6879d0e6a1ef420c8c770bae22743e68309058614642c38a79114508360f1820d008a228c5128519046508360f2820d052a21ea2abcbb9010e21ea2a7cbb910f62e9c043c0c9007e021c5124543935e28942a1803f1772152e0648545810e21ea2a1c0d30a83077445b834b1cb5) (ReplayFast.packedGroup 6 0x205c3ed81e90e06226c25987db11421924106857f114616cc2ad84b511560d4c21e818b085101b627086e680a726741f6861319360ffc33f801b012602aa021c47707021e9438787a70eb609ec67e83cd098e16ec1cf8a1a8017149c09f87a70eb60cd436589e102e61e7c4ce847b01461e943878a3d1a8e22d43ed88a1066601d40d285b712fa010c2ac8d71054e31d422d800b10b63b9c6868d991a6e16cc0a28d268017010c2ac8527066a1b2c23d813f0f3e26740518a3d0fb6228451281f1035208cc28881b70015010e2938001102e111c199806d066a1b2c23d813f0f4e1d6c6a388b5034a16dc0e488a31efa05cc275879f0f52267c3138207008631d4029817f04e23b9c1878a2482ff1b2c09f81730f52267c0bf8322808728f42328a85078e09c477385af14fe1eb410f82050a2208b40e0804304160dda199c5270002077411383330d11111e293800103ba10fe11381111541046e0a28f0702350d162fa87a50e1e2b643cf8a3d0f52199c4cf817904f6355c2dd8b9105ce0b941e683448877008401281fe8873117c113404b88da012a21bcef30d9504c609886ca886b10d4250814c86f30de40838418808311240204431892e1b2a1a6c2fd069a01ca211c6030ac90e46226839088370f94480422b8312173c2e5822b049510160cf832e88072184000886a801b0034459402f91fe00bc4304401800a23fa1fdc3370a0d02d605a86ca8083010413c40339f1e00ca1f5c1210c410ba629a86ca84d30ba4007403384d200ca0c9c1930d950f3e7a386ca879315ac0a28080816302c4365435f86be1b2a1dbc44d0d950e6629f86ca844f089c45b4275947a267423c827507fe07142a1414f829e17d20ccc1990d950e4616e86ca865b2d1c365406f8a020cb2020c06f00810bfe3de89ab06f630da059c0b310550bd61e483b707323da2155c5df19a9093604e83fd0a0e0aaa0fbc2df0dca0bd205dc0f907220bfc1448326805b1ef44d585e10b0e390c05d857d03b216e4562827d03ee156c2b183cf005a0ee2120c3d31a3e2b9412682408337066c18c42f985320e52152c0c1013e037a067c1ed019d023604682ba83130fdc006415f8312057c15282f883130ca40c4815e87cb20c4000894c87bf2084000891687bb0f741ca43d5829221ca1e2c33d0225028e1f780a308010f0645d83b1918a000440c43a78c420a9c0a043a181661e421c1c03916c901a616d8069107d06e60dc89de86eb163c4ef416182c2277a1b8c50313bd0dbe6de89de86d7142c4ef41cf839e277a133c26713bd042e08589de852b0a544ef42e985d2277a0d7c1af13bd0ade15b89de802f005c4ef4047808e277a1afcaa913bd0d2e4e289de844308844ef433b96de277a196c9b713bd0c863ea89de863b0dc44ef431986be277a187cb8513bd0bf618e89de85df2efc4ef42c9956e277a15fcaad13bd013e02789de85130a244ef42398472277a153c56f13bd087e10f89de85270a4c4ef4245848a277a02ac05513bd014e02989de847f08fc4ef4247848e277a14dc56d13bd0a662ba89de852f15cc4ef41cd839a277a148c29713bd0a2e14c89de850b28f47768be284ff1e7c4ce8275182a3b0213ac479133a28f45ef8ec0847b28444ef421d887212c2088c21d13bd03fe11e89de80970fb425b860d0bbe04e42f6858b0f3a1e7c3d387bd08c226743ad81bf0096326c2bd852d09ce07a434d801b0222024c328809b01fd09ae0cf825f9796277a128c3e51c9509060358d8a847729844ef423783622072112c9df1826205a014c02913bd086e3118215859e136a109c4a1096107be1ef89de83c7178461441b3936226741a08b9b08a906c6364883103ba06c440d82d713e620420d8c9df0d9220c40ee87911aea042a0d2ca3313bd068e2dd82510b61062e2f0851a81bb0f8406e413f801a07ba09ec031113504e627885ec8177161c1e883d7079a1cd44d587bd0afa04e44ed863b0c6a07642eb860b07f6146c1bf80bb126904e62c383d107ae12ec25f83c0824720a4000894281e7158415f40bb897a02ea06ec5370299030e25d87bd0e6a1f342be863b0bb2175c07984168173158c2ad85f50f4e1d6c38887a90d8e1e743de85df07a200e41b7850d15ca16ac13a827d1b7e18ec09c80b8817f10b4772404b9d7614b41324011818e0c3c34581d70e0a359a006c04b11620a9c008800d09ea22a2006c0dd102e02fc008800d014e097c45584d1113500362f5800d116e001444f89df024620e2008c0c31156037440b804b116217e429d885b017e003445b85eb000a227c50388a9027a1a444ef889b0742004209eca3d194e2d440e0855913be0a6c28483268187037440b80bf009622c42fc853b10b600e400688b70bca17ac002889f11421f6c25d8351113604fc2678b7f01aa176c1f980bd0186323c5478dd9113a1ddc3ba813d0e2206c41b582a304ca0cfc19d82f50c9e08540e181b2827f02fc02588b10bd6003445b8005113e226c39d86ad1bb2074c09f8155052104fe00688b70bd6001444f80bf01ba205c02588b10bf214ec42d889b0e761ab46ec81d31cf622743078c8f00721ce43e1873f0cce038c0ad832d05c62a9206ec04b116217e429d885b001a22dc2f280bf09e62c4c2fd844b1f9a22aa025c0bf0bd6003445b8005113e037409f827f10b6)))) (q (q (q (ReplayFast.packedGroup 6 0xc42098c1350416226a047c08f10b602560578100811f0ebc0c98131012a113c1f084a3029a037411782fd06e207647be808f00e5025610b8094829f07bc1ca40958326053c2af856704a214340e281c311421f6c45185f50f3a1e7c4ce8a3d00b2044c0d48e81012a11ac30b8797026a10e410e425191460cf453285f4829f053c4514131875e09440c985b70512113c19180af0262070421b41318ac209ec45383ad14ba11ac3c6813105b216ec0278055078e132c117808d00e610fc10188dc86472d7412842b9944a0d7c3404289851202bc68a83ad08d604c416c804f0572236418bc43f020a01ca15cc56117cd0a26451833d064506560c9819484a3227c057838883ef26c451e850f0c3a03641a086070c1207da115c2f7064239e4280420b81960c5a103c1c905dd07760a984ca832b0edc22180b1077503261718c550191041e18d82e306ba01d41288a3e81f303e40838206815b180c23784b7071d002605a830f076e1044203820a8007000c00480ac80ef01dc66f8afe8037077400d418581f206140ca831d0a41081e1938329051214020f0c0830739055610382b8802f03f400781e102aa005a114c07305fa08aa082c22902090e4e31086231d960a9c1e74105820a0b42151c00d1f7a00342ef82e316f612cc25c83e706ba226a015c4c509822f841518567005615121c7c79d0f7a1e9c3ad81bf0a5101ae3ce87bd0f4e1d6c0df8427084a12cc31a8ebb0a5a01ac52b878506c207b4297410f87260e3c704810e80bf05b402f43c39a12029211dc353031507ee1fb823b03f50eee1058306873f10b40ef4397872e058212ec0bd04b908ee11d8064871702d41f482b286ef161c170430f816a0c3a1b7ccab0565082e141813083d72fec08540dd875e03742ac846b132613b465a40dd89da0e2c0f581d906de118c246828f01ba0ddc0f581d907160dbc23180dd051e12341d783f707c2227c10584350a4e11ac4558e05102d0dbe0f585bf0b7a0e2c1f089cc83d70dbc0f5434d840e0952105c50104160d321c5c38b07ee228a1c5c39f075e156423583bb0be61e7c1c5833d0a4d0eee2e98527067a31ca113c439044d0ebe1fb800c869b12641a68500874f0de4753439f8aa20ebc26b438185b623521bbc2dd07c9097e280825e86df118c113420d841a082c03943598a7a0f8450743558c0626521a6c1d904690a1614289bc83d70ebc0f543498bbe0cd633085f0866723f427689008647147c2fa4317885a10e42124315809e04b2189c187032e0d32188c1a70a660d22187c3b708190c360e48254860f02c41db840a83bf077c41242cb8596003a133c3a70c45055e213815704cd023e027808e860b2acc430430388620faa173c20511750a6e14d837085cb0764039410f821e12ba02bc10f00ad04b609686ca825704ac3654187830e1b2a0cbc1970d950b1e22286ca8543115c365428f89221b2a0c2c1850d95013e02786ca832b0654365419183221b2a13bc4a90d9502be05786ca80ab0154365410982121b2a082c1050d9509c6314831684cf18a41e141f98c5207e2113c641044d0966322822684ab190c11342358c8e089a117c47f044d08b611a822684530c44113420d860e089a105c305044d081e1898226840b0c5411341fd89aa089a0eec303044d07662ce822683ab165c11341c9861a089a0d9cfb9083906a66bf857080ef321403b41398bbe04e20bfc483036505ee2f489ac82cf178428e416186620eea06ec44f01b905161f6857a824f180c31b40ed8542134a066c35904cd019603285268157177c4ec8b48813331a40b084f88127148c365408d88ce089a041c0cd09161092036c189105d014e252836e808713bc491403b8c1e177c75c401b811a0ae2005c5270002205c09e800b113a149c6a388b5008606942db8ee7116a216c16b8083027e1e9c3ad84e507a214b467e87a50e1e1e7c51e87a90d8e267c3ed88a10002006c69b85b300a616242c28259013200ec11480930cd5014e27283d10a5a139c0b3800102f608bc341866900a601b200dc13f0f4e1d6c27283d10a5a139c67e87a9133e059c363879f0fb62284000855b003605ec1dc80938d06014a00dc7db1142006c27e866d0132076401d401b933a0fb43098c9b00a60ffc33f801b0d0a1434049865503aa07f204cc8a3102e1c0c1aa809911560a3c44d4083827e1ea44cf816710b61e9438787a70eb61e7c51e86c70fb62284000846b08da020c68684e31569020e172831f09d236fc1eb8c21045e156c3348d3700db177427f803a8087351c45a885b0a4e04fc3d2870f000212cc02184df09ba077411381a50b6e3b9c5ed8d0c8087351c45a891d0016227416b885b0a4e351c45a8043034a16da021c13f0f52267c0b387a50e1e1e9c3ad879f133a1b1c3ed88a10002020c093806d05c6343427085b90b761524021814504ee0a8c1dc874d0d0a1e1c3098c9b01da132400d80ab0bc234b20a2c54911420b1c0a2874d0a1a03b650d80ed07fd05161c283ed0a1a0ffa021c7a70eb6049c041879f133a1e7436b8043073e1d243a683ff0d3609dc2ed85d71d2a0952036c083044e04fc3d3875b024e1ea44cf81670f4a1c3c3ed806d028a09dc3a6804282cf059c173832280db12cc172806d1a1905160418227027e1e9c3ad81270f4a1c3c3ce89ab0002) (ReplayFast.packedGroup 6 0x4cc6bf838f1382062c2bf85910b9230dc1e38176808f01c408183af00020f542ef80a9008e046419e85f304fe226a08cc4150002180c2ef88a301fa10dc3a78bfd0ab20b6c11e88d8808f1054023853d008a2a42038c10308f20ebc00083d50bbe0194430889f01fa053c07e800100ca28a42ef88ef1176073c1ce811b00e215642a5823f0aaa07e2087cbb302ae1082081c3d50206069443b410387aa06944414101830a3a9a06dc4090746209204bcb79082101362fa87a70eb603ec0b689bb09021e7c4d882db078628f43d4869f0cce2c4461a8aff026e036c2b383db0e4219c434d804d0232025c081401b816a0402000c01b000102ee05d889a807f11ec05380a30aad00a603d88b080032cdc01480011696226c09d8fb280030e4c00040319b8e1e7a005c33d07a205145a78369006e0d5c5ce870309fa068a000c001116a39940144001821e002c000852705ba04c2005c029007e002c41880b31169002e0188029075e043c5a5800a807f043c014803f0d91046e29384790509043e6158028821302bc5f1402980520222033cd711ea1014e310876d0c4500a601481230062014c59f80010a4e0fdc45882971cda187c087814c80a700a401883af024617d43d487a70f4a199c363875b0e1e019c00081791a1a09ec4bb852700a6042408d82d70282189c2ac8ad90959050617185f50f4e1d6c3ce89ab08d6124c02f8d2f072a12cc0da823504b6095c0b3822c8213048c01480670002149c1d780310bea1ea40bc80531a1a0b8c3638977065a09dc3138559054e0d1463a81091139019e1d78029006217d43d2870f0f4e1d6c388879f147a1ea4333812300ce054c0b6889f028223dc0aa846b0c4e156409081fd0286229c28781c1066e0acc0ce809d085e2c3c477414391ee0fe4477803907a22bdc6df80e30b76068c0a1827d173905560b685f50f4e017c5b184b311de0fe42178929037905060b685f50f4e1d6c4be83c307ea1f9c3cf8a3d0f52199c4bd82a50282189c2ac8d370a22143c0e08ce107060aca0a0c7e707ea23b4235814116c6151c27b81610386144a0a9c79f147a09dc31385590716227a033c8ed075e00a401885f50f4e1d6c3cf899d0f52199c3ce89ab0a4e04d40b6897d014e31e4094847b18ba326c06f88ef11ee017c2e980bd026e12cc033829c826b048c181862280530fdc09181530a4e2cdc40b8375001a00a40b1410f894a043c63a4029806200a47d980530c4e124c63a8207113500a66b882a718ea124c01485e1026a226c16a8433104900a613d8173136a0b8c0148fb282a70fdc1fa8b370062002c006414d8c42188c218824282930abc16e80b48247048c65a4131865a0ae206dc0db09d603641cb850e80ab12040b685f50f4e1d6c275879f136203644ce87a90cce029c63c805502fe06ec0b484fa82130424168412387ee351c59b40318062048c10681a105160cba091c12304a904b60a9831482470ca4193818d04c5043614d82f880ab121c02a410581f2226a07fc45d034d01b616d889c809f17bc2b0805d0f3e11ac0fb404399c2143a00dc01b1d4d00c601884d90086220c0c382dd030e04c4018c21b030e149c0008043006210e4036814d075e0ec40f1804f0292123c07e819702aa0ce403983df07ce053c2358487012612e2027c06d030e149c000804300620ec42d3848f01fa065c0aa829500e604b4049804f048e03fc5fd85530f220e541af82a1021a0c52036c043030e220c01fc2dd18b22d72018c527000200c40a68123076200fc2f1800114e21e7439a89ab05b2206c0e4830d04b215fc259840f175e350a01fc00100d900c6293803f00622d2c65f403198b200c201fc3af11060b7462c8105029200fc16c8317113900fe1488193009e00fc14341058ac226e42f7879f05b222746b288a30326041421f829500e6013c1f18b9e832f08145f841879856010a0aac1e502a9053e19e85ed05f61e7a02ac0a700a904ee0e48028825b000416e814c80870fdc59b804305ba1142047c29b029d01562b08ec88087010c047881310b60cb42014043811e01540968527008604ec096852709b20ae209dc3b7016a10340048407093a061c0cb82bd05ca0dc2021c08f075e0154096852709b204ec0a68527076e25c445a80b5081a0acc20381c10085053610d88308277023c02a812d0a4e04c61968b5c825b0fd4000821b08360b642ae405585d20ebc0478901029a227c02a8527076e02d420681a9011b04c4004405587ea075409d81c103de23bc1f08055030e065c03981d9069a0f0202ac4b9045e023417e8a1506be08840a9839500aa04b20f7c33d0276070447687e70566027450a82330bc22c2450e80590f3d04ee0f788ef07c204ec0c3819705fa01cc0ec83710b9a15644538218827707541fa813a83df0cf455e809d07110756235828f054203741ca81d5044e23dc50d833d11de0f841b8822f05ce08d20d4c3b70a660f842038187032e129c039808d03b20a6c1b88299190d053604783af11fa227c0a68527076e02d420882b3066e07041df414d913e158447683f50bea1e7c0fb846b1676070409d8187032e01cc21f88d500d20aca09dc11f00b904c624e8187032e0af4114408f811e0ba409d88b4811f0ebc047852708860c1c1878337026205342a088b0829b110c18383b70326)) (q (ReplayFast.packedGroup 6 0x1160148057090e00dc00780010bbe264c2ac804510262194053803080af00dc02b821500cd01be1ea841904be09b41ac40678a0a18945a5806680af21dc01b882b0052000c698404581fa0a4c19d80cd065d00de082800e80630cf451585f28053003c014826b02a200340078029195a067c10a8625065e08e415640298176003a00bc305113d003e000800300ca227c001800100ca288a006c0b70001002659c81bb09ee0dfc1d940038002002400280290006278c0068b5d001d000e00680010c2a00241fa8237002e10b4203803100060b2c44d40318002177c2f7879f147a00a41db80b5012d005e0048029061e00341b28086801f002444f801703e2002400788fd00520edc18780b5080e0232014c009001a0fdc16e889e801f005c006856100021c4c3ce87a513561c3c02282e0801b002400081fb120211041998017142a1c4c3ce87a513561c3c31382330ab20112004c00d07320022006c009001e278c006400f8062003c00489e3005100c6004802b93c6226a007c00913c600dc036803109b200dc00484430ac2000474385a7001e2cec0e08a2500560e34085402b843e07ac122802b047d00c602b800900620fdc0364057801200c42b080011d0e00040048031088601cc389879f147a289410f840907f601ba018c9e30105003e0078409039a087c1a381eb047a0914015c28b00ad00261d78037005600c400083b703320024458841505460caa018c02b006e01fc018837902a100c6458803100d901fe01583a7119901ce00781cd043e01ba015c03700e600aa022c0010b0e07cc453402b806e0114004802a808b00dc00b80450ac2000438989930f520b6c08a81170cce01fc042c817055e280c1d0407f95fe2c3c05e8a8f11b101162b08001002e1c4c4c987a9022a045c3338045103101be20481df05060912022cb0f117d00260cc8008806f03e4042403185ee0b2403740178112005c03f80b3027a227a00bc001008a005c002c005166d005e01b801700e600c2043c087061e363c44e408785ba0e02039c0010ac2177c203871313ba0ddc29240318002011401b840703f6240422086270ab2048438980310339011601b851501d20c6c00b808700e631140224073802e021c18d807280ff0a4c2024037802e000401b81fb000a0b74196802a806f01fc01b8087120211044778001002e189c1cf88f701560b82043c231010b13644684083883e22d201bc037075d01fe27a80e8806f2d2c01b40458002177c2b08603113e08ac1aa889d08d60b6c0cc832105c60d74108812d03ce01142168a250996022c15f40738fbe0b84038c0010bbe17bc3d2870f0f3a1ef44d585610c06161c1d483c91941011672e889a806f005c015c159114600042ef85ef0f3a180c05580bf1155005e04483d503120004148809d0802177c00b8443005614f4022808702d60d3c19b8269137e17bc0e0879d16060822015c01700e200ac16e81948057027400b844301ee227a00bc071013a00ac20380171176226c16e830e802f0f54015853d080e0f84000809d031210041488071006e005c45588a105c200042ef8603040217b41b9879d0f3e0cdc4d587bd147a144c28785590abe159c2e4857f024e147431a81ab098203d40ed4037880e00dc07e81e0806f14f420383e1052213b444f813f0f3a1ef41c88593197e00da023c57f047500de02382e305de00dc1af873c808f00042ef8603024e18e42bf84b30996024c0f28084806f101c705837309423d92015c001013a01c40c4840107aa13b4039802b05c2000411b83f511760524001c003115500ae02382e0800700042ef85ed0f3a26ac09987a70e221e7c4d88a3d0f52199c4cf87bd0e6a180c44f88a1114639641a8817b0b1a32fc17a89930ace00dc31984c100560e140ba8ad700fe18f434280e50182000c1ec4037800205ec2c683510c06177c2f6879d0f7a39643d387110f52199c39a8b7b099e06cc18f83f307e200dc31e838501ca0cfc7844073800202740c4840100e2177c1ea860300e6073c10181e70106023c1ad85f1041e1e742bf87bd024e18d417184b3058238d444f8391097211a41ee408f885a03fc1ca848d0425020e1ea8071013a0624000840100e6079c0e784ed113e020c1ad820f049632fc04940858612040a041c07300020a4430180cf04661cf2039c001046e0a4430183f503da01cc0418b4b0002177c2f6879d135604cc3d387110f3e26c451e87bd0e6a180c27688ab113e22844518e5906a205ec2bf858d197e0bd44c985590ace172c1e3836d006e00ac0d94083800210b407f8083084212cc2508139072a15fc14d849501b501ce00085df0bda1e7c51e879d0f7a07b4148860309da033c07780d105c60c2c18481270c7201cc2bf84b307ce02141b8808f01ba11a4166834a8207044413740ef8002164c07e80d10562052c07781b904e10346068828c819f00042168083084212cc24d84a1027215fc08685ca813b0f540708bc080e30f54276800103f60ccc43b84ed01c22342023c42d019d0066044810308f20ebc00086030bbe011c19e85f315a61e7c4ce89b11afe2c5c0a2809d0032151441586b319de071a023c3af020601c402383d50e62105429e881f02320eac44d81cb0f1d046623c80010c06177c5fe85ed0ab2157c2b3879d0f3e1e9c4d5899d0eb6) (ReplayFast.packedGroup 6 0x177c00185ed0f4a1c3c3d3875b0f3e26743ce87bd07ea0194025802508f605b40538c5d143e34bc5a9897d0bb60d0c0df80291bae18dc1798257049e094c64c85b3007e143433d402980020ebc2ef80030bda1e743de8cd919aa012c00c87a50e1e0fd4032828119320ee2012c1850043226c5a5885d003300041fa8065166e004c1d780010bbe17b43d48667003a006464289b30fb5007600083af0bbe17b43cf8a3d114230645f540198032007401082ad02ca367a010c89d05ee1a2200cc013075e00042ef85ed0f521b1c3338019190a1f6c60a843a803300041d785df0bda1e7c51e899d113600645f58c1519ed006600083af0bbe000c2f6879f0026366c51e899d009600740c1847b014605b4053812900be006457f84bf0d0e031a00ec001075e177c00185ed0f52199c3d2870f0f3a004c016804b0f3e366c51e899d0d8e1ef466a8cd9003a0ed400c81c3077a0fbc05082a902e204bc7298386803b1ad4132803504fa1ae2009c013124a004c00083f500ca005c0098ea701520222009c22500020fd40328b371d4e004c00083af0bbe17b43d387110f3a1cd40d7807d003a009c0108fa5180600cc3f6401d80020ebc2ef80030bda1e743de8cd919aa1e7c6cd87a70eb611ec697899d1afe028c51e804b04ca00660e883b4802700041fa8065166e089410b87db114200041d785df000617b43ce87bd1d4e064418c8da719b233543d3875b1356012c083832505160c7407581d31c8609e2008c075147d001e0c4801303e2185400083f500ca000c0088007075e00bc4768055046d001e0088013000611e4000897f0bbe17bc3cf899d1afe001c02a8003000211e42ef800705b6006420a83550ab2205c40d800f847a1e42003c00308f200042ef80130bde1e7c4ce8d7f0f521b1c1aa85670abe180c0c083f500ca001c0078021004a016c03181ff101e1434368814506fd003e009800308f200042ef85ef0f3e26746bf87a70eb626c43d486c70f3a1ef41aa85670abe180c0c083f500ca03c400780ad071e05bc2a28c370dca00ec16f40078002000c23c85df002617bc3cf899d1afe1f2c301818106aa159c2af80f11d4e09d4286879d0f7a1e9c3ad81bf000e1ea436383f500ca0b7c01d8a5700ea01e41ae8ca28033000c00085df0c0606042db401180020fd40328011166d004e000860307ea000c1d780190bbe0602008c0030002180c1d785df0302040416d85b700f6057c45c400d91563e1444e4009800600047838e21096e300427d4007800611e400083f500ca1b8437183850d4a12dc130852d02f9000e1d780030a4e000400680070052000c03280090002177c2f7889f0f3e28f408440098052000400180650012003408f400f947a26740e2850d00b2044c0288a1c801300a4000800300ca235444f801d0abe180c2ef800f0bde1e7c4d88455147a26743ce89ab000e034c3f388ed001a0044009846b05420a3c6438203187e3664696864b0011004e00085df003a17bc014800300ca001c00680af0ac216dc3cf8a3d032604ac61f88ef089e0f840ee4011947a26740e2850d1a5a035a003c00d000e0004014800300ca047a003c001005208dc00780030bbe17cc3cf8d9b136228f44ce87a90d8e199c3ce87bd135601943f388ed001a2354307801d02fe001c02e846b05420a3c30e80d9186601241ca81130a1a00ec1018009006e2ef427b86510f2e0b142ea84c3098207a40088530800f00a4000800300ca00742ef85f30f3e235444f8069147a2f8c01480010006019400788ed0fce08dc2ef85f30f52199c3cf899d147a366c00e817f02b6004c477800d0126092400385b711aa183c363879d0f7a26ac2ac855f006234b4089850d006e13dc32883ed0f2e0b142ea84c3098207a40088eb4806f00043078a3d133a1ef42ef81d70136335c03c83ed05e20e1a018c3e104320c4a009c3c501422c3a003c0010006019401488ed001e08dc2ef85f30f521e7c46a801d0c1e366c4ce86670f3a1ef40068b3b0556158402781c303ee056c1be83fd05e2004c0728d2d006a001a014c00d0201007600682e91969004e2ef83a500ed003e00780010006019444f800f002600741ea80e110b500760098001001e1c4c3ce879f0f7a28f442d801d0ac200040068199001e0c84115889d01923bc200ec00d003a014c43b401d8462004e44d800f8002000c0328305001e0e9c1ea400f801a0254000800300ca003c301800d0ac21c4c3ce899308e6120c3cf8a3d00260b7c75e8d65049a007440987cb104201c4073401d80021c4c3ce87bd0bbe33542b0879f147a1b343d2870f13621ea43338603001a000c0328c8505e201dc04080bd0f460c0415d40138d9a000436f86e10d5e0e1464e850f0b06153400e81ac801f00341b382c700cd0036001800d115200340018c22801b003c0148037001a05441bc8819008a121c01e8001001a1c4c3cf8a3d133a36643d486670f3a1ef44d589930ace157c30185df014e32141118c331afe0474018800900262a740ae8ce8801b0034022c029001e00dc022850501f20b3c04c4045800634c41b7403d808a015c0078029007a204c006806e807b01141b08057090e000400785df0006029c2f889930f3a1e7c2ac85610abe159c4d5899d07aa35fc11181bb082a0f84076886d06fe172c01e8701008d))) (q (q (ReplayFast.packedGroup 5 0x1d6c3d486c70cce1e743de84810016180c003816d009a029419a8d1b08e206fc04f84f70386090400440058002040400280150662001c293871311421e7c05a818e802b001c2938375196a001c2938025002a02c416c82af03e900561708025002e32d400180010bbe001c0d881790e26229c4c9879d0f521e7c237847d1356199c51e8133036e143c00a801b007238dc0e180e301223c2a00dc2e1196a000401281b1000605e400b899308de11f4389879f147a06dc287801506c207b43d2870f1baa180c3ce87bd1cb2177c4d581330f4e1d6c3d48667133e001c293832d0036008409c84e90b1a0f4c244402186c207b400080030e261ea4333879d135612cc25d86331156062c21583631ead006e00081b1196a180c0018aa51dba0bb445584b3097e10ac0148458802b000400187130f52199c3ce89ab000e058400a858d0df2062c21186f706a5005e65a8025002e006c00180010bbe17bc3ce89ab0266186c3de837b0f4e1d6c2b3855f0ac2180c0108e7105fe3f1417640218f4e1d6c001800118ae177c3ce89ab02661ea44cf8a57071e270461e86330315006e0128cb5000e149c0118cb50ac20f5400b80250abe156400086030006177c0038527036205e42f8879d0f4e26ac3de875b0266396430d84e7066a0f1c626801b10b60dac4514017804a040465a85670abe15840008603004e000c2ef80070a4e005c2f7879d0f4e1ef43ad8021046e278c3ed861b005e0c7c01888ab0866032c035403180062754000402f8002180c0018aa505da22ac259843315c5008600085df0bde1e9c3ad87a90cce267c00181791a36186c4ea84e7096e008417582731aad005e0128cb5000e149c00b8023804602cc09e4017800e149c00d8003004a00040d881790bbe17c43d486671a361e743de8cb50ac20f542b3855f0ab2216c15b80170afe049c2be848919ea00a605e8124804f001c293832d1135009608081348047040432e8860802f00042ef80070a4e000c15b857f084639a4259832d002d004600180010bbe0b8c1ae8dc30021008600085df000617bc3cf89b10c0618742b3879d0f7a1e9c3ad81bf01b21ea4333854507721a3475b8ea5186900663ed80010bbe000c2f787a90cce12cc25d84df0032005c3808039161e3aac32740198002177c00184b3097613741ab82b5002f22ac1fc88a28027001c021400b8f420002003c00b0b6e06940038cb4801700041fa80650032004c00580168027218c5a588a08017008400c801300020ebc2ef80030bda1e9438787a70e221e7c4ce879d13561cd40128023004e01843e98fa51762372414f800b0fd900960098001075e) (ReplayFast.packedGroup 4 0x1204009800d115612ec538851906aa03cc2af8567071d00364f1800508260b6c0064013800a278c0cd806c8023000c00085df19b2034c002836100821f6c45888ab055612ec7818001000612ec2bb81e901aa372c20b400f81960b4c7cd400b8056002600385270016227c004826712010026000823700120c12005c00f010a002c1fb800300021c4c3d48667000a05b405287a70eb6346c3d2870f0f3e28f43ce8485116225f401680111a6e004c6df801916c5004e001800502da346c4518013013e0a9406f825d1155004600080030e261ea4333800502da346c3d2870f0f3a00b43d3875b12fa177c2ac80b91146004425d80c30b5213a2008c003000222ac062842f021e189a005c00300160214002816d00021c4c3d3875b08e21ea43338d1b0f4a1c3c3ce87bd001e177c622885b090a051c1ea889d12fa336415580110586161c04085590ab6189c610846b0691003e042800b196a003c004c00100061c4c3d3875b0f3e26c42ef8005090203ec1aa80d907360022007c005188a22d442d82db113a38f473d400b844a00042ef8003079617bc3d2870f0f52199c3ce800b000a05b468d82e1005a1a5a005c8d1117600140018481001600041e582db132615642af8567001220b440b881b082a003a004c003000200142ef85ef0f4e)) (q (ReplayFast.packedGroup 2 0xe00385270012000c4f1889e8007002c00489e3000600040068cb5035e121403e88b10c1e003c008856911550046000843301961c64711400f93c6003465a8485116200140d7807d0fb6000c00085df001e22ac538879d0f4e1e9439a87bd0eb61c3c008801f114500364f187db000600042ef80050c06) (ReplayFast.packedGroup 0 0x75e000400e80028003000400282dd03f5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294949 : (runProg 6 (evenMask 217) (s2294949,get4 s2294949 0) p2294949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2294949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z995 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4002 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1203 u22 22),Z2345,Z3412⟩,⟨⟨(R Z621 u5 5),Z4077,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1585,(R Z2486 u128 128),Z3644⟩,⟨Z782,(R u37 Z1875 37),Z2807,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1056,(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z444,(R Z4020 u26 26),Z444,Z444⟩,Z1226,Z2370,Z3469⟩,⟨⟨Z685,Z4111,Z685,Z685⟩,(R u30 Z1620 30),(R u113 Z2621 113),Z3690⟩,⟨Z804,(R u37 Z1913 37),Z2850,Z3860⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,Z1125,Z2260,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z497,(R Z4039 u27 27),Z497,Z497⟩,(R (R Z1393 u89 89) u123 123),Z2394,Z3510⟩,⟨⟨(R u7 Z722 7),Z4131,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u50 Z1729 50),(R Z2695 u114 114),Z3733⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z2892,Z3882⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3984,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1163 71),Z2299,Z3333⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4057,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 (R (R Z1525 u22 22) u26 26) 30),Z2444,Z3602⟩,⟨⟨Z762,Z4150,Z762,Z762⟩,Z1818,(R u50 Z2764 50),Z3775⟩,⟨Z945,Z2054,(R u57 Z3001 57),(R Z3906 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3934,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R (R Z2164 u105 105) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z366 71),(R Z4007 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1210,Z2351,Z3425⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,Z1590,(R u121 (R u113 Z2532 113) 121),Z3652⟩,⟨Z790,(R u37 Z1883 37),Z2813,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),(R Z2221 u123 123),Z3211⟩,⟨⟨Z455,(R Z4025 u26 26),Z455,Z455⟩,(R u57 Z1254 57),Z2374,Z3477⟩,⟨⟨(R Z699 u94 94),Z4115,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u113 Z2636 113),Z3707⟩,⟨Z811,(R u101 Z1936 101),Z2862,Z3864⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3971,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1129,Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z525,(R Z4043 u27 27),Z525,Z525⟩,(R u30 Z1452 30),Z2408,Z3519⟩,⟨⟨(R u71 Z736 71),Z4136,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3752⟩,⟨Z891,Z2022,Z2908,Z3886⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3989,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1172 71),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,Z1557,(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨⟨Z769,Z4159,Z769,Z769⟩,(R (R Z1839 u44 44) u52 52),(R Z2777 u22 22),Z3782⟩,⟨Z954,Z2058,(R u57 Z3013 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3939,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R (R Z2168 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z389 1),(R Z4012 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1217,Z2359,Z3433⟩,⟨⟨Z653,Z4097,Z653,Z653⟩,Z1595,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3658⟩,⟨Z796,(R u101 Z1896 101),Z2824,Z3830⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,Z1108,Z2252,Z3230⟩,⟨⟨Z479,(R Z4030 u26 26),Z479,Z479⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2380,Z3495⟩,⟨⟨(R Z704 u94 94),Z4123,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2680,Z3713⟩,⟨(R u1 Z825 1),(R u101 Z1941 101),(R (R Z2880 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨Z288,Z3976,Z288,Z288⟩,(R u7 Z1139 7),Z2268,Z3321⟩,⟨⟨(R Z541 u73 73),(R Z4048 u27 27),(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2415,Z3546⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1773,(R u113 (R u101 Z2732 101) 113),Z3757⟩,⟨(R (R Z913 u66 66) u114 114),Z2028,(R u57 Z2919 57),Z3898⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3994,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2333,Z3373⟩,⟨⟨(R Z593 u92 92),Z4068,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1569,Z2465,Z3617⟩,⟨⟨Z773,Z4163,Z773,Z773⟩,Z1848,Z2793,Z3787⟩,⟨Z970,(R u57 Z2076 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3943 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1046 u5 5) u22 22),(R Z2193 u44 44),(R u30 Z3167 30)⟩,⟨⟨(R u1 Z401 1),(R Z4016 u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1222,Z2366,Z3439⟩,⟨⟨Z674,Z4106,Z674,Z674⟩,Z1604,Z2594,Z3666⟩,⟨Z800,(R u37 Z1907 37),Z2837,Z3835⟩⟩,⟨⟨⟨Z161,(R Z3962 u26 26),Z161,Z161⟩,Z1115,Z2256,(R Z3234 u64 64)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4034 u27 27),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2386,Z3505⟩,⟨⟨(R u7 Z713 7),Z4127,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1723,Z2690,Z3719⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1971 7) 37),(R (R Z2884 u52 52) u64 64),Z3878⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3980 u22 22),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1148 7),Z2273,Z3325⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,(R u30 Z1504 30),Z2432,Z3591⟩,⟨⟨(R u71 Z751 71),Z4145,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1799,Z2753,Z3761⟩,⟨Z924,Z2033,(R u57 Z2925 57),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3998,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,Z2341,Z3386⟩,⟨⟨(R Z597 u92 92),Z4072,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1581,(R Z2482 u128 128),Z3632⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,Z1868,(R Z2800 u114 114),Z3801⟩,⟨Z982,Z2124,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z996 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z361 71),(R Z4003 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1205 u22 22),Z2346,Z3413⟩,⟨⟨(R Z625 u5 5),Z4078,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1586,(R Z2487 u128 128),Z3645⟩,⟨Z785,(R u37 Z1876 37),Z2808,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,(R Z2218 u105 105),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z447,(R Z4022 u26 26),Z447,Z447⟩,Z1227,Z2371,Z3470⟩,⟨⟨Z687,Z4112,Z687,Z687⟩,(R (R Z1631 u28 28) u64 64),Z2626,Z3691⟩,⟨Z807,(R u101 Z1932 101),Z2855,Z3861⟩⟩,⟨⟨⟨Z186,Z3968,Z186,Z186⟩,(R Z1126 u94 94),Z2261,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z500,(R Z4040 u27 27),Z500,Z500⟩,Z1447,Z2398,Z3512⟩,⟨⟨(R u7 Z723 7),Z4132,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u50 Z1732 50),(R Z2696 u114 114),Z3735⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1999 71) 101),Z2895,Z3883⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3985,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1165 71),(R u101 Z2304 101),Z3335⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4058,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1553,Z2450,Z3603⟩,⟨⟨Z764,Z4151,Z764,Z764⟩,Z1822,(R u50 Z2765 50),Z3776⟩,⟨Z947,Z2055,(R u57 Z3002 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3935,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1020 u92 92),(R Z2165 u105 105),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z367 71),(R Z4008 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1212,Z2353,Z3427⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4089,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1591,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3653⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),Z2815,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R (R Z2222 u105 105) u123 123),Z3225⟩,⟨⟨(R Z461 u26 26),(R Z4026 u26 26),(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2375,Z3483⟩,⟨⟨(R Z701 u94 94),Z4116,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1656 u94 94) u128 128),(R Z2645 u123 123),Z3708⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z2863,Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3972,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1132 7),Z2265,Z3317⟩,⟨⟨Z529,(R Z4045 u27 27),Z529,Z529⟩,Z1473,Z2409,Z3522⟩,⟨⟨(R u71 Z739 71),Z4137,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u37 Z2716 37),Z3753⟩,⟨Z892,Z2023,(R Z2909 u128 128),Z3895⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3990,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),Z2329,Z3352⟩,⟨⟨Z577,Z4064,Z577,Z577⟩,Z1562,(R (R Z2461 u44 44) u64 64),Z3614⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,(R (R Z1842 u44 44) u52 52),Z2781,Z3783⟩,⟨Z958,(R u57 Z2067 57),Z3052,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1034,Z2170,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z392 1),(R Z4013 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1219,Z2361,Z3434⟩,⟨⟨(R u30 Z664 30),Z4099,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1597,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3661⟩,⟨Z797,(R u101 Z1901 101),Z2829,Z3831⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,Z1109,Z2253,Z3231⟩,⟨⟨Z482,(R Z4031 u26 26),Z482,Z482⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3496⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,(R u37 (R u1 Z1672 1) 37),Z2681,Z3715⟩,⟨(R Z833 u49 49),Z1957,(R (R Z2881 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨Z289,Z3977,Z289,Z289⟩,(R u7 Z1143 7),Z2269,Z3322⟩,⟨⟨Z546,(R Z4049 u27 27),Z546,Z546⟩,(R (R Z1497 u94 94) u125 125),Z2418,Z3550⟩,⟨⟨(R u71 Z746 71),Z4142,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1787,(R u101 Z2736 101),Z3758⟩,⟨Z917,Z2029,(R u57 Z2921 57),Z3899⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3995,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1187,Z2335,Z3382⟩,⟨⟨Z594,Z4069,Z594,Z594⟩,(R Z1574 u27 27),Z2468,Z3618⟩,⟨⟨Z774,Z4164,Z774,Z774⟩,Z1865,Z2794,Z3789⟩,⟨Z971,(R u57 Z2080 57),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3944,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1050,(R Z2194 u44 44),(R u30 Z3178 30)⟩,⟨⟨Z410,(R (R Z4017 u26 26) u27 27),Z410,Z410⟩,Z1223,Z2367,Z3443⟩,⟨⟨Z679,Z4107,Z679,Z679⟩,Z1606,(R (R Z2615 u49 49) u52 52),Z3668⟩,⟨Z801,(R u37 Z1908 37),Z2839,Z3854⟩⟩,⟨⟨⟨Z163,(R Z3963 u27 27),Z163,Z163⟩,Z1121,Z2257,(R Z3235 u64 64)⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4035 u27 27),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2388,Z3506⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u50 Z1724 50),Z2691,Z3721⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),(R (R Z2885 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z3981 u26 26),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1149 7),Z2276,Z3327⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,(R u30 Z1510 30),Z2435,Z3595⟩,⟨⟨Z758,Z4146,Z758,Z758⟩,(R Z1813 u97 97),(R u50 Z2754 50),Z3762⟩,⟨(R Z938 u27 27),Z2034,(R u57 Z2928 57),(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z3999 u22 22) u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1200,Z2342,Z3388⟩,⟨⟨(R Z598 u92 92),Z4074,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1582,Z2483,Z3633⟩,⟨Z778,Z1869,(R Z2802 u114 114),Z3803⟩,⟨(R Z991 u28 28),Z2126,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1017 u92 92),(R Z2142 u58 58),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z362 71),(R Z4005 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1206 u22 22),Z2347,Z3417⟩,⟨⟨Z628,Z4082,Z628,Z628⟩,Z1588,(R u121 (R u113 Z2525 113) 121),Z3647⟩,⟨Z787,(R u37 Z1879 37),Z2810,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1060,(R (R Z2219 u105 105) u123 123),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z451,(R Z4023 u26 26),Z451,Z451⟩,Z1228,Z2372,Z3473⟩,⟨⟨Z689,Z4113,Z689,Z689⟩,(R (R Z1653 u92 92) u94 94),Z2630,Z3694⟩,⟨Z809,(R u101 Z1933 101),Z2858,Z3862⟩⟩,⟨⟨⟨Z187,Z3969,Z187,Z187⟩,(R Z1127 u94 94),Z2262,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z514 u27 27),(R Z4041 u27 27),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u30 Z1448 30),Z2401,Z3514⟩,⟨⟨(R u7 Z725 7),Z4133,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1734,(R Z2697 u114 114),Z3742⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z2000 71) 101),(R Z2906 u128 128),Z3884⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3987,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),(R u101 Z2311 101),Z3337⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4060,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3604⟩,⟨⟨Z765,Z4152,Z765,Z765⟩,Z1825,Z2767,Z3778⟩,⟨Z948,Z2056,(R u57 Z3010 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1021 u92 92),(R (R Z2166 u105 105) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z368 71),(R Z4009 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1213,Z2356,Z3430⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4093,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1592,(R u50 Z2560 50),Z3654⟩,⟨Z794,(R u101 Z1891 101),Z2817,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,Z2250,Z3226⟩,⟨⟨(R Z465 u26 26),(R Z4027 u26 26),(R Z465 u26 26),(R Z465 u26 26)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2377,Z3486⟩,⟨⟨(R Z702 u94 94),Z4118,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1657 u92 92) u128 128),Z2678,Z3710⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),Z2869,Z3868⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3973,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1135 7),Z2266,Z3318⟩,⟨⟨Z538,(R Z4046 u27 27),Z538,Z538⟩,Z1487,Z2411,Z3524⟩,⟨⟨(R u71 Z740 71),Z4138,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2722 u49 49),Z3754⟩,⟨Z895,Z2025,(R Z2910 u128 128),Z3896⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2330,Z3353⟩,⟨⟨Z581,Z4065,Z581,Z581⟩,Z1563,Z2462,Z3615⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,(R (R Z1843 u44 44) u52 52),Z2783,Z3784⟩,⟨Z961,(R u57 Z2070 57),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3941 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,Z2188,Z3158⟩,⟨⟨(R u1 Z395 1),(R Z4014 u22 22),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1220,Z2362,Z3436⟩,⟨⟨(R u30 Z668 30),Z4103,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1598,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3663⟩,⟨Z798,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2832,Z3832⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z1112,Z2254,(R Z3232 u64 64)⟩,⟨⟨Z485,(R Z4032 u26 26),Z485,Z485⟩,Z1384,Z2383,Z3500⟩,⟨⟨(R u7 Z707 7),Z4125,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2682,Z3716⟩,⟨(R u65 Z840 65),Z1958,(R Z2882 u52 52),Z3876⟩⟩,⟨⟨⟨Z293,Z3978,Z293,Z293⟩,(R u7 Z1145 7),Z2270,Z3323⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2420,Z3551⟩,⟨⟨(R u71 Z748 71),Z4143,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1788,(R u101 Z2742 101),Z3759⟩,⟨Z918,Z2030,(R u57 Z2922 57),Z3900⟩⟩,⟨⟨⟨Z334,Z3996,Z334,Z334⟩,Z1189,Z2336,Z3384⟩,⟨⟨(R Z595 u92 92),Z4070,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1579 u27 27),Z2470,Z3619⟩,⟨⟨Z775,Z4165,Z775,Z775⟩,Z1866,Z2795,Z3791⟩,⟨Z973,Z2117,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R Z2195 u44 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z440,(R Z4018 u26 26),Z440,Z440⟩,Z1224,Z2368,Z3446⟩,⟨⟨Z680,Z4109,Z680,Z680⟩,(R u30 Z1608 30),(R (R Z2616 u49 49) u52 52),Z3670⟩,⟨Z802,(R u37 Z1910 37),Z2841,Z3858⟩⟩,⟨⟨⟨Z164,Z3964,Z164,Z164⟩,(R Z1123 u94 94),Z2258,(R Z3236 u64 64)⟩,⟨⟨Z493,(R Z4036 u27 27),Z493,Z493⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2389,Z3508⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u50 Z1726 50),Z2692,Z3722⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u7 Z1974 7) 37),Z2886,Z3880⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3982 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3328⟩,⟨⟨(R Z567 u28 28),Z4055,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1516 30),Z2437,Z3599⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,(R Z1814 u97 97),Z2755,Z3763⟩,⟨(R Z943 u27 27),Z2051,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4000 u22 22) u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1201,Z2343,Z3390⟩,⟨⟨Z599,Z4075,Z599,Z599⟩,Z1583,(R Z2484 u128 128),Z3635⟩,⟨Z779,Z1870,(R Z2804 u114 114),Z3810⟩,⟨(R (R Z992 u28 28) u52 52),Z2135,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3933,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1018 u92 92),(R (R Z2143 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z365 71),(R Z4006 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,Z2348,Z3424⟩,⟨⟨Z629,Z4085,Z629,Z629⟩,Z1589,(R u121 (R u113 Z2529 113) 121),Z3651⟩,⟨Z788,(R u37 Z1880 37),Z2811,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1067,(R (R Z2220 u105 105) u123 123),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z453,(R Z4024 u26 26),Z453,Z453⟩,(R u57 Z1253 57),Z2373,Z3475⟩,⟨⟨Z696,Z4114,Z696,Z696⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u113 Z2632 113),Z3696⟩,⟨Z810,(R u101 Z1934 101),Z2859,Z3863⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3970,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1128 u94 94),Z2263,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z519 u27 27),(R Z4042 u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 Z1450 30),Z2404,Z3515⟩,⟨⟨(R u71 Z733 71),Z4135,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1749,Z2700,Z3746⟩,⟨(R (R Z885 u22 22) u26 26),Z2011,(R Z2907 u128 128),Z3885⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3988,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),(R u101 Z2317 101),Z3339⟩,⟨⟨Z574,Z4061,Z574,Z574⟩,Z1556,(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨⟨Z768,Z4158,Z768,Z768⟩,Z1831,(R u50 Z2770 50),Z3780⟩,⟨Z952,Z2057,(R u57 Z3011 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3938,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1022 u92 92),(R (R Z2167 u105 105) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z386,(R Z4010 u22 22),Z386,Z386⟩,Z1215,Z2358,Z3432⟩,⟨⟨Z652,Z4095,Z652,Z652⟩,Z1594,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3656⟩,⟨Z795,(R u101 Z1892 101),Z2821,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3957,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1106,Z2251,Z3229⟩,⟨⟨Z478,(R Z4029 u26 26),Z478,Z478⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2379,Z3491⟩,⟨⟨(R Z703 u94 94),Z4122,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2679,Z3712⟩,⟨(R u1 Z819 1),(R u101 Z1939 101),Z2875,Z3873⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,(R u7 Z1137 7),Z2267,Z3319⟩,⟨⟨(R Z540 u73 73),(R Z4047 u27 27),(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2414,Z3545⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1765,(R u101 Z2729 101),Z3756⟩,⟨Z901,Z2026,(R Z2911 u128 128),Z3897⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,Z2332,Z3359⟩,⟨⟨Z583,Z4067,Z583,Z583⟩,Z1568,Z2463,Z3616⟩,⟨⟨Z772,Z4162,Z772,Z772⟩,(R (R Z1844 u44 44) u52 52),Z2788,Z3786⟩,⟨Z966,(R u57 Z2074 57),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3942 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1044 u5 5) u22 22),(R Z2191 u44 44),Z3166⟩,⟨⟨(R u1 Z398 1),(R Z4015 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,Z2365,Z3437⟩,⟨⟨(R u30 Z671 30),Z4105,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1603,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3665⟩,⟨Z799,(R u37 Z1906 37),Z2834,Z3833⟩⟩,⟨⟨⟨Z159,(R Z3961 u22 22),Z159,Z159⟩,Z1114,Z2255,(R Z3233 u64 64)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4033 u26 26),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1388 u89 89) u92 92),Z2385,Z3501⟩,⟨⟨(R u7 Z710 7),Z4126,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,Z2683,Z3718⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64),Z3877⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3979,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1146 7),Z2271,Z3324⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,(R u30 Z1503 30),Z2430,Z3589⟩,⟨⟨(R u71 Z749 71),Z4144,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1791,(R u113 (R u101 Z2745 101) 113),Z3760⟩,⟨Z921,Z2031,(R u57 Z2924 57),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1191,Z2340,Z3385⟩,⟨⟨(R Z596 u92 92),Z4071,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1580,Z2479,Z3620⟩,⟨⟨Z776,Z4166,Z776,Z776⟩,Z1867,Z2799,Z3792⟩,⟨Z976,Z2122,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3946,Z88,Z88⟩,Z1054,Z2205,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z441,(R Z4019 u26 26),Z441,Z441⟩,Z1225,Z2369,Z3458⟩,⟨⟨Z683,Z4110,Z683,Z683⟩,(R u30 Z1609 30),(R (R Z2618 u49 49) u52 52),Z3689⟩,⟨Z803,(R u37 Z1911 37),Z2843,Z3859⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R Z1124 u94 94),Z2259,Z3237⟩,⟨⟨Z494,(R Z4038 u27 27),Z494,Z494⟩,(R (R Z1392 u92 92) u123 123),Z2392,Z3509⟩,⟨⟨(R u7 Z720 7),Z4130,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u50 Z1728 50),Z2693,Z3724⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R u71 Z1988 71) 101),Z2889,Z3881⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3983,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R u37 Z2291 37),Z3331⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4056,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 (R (R Z1521 u22 22) u26 26) 30),Z2439,Z3601⟩,⟨⟨Z761,Z4149,Z761,Z761⟩,(R Z1817 u97 97),(R u50 Z2758 50),Z3764⟩,⟨Z944,Z2053,(R u57 Z3000 57),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4001 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1202,Z2344,Z3403⟩,⟨⟨(R Z620 u5 5),Z4076,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1584,(R Z2485 u128 128),Z3642⟩,⟨Z780,(R u37 Z1873 37),Z2806,Z3816⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294949 ok2294949)
