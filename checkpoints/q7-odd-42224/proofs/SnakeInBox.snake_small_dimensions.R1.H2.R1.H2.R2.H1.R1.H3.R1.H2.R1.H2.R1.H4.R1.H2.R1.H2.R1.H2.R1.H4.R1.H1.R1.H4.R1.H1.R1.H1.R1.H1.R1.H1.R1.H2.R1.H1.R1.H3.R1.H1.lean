import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2468134 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 4362592305) (lf 141302345474257)) (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (lf 101716705222823) (lf 110514274869385) (lf 7047258185)) (node (node (lf 819742003801809042) (lf 138551351017536) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879653521) (lf 1744981) (lf 2023651)) (node (lf 3468267126628559306774) (lf 8254873627) (lf 68725987057749) (lf 141304291885248))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (lf 15369314469) (lf 1153027620231053472) (lf 15772459235)) (node (node (lf 1812127763) (lf 109962437656616) (lf 1812127763) (lf 1812127763)) (lf 12550758563) (lf 1794253) (lf 8255299691)) (node (node (lf 119309428007049) (lf 139652204838996) (lf 119309428007049) (lf 119309428007049)) (lf 3557072917) (lf 120960776315076) (lf 17114783959)) (node (lf 53328528793625) (lf 8389140533) (lf 139103322218709) (lf 3326217))) (node (node (node (lf 9740205152083120300036) (lf 3244383) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 30239724199971) (lf 112713432342661) (lf 130307497435301)) (node (node (lf 29138736029701) (lf 126455917625396) (lf 29138736029701) (lf 29138736029701)) (lf 96768433094796) (lf 15906480325) (lf 15906726117)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 531458844581478422) (lf 9076798001593970114710) (lf 68727732019293)) (node (lf 106113677910173) (lf 69823350956087) (lf 53332690034775) (lf 3162395))) (node (node (node (lf 10537246853) (lf 3187075) (lf 10537246853) (lf 10537246853)) (lf 26940786663461) (lf 179227241136199) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 109963645616186) (lf 47832447000599) (lf 47832447000599)) (lf 11745452199) (lf 114912656949392) (lf 140203773452463)) (node (lf 121506840682637) (lf 106115288719529) (lf 6376087579) (lf 572024230805094462)) (node (lf 1335331) (lf 140200686117051) (lf 140202699579551) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (lf 55528088969221) (lf 35738289045536) (lf 9445746397716005126304)) (node (node (lf 2951695242168969035784) (lf 116558702215196) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 6789194545579406164104) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 18143619768341) (lf 123158724870216) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 51132995510293) (lf 2023543)) (node (lf 14966595743) (lf 12752216234) (lf 68725987057693) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (lf 12148056197) (lf 46734412161093) (lf 15772442787)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 129205167055019) (lf 1679437) (lf 16040960235)) (node (node (lf 972878684850667656) (lf 1753174) (lf 972878684850667656) (lf 972878684850667656)) (lf 12349513892) (lf 531476438915366982) (lf 16577650871)) (node (lf 53328528777241) (lf 1423205656265441332) (lf 139103322218653) (lf 3244303))) (node (node (node (lf 110511187370117) (lf 3342687) (lf 110511187370117) (lf 110511187370117)) (lf 10847144912193109418018) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 46731190509573) (lf 102266795671606) (lf 46731190509573) (lf 46731190509573)) (lf 129754184581260) (lf 15906480269) (lf 15906676941)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 123709622509769) (lf 141304224653533)) (node (lf 123708011454623) (lf 34638576148511) (lf 53332690001951) (lf 3326235))) (node (node (node (lf 385041) (lf 98966247473176) (lf 385041) (lf 385041)) (lf 57727112241161) (lf 15436792007) (lf 9076870068535266394278)) (node (node (lf 10256632915856673923090) (lf 125356808634426) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040452263) (lf 6107603027) (lf 139654017630382)) (node (lf 120956816408716) (lf 106115288703129) (lf 14832853147) (lf 141304358953151)) (node (lf 6644097059) (lf 140200686117039) (lf 1843297) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (lf 11342749859) (lf 141300197744817) (lf 6913040483)) (node (node (lf 14026940553) (lf 126454307012636) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 128108541542600)) (node (node (lf 13745371906056) (lf 138551887888456) (lf 13745371906056) (lf 13745371906056)) (lf 3959873587) (lf 50583239688212) (lf 974903)) (node (lf 12819095703) (lf 104466155389082) (lf 105181121517887267174711324) (lf 3260675))) (node (node (node (lf 40133852209157) (lf 3277139) (lf 40133852209157) (lf 40133852209157)) (lf 8412526037914533249156) (lf 55530236715013) (lf 55531981545509)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 11879669901) (lf 6241755205) (lf 15772442795)) (node (node (lf 10404368998033204142098) (lf 1835104) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680295) (lf 119311441748167) (lf 8389615707)) (node (lf 35736342700049) (lf 1423205656265392156) (lf 139103053652125) (lf 3178773))) (node (node (node (lf 110512261177481) (lf 3309933) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 1026937276964864197) (lf 61029808365639)) (node (node (lf 83418980732527781374738436) (lf 117659958689846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243499) (lf 53331750395921) (lf 69826438324327)) (node (lf 1946378261) (lf 1107989974287311014) (lf 123709622493337) (lf 16980476124)) (node (lf 106113677893777) (lf 69823216672815) (lf 69825364418591) (lf 3293473))) (node (node (node (lf 1433745) (lf 109961363914776) (lf 1433745) (lf 1433745)) (lf 468400752277372964) (lf 44535120453641) (lf 9076870067985174806694)) (node (node (lf 100615582834835) (lf 139650460008506) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622121) (lf 12470404365078758055954) (lf 974899)) (node (lf 2214846487) (lf 864792845495992472) (lf 999920078253867162) (lf 1153061708849987774)) (node (lf 11476967587) (lf 140200551866551) (lf 53332555735073) (lf 3178813)))) (node (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (lf 15369281699) (lf 141300197630113) (lf 6913024035)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1342130966160039970) (lf 8560262142083443753096) (lf 7449976939)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 990910679573217476) (lf 7986798679)) (node (lf 1318945) (lf 3959857181) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3277149) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613411) (lf 11953940561512800755716) (lf 468429893160960036)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 15906201741) (lf 14027432133) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 1867876) (lf 102815008792731) (lf 102815008792731)) (lf 279253416822489110) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 87045020344130017658339344) (lf 35738356244511) (lf 9298167940976811278492) (lf 3211543))) (node (node (node (lf 1207006482650996740) (lf 3285391) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 819750800968704162) (lf 1630279) (lf 4353900032388126785574)) (node (node (lf 30238247673875) (lf 1490998) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 114912724066449) (lf 1648386740300103726)) (node (lf 3394345040695296950284) (lf 1107989974220062870) (lf 1008925627905540248) (lf 69827243663423)) (node (lf 123705863905425) (lf 96114251527134608588390430) (lf 140202833862871) (lf 3309861))) (node (node (node (lf 1140957193) (lf 138548666662936) (lf 1140957193) (lf 1140957193)) (lf 97318121824421) (lf 468414498119122952) (lf 57731273498665)) (node (node (lf 118209782161559) (lf 123158187999296) (lf 118209782161559) (lf 118209782161559)) (lf 11879702697) (lf 14698602707) (lf 811091)) (node (lf 6375596059) (lf 1531963) (lf 53332555816989) (lf 141304359002305)) (node (lf 15235113123) (lf 140200551833759) (lf 53332488618016) (lf 3309885))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 4362592289) (lf 141302345441441)) (node (node (lf 3288604689) (lf 102265050841116) (lf 3288604689) (lf 3288604689)) (lf 97318121824393) (lf 114912455614601) (lf 7047258153)) (node (node (lf 963857191877664914) (lf 139650862661696) (lf 963857191877664914) (lf 963857191877664914)) (lf 12953460881) (lf 51132995625029) (lf 2023635)) (node (lf 10805829787) (lf 4501284809600976371738) (lf 53332555767837) (lf 141304291655872))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 9445602264933327044768) (lf 15369789603)) (node (node (lf 3422740499) (lf 116559507521576) (lf 3422740499) (lf 3422740499)) (lf 15771984035) (lf 1925325) (lf 7449960491)) (node (node (lf 828750302635278472) (lf 123159664394326) (lf 828750302635278472) (lf 828750302635278472)) (lf 29140413874196) (lf 1761367) (lf 17114783927)) (node (lf 53330676293663) (lf 8389140509) (lf 123709890928797) (lf 3195149))) (node (node (node (lf 84122371432581) (lf 3277151) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 125908377215173) (lf 1062977070778040516)) (node (node (lf 46730922074117) (lf 1474612) (lf 46730922074117) (lf 46730922074117)) (lf 129754184630436) (lf 13758931085) (lf 16980484331)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091751) (lf 123709622509781) (lf 8389615725)) (node (lf 123705863954589) (lf 69823350956079) (lf 69825498701915) (lf 3195163))) (node (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (lf 22542605918217) (lf 127008023060679) (lf 131407143526567)) (node (node (lf 30238650327059) (lf 116560715481146) (lf 30238650327059) (lf 30238650327059)) (lf 12819226795) (lf 123159329734800) (lf 139654017663206)) (node (lf 87971467575436) (lf 106115288719513) (lf 4501428942933745877018) (lf 572024230804963390)) (node (lf 2617548835) (lf 106115691372719) (lf 1008928926708973726) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 106115691389105) (lf 9445746397715736690848)) (node (node (lf 9731940489) (lf 117658213859356) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034123428) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 13745439023113) (lf 125357748158536) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 50583239802948) (lf 1040503)) (node (lf 10671579287) (lf 12752216218) (lf 68725718556749) (lf 3195139))) (node (node (node (lf 882795696314450053) (lf 3244369) (lf 882795696314450053) (lf 882795696314450053)) (lf 15369412773) (lf 55530505183301) (lf 1053968771944571042)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 129205167022243) (lf 5436448837) (lf 15906726115)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482916) (lf 531476438915366934) (lf 1144050110474928310)) (node (lf 35736342732817) (lf 11658900736126495391772) (lf 139103053717709) (lf 3260687))) (node (node (node (lf 110512261111941) (lf 3195235) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 117111747289221) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 105565330604086) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 8707854109071898083468) (lf 16980484301)) (node (lf 981886983952621714) (lf 135802505322647) (lf 123709622509721) (lf 140754468831452)) (node (lf 88521223381137) (lf 69823216705591) (lf 69825498701855) (lf 3178785))) (node (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (lf 26940786647049) (lf 1646665) (lf 8781695141208057757862)) (node (node (lf 10256777031044749778962) (lf 126456320278586) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040583343) (lf 5704933395) (lf 1007735)) (node (lf 120957017759884) (lf 101716973658265) (lf 14967070931) (lf 140203773386943)) (node (lf 3422904355) (lf 140200686117023) (lf 53332690051153) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (lf 99517145063587) (lf 141300197744801) (lf 7181475939)) (node (node (lf 11879587985) (lf 1277980) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 128108541542568)) (node (node (lf 17593863946248) (lf 139651399532616) (lf 17593863946248) (lf 17593863946248)) (lf 3691405347) (lf 121510599237843) (lf 8523800679)) (node (lf 14966579351) (lf 4362559541) (lf 123709890978005) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 3178845) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 102266661453876) (lf 46730922074131) (lf 46730922074131)) (lf 15906250923) (lf 7315497029) (lf 1071986469458690218)) (node (node (lf 10404369013426501156891) (lf 138553498501216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680279) (lf 122610110881943) (lf 8389615675)) (node (lf 53328528744465) (lf 1564735) (lf 9298167940976811344076) (lf 3195157))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (lf 100617059360931) (lf 954875284611965060) (lf 61029808136231)) (node (node (lf 83418980840616371454885892) (lf 123157516910646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468971) (lf 53331750363153) (lf 69826438324271)) (node (lf 2214830101) (lf 1107989974287310998) (lf 119311307448473) (lf 140754468831452)) (node (lf 123705863938193) (lf 69823216672799) (lf 12913153249393756520478) (lf 3326241))) (node (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (lf 468396903785332744) (lf 44535120437257) (lf 1908841)) (node (node (lf 118207768879251) (lf 109964048269376) (lf 118207768879251) (lf 118207768879251)) (lf 35737416572945) (lf 14430150867) (lf 1007715)) (node (lf 4228128799) (lf 833265998702641304) (lf 1810525) (lf 1153061708313116862)) (node (lf 15235063971) (lf 140200551866543) (lf 53332622934096) (lf 3195197)))) (node (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 869299194036617376) (lf 7181459491)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 1342130966965370923) (lf 876621) (lf 8255283307)) (node (node (lf 119307280507017) (lf 126458065109076) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 120960776315090) (lf 7986798647)) (node (lf 18144022470681) (lf 8389091381) (lf 121510733455517) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3342685) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 11953940565911115702276) (lf 486445941139210276)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 11879620749) (lf 14832771277) (lf 1639370194860933196)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 531458844581576742) (lf 9076798002144061571222) (lf 8255266875)) (node (lf 87046200935750735069642768) (lf 69823350956091) (lf 9298154428528259072156) (lf 3227927))) (node (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (lf 1035923583082487970) (lf 56630687899719) (lf 4353927054535982366758)) (node (node (lf 47830433718291) (lf 138550679928886) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 123709085556881) (lf 1648386740300070958)) (node (lf 88521223397517) (lf 106115288719541) (lf 1008925627771322520) (lf 69827243532351)) (node (lf 123708011454617) (lf 106115691405495) (lf 123710025162911) (lf 3162407))) (node (node (node (lf 5435957261) (lf 139648178307096) (lf 5435957261) (lf 5435957261)) (lf 101716168335525) (lf 468418346611163144) (lf 7047274569)) (node (node (lf 118208171532435) (lf 125357211287616) (lf 118208171532435) (lf 118208171532435)) (lf 12953460911) (lf 14430134419) (lf 811059)) (node (lf 4228112407) (lf 4228341811) (lf 68725718605909) (lf 141304358772929)) (node (lf 1017906985415508131) (lf 9371810785588751483038) (lf 141302345490653) (lf 3326269))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 35738356162593) (lf 8302034753247350751392)) (node (node (lf 5436088337) (lf 105563585773596) (lf 5436088337) (lf 5436088337)) (lf 97318121808009) (lf 128106595147913) (lf 57731139051561)) (node (node (lf 963870386419851410) (lf 116561655005256) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751733905) (lf 51132995624981) (lf 1859795)) (node (lf 10805829783) (lf 105015911211163) (lf 68725987057741) (lf 141304157438144))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 1153027619828400288) (lf 15772475619)) (node (node (lf 3025491222364862709779) (lf 117659019165736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15772115115) (lf 1925339) (lf 7181459499)) (node (node (lf 972865490711134344) (lf 125358687682646) (lf 972865490711134344) (lf 972865490711134344)) (lf 12349513892) (lf 47834326425623) (lf 16577781975)) (node (lf 18143888220177) (lf 8389042205) (lf 139103322218701) (lf 3162383))) (node (node (node (lf 92918464454789) (lf 3293535) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 117111478853765) (lf 1062977070778040484)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 129754184630412) (lf 15906611405) (lf 139104127590605)) (node (node (lf 120409073901723) (lf 2064508) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 119311441764553) (lf 8389501021)) (node (lf 106113677910169) (lf 69823350956063) (lf 53332690034719) (lf 3244315))) (node (node (node (lf 13758603405) (lf 85772107743256) (lf 13758603405) (lf 13758603405)) (lf 26940786663433) (lf 14362935495) (lf 131407143297191)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 16040452267) (lf 1728595) (lf 131407344877742)) (node (lf 120957017759898) (lf 101717107875993) (lf 14967087323) (lf 572024230268092478)) (node (lf 6644080675) (lf 106115691372703) (lf 1144037465621479582) (lf 3195179)))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (lf 10773348921001831055364) (lf 106115691389089) (lf 9445746396616225063072)) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 128107668971721) (lf 128108608430249)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 50583239802900) (lf 974951)) (node (lf 12819095707) (lf 104466155389082) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 15369281669) (lf 55531042054213) (lf 1876069)) (node (node (lf 115459056910483) (lf 1376296) (lf 115459056910483) (lf 115459056910483)) (lf 1053944579064422562) (lf 6241787981) (lf 15906726059)) (node (node (lf 972878685320454280) (lf 125359358771296) (lf 972878685320454280) (lf 972878685320454280)) (lf 12349513892) (lf 531472590289027094) (lf 8523849851)) (node (lf 53328528777233) (lf 1423205656265441308) (lf 121510330736797) (lf 3293455))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 125907840311429) (lf 1892455)) (node (node (lf 46732801122309) (lf 109963377180726) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 1712209) (lf 1135037413930598604)) (node (lf 1286173) (lf 135801968320663) (lf 119311441666201) (lf 17181941996)) (node (lf 106113677893785) (lf 69823216705583) (lf 69825364451415) (lf 3244321))) (node (node (node (lf 148437157003280) (lf 102264782405656) (lf 148437157003280) (lf 148437157003280)) (lf 57727649128457) (lf 44535120453701) (lf 9076843046387410583718)) (node (node (lf 10256777044239291965458) (lf 1523770) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8781505959783715651750) (lf 6107619411) (lf 974947)) (node (lf 1302559) (lf 106115288604825) (lf 14967070875) (lf 1153061708850118878)) (node (lf 3615787041520735256611) (lf 105015911309487) (lf 53332690051105) (lf 3309873)))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (lf 125905424130211) (lf 141300197695665) (lf 6778806307)) (node (node (lf 14027071633) (lf 138548935098396) (lf 14027071633) (lf 14027071633)) (lf 32438747488291) (lf 8560262138234951729288) (lf 128108541313192)) (node (node (lf 17593863929864) (lf 117661971955796) (lf 17593863929864) (lf 17593863929864)) (lf 3691405331) (lf 121510330785989) (lf 8523800663)) (node (lf 14966841503) (lf 4362559517) (lf 139103322218715) (lf 3293443))) (node (node (node (lf 22541666230281) (lf 3195229) (lf 22541666230281) (lf 22541666230281)) (lf 25841275035683) (lf 55531042021381) (lf 486445941139456068)) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (lf 11476967565) (lf 5167947789) (lf 1941613)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 30239992635415) (lf 118211661586583) (lf 8523833451)) (node (lf 53330676293657) (lf 35738356244535) (lf 8265136760400524181660) (lf 3277077))) (node (node (node (lf 900803498022609028) (lf 3244399) (lf 900803498022609028) (lf 900803498022609028)) (lf 127005875298467) (lf 1026932878649892996) (lf 4353927054535982596166)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 1513254010118275088) (lf 69826438291503)) (node (lf 6241394717) (lf 1107986675685179542) (lf 123709622395033) (lf 2089087)) (node (lf 123708011454621) (lf 96111964126363120197550110) (lf 12913288357382577635358) (lf 3178789))) (node (node (node (lf 11678236816) (lf 125354526933016) (lf 11678236816) (lf 11678236816)) (lf 468400752277372936) (lf 468418346611163204) (lf 7047274597)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (lf 1369121227842846736) (lf 14698586323) (lf 1007699)) (node (lf 6375612447) (lf 864792845495894168) (lf 53332555817045) (lf 1148553160883421374)) (node (lf 11476983971) (lf 140200551866527) (lf 53332622934048) (lf 3244349)))) (node (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (lf 12148088997) (lf 1153027620231119024) (lf 13060772241828668530722)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 12550791339) (lf 876635) (lf 7315742763)) (node (node (lf 119309428007063) (lf 1736788) (lf 119309428007063) (lf 119309428007063)) (lf 3557187621) (lf 118761551708356) (lf 7986667575)) (node (lf 53328528793629) (lf 8389091357) (lf 139103053766813) (lf 3211529))) (node (node (node (lf 9740061028098951421956) (lf 3162463) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628003282983) (lf 117111747322053) (lf 130307766132933)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 15906250893) (lf 15906513101) (lf 1639378441399517260)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 531458844581576726) (lf 9076770979996205891734) (lf 8255135803)) (node (lf 87046201075363972919820304) (lf 35738356211759) (lf 9298167940976408625308) (lf 3277079))) (node (node (node (lf 9731940485) (lf 3342703) (lf 9731940485) (lf 9731940485)) (lf 1035927981531652258) (lf 179226167279687) (lf 131407277777095)) (node (node (lf 30238650343447) (lf 139650191573046) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 123709085524113) (lf 140203773485287)) (node (lf 121506840682651) (lf 101717107974313) (lf 1794139) (lf 69826438225983)) (node (lf 123708011454609) (lf 106115691405487) (lf 140202833862815) (lf 3211559))) (node (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (lf 92919941079177) (lf 468418346611146760) (lf 7047274537)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 14698569875) (lf 679987)) (node (lf 6375596055) (lf 8254906427) (lf 68725718605853) (lf 141304224555201)) (node (lf 1351717) (lf 9371810785588483047582) (lf 123710025212065) (lf 3162431))))) (node (node (node (node (node (lf 141839281831940) (lf 3178821) (lf 141839281831940) (lf 141839281831940)) (lf 55528894308389) (lf 4362477601) (lf 9445746397716005191840)) (node (node (lf 5436219409) (lf 109961632350236) (lf 5436219409) (lf 5436219409)) (lf 128104984289445) (lf 114912455598217) (lf 7047028777)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (lf 864788446912512144) (lf 46734814781461) (lf 16510632146)) (node (lf 12819112095) (lf 104466155389082) (lf 53332555702301) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 1613893) (lf 15504007331)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 102816082649251) (lf 15705260236) (lf 4501501009324950700074)) (node (node (lf 972878685320454294) (lf 126458199326806) (lf 972878685320454294) (lf 972878685320454294)) (lf 1507509) (lf 52232641372183) (lf 16577781943)) (node (lf 35736342732825) (lf 1423172670513905692) (lf 123709890863261) (lf 3211535))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (lf 10847144907794660253730) (lf 125907571875973) (lf 1044961022799544484)) (node (node (lf 29139004465157) (lf 139650057355316) (lf 29139004465157) (lf 29139004465157)) (lf 129753781928076) (lf 14832738445) (lf 16980484325)) (node (node (lf 120409073868947) (lf 2080894) (lf 120409073868947) (lf 120409073868947)) (lf 135802505339063) (lf 119311441764505) (lf 68727664902236)) (node (lf 123705863954585) (lf 34638576148527) (lf 69825498701911) (lf 3277083))) (node (node (node (lf 253969) (lf 92369177608216) (lf 253969) (lf 253969)) (lf 57727649128487) (lf 15436677319) (lf 9076870068535266394310)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 12819226791) (lf 5839167571) (lf 139654017663150)) (node (lf 990879889489084556) (lf 106115288703145) (lf 14832853203) (lf 572022031244836926)) (node (lf 2886000675) (lf 140200686117047) (lf 1144036915530088606) (lf 3244331)))) (node (node (node (node (lf 10872832132) (lf 3342661) (lf 10872832132) (lf 10872832132)) (lf 10773348927598900822020) (lf 141300197744825) (lf 1859683)) (node (node (lf 11879456905) (lf 125354795368476) (lf 11879456905) (lf 11879456905)) (lf 8560118005452542083208) (lf 128107132035209) (lf 128108474212521)) (node (node (lf 17593863946260) (lf 1638472) (lf 17593863946260) (lf 17593863946260)) (lf 3557187603) (lf 46734747664404) (lf 974935)) (node (lf 14966579355) (lf 12550750362) (lf 105181121531399715726917660) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 3227987) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436549) (lf 46734143692805) (lf 59930162520133)) (node (node (lf 15944596496403) (lf 138549740404776) (lf 15944596496403) (lf 15944596496403)) (lf 11879669925) (lf 7315529805) (lf 16040943787)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 531476438915268630) (lf 8389615723)) (node (lf 53330676293661) (lf 1423205655862738972) (lf 139103053717661) (lf 3326223))) (node (node (node (lf 110511187435657) (lf 3178861) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 125908377182341) (lf 61029942616135)) (node (node (lf 83417800140907063963435012) (lf 116560447045686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 53331750395977) (lf 1957999)) (node (lf 2214830107) (lf 855785096552431766) (lf 123709622493385) (lf 17181941980)) (node (lf 123705863938201) (lf 69823216705567) (lf 69825364451359) (lf 3277089))) (node (node (node (lf 1302673) (lf 105563317338136) (lf 1302673) (lf 1302673)) (lf 216195324652584968) (lf 40136939708425) (lf 9076870068535266164902)) (node (node (lf 87421443301523) (lf 138550948364346) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 5839151123) (lf 974931)) (node (lf 2214846491) (lf 864792845495992488) (lf 14698569883) (lf 1153061708850118846)) (node (lf 11208532131) (lf 105015911309471) (lf 53332689952801) (lf 3326257)))) (node (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (lf 12148056227) (lf 141300197695649) (lf 7181492323)) (node (node (lf 14027202705) (lf 139648446742556) (lf 14027202705) (lf 14027202705)) (lf 58827831861283) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 121510599237829) (lf 8523800631)) (node (lf 8191210140627843104918) (lf 8389140539) (lf 123709890977949) (lf 3326211))) (node (node (node (lf 40133852274697) (lf 3244381) (lf 40133852274697) (lf 40133852274697)) (lf 30239321546787) (lf 11953868503918762827780) (lf 486445941139456036)) (node (node (lf 46731190509587) (lf 109963242962996) (lf 46731190509587) (lf 46731190509587)) (lf 15906201765) (lf 7315628109) (lf 68726792478821)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 53330676293649) (lf 35738356244527) (lf 9298167940976811344028) (lf 3326229))) (node (node (node (lf 900812294115631236) (lf 3260783) (lf 900812294115631236) (lf 900812294115631236)) (lf 127005875364007) (lf 1026937276964839556) (lf 4353927054535982596134)) (node (node (lf 17044108140563) (lf 126456051843126) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 123709085556937) (lf 1648378493627318318)) (node (lf 6241361941) (lf 9076653869361651826838) (lf 1008925627905638600) (lf 69827243663455)) (node (lf 106113677861009) (lf 96114251527134608856825886) (lf 140202833862875) (lf 3227941))) (node (node (node (lf 1187857) (lf 1245208) (lf 1187857) (lf 1187857)) (lf 468400752277356552) (lf 360328107062231048) (lf 57731273498697)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (lf 1369129474381430800) (lf 14295916691) (lf 1007667)) (node (lf 2080595991) (lf 864792845361676440) (lf 68725987057755) (lf 141304359002337)) (node (lf 15235080355) (lf 140200551833775) (lf 53332622835744) (lf 3277117)))) (node (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (lf 11342749829) (lf 1153027620231119008) (lf 15504023779)) (node (node (lf 3422724115) (lf 105564391079976) (lf 3422724115) (lf 3422724115)) (lf 15772016811) (lf 181426532859980) (lf 7449960547)) (node (node (lf 119309428072601) (lf 138552693194836) (lf 119309428072601) (lf 119309428072601)) (lf 3557187605) (lf 120960574963908) (lf 17114783975)) (node (lf 35736342749209) (lf 4362510365) (lf 123709890928845) (lf 3227913))) (node (node (node (lf 9740205143287027277828) (lf 3211615) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56628540153895) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 125356405981236) (lf 46731190542357) (lf 46731190542357)) (lf 15906152589) (lf 14832738501) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 1884262) (lf 120407060603027) (lf 120407060603027)) (lf 531454995955236886) (lf 9076798002144061472918) (lf 2072701)) (node (lf 88521357631641) (lf 35738356211743) (lf 1826911) (lf 3326231))) (node (node (node (lf 10537279629) (lf 3252619) (lf 10537279629) (lf 10537279629)) (lf 1384489) (lf 179227241021511) (lf 131407277777063)) (node (node (lf 47830836387863) (lf 105565599039546) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 123159329734856) (lf 140203773485231)) (node (lf 121506572230797) (lf 101717107974297) (lf 6376104027) (lf 572024230805094494)) (node (lf 8265006124671624773776) (lf 106115691405471) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 3288473609) (lf 98966515908636) (lf 3288473609) (lf 3288473609)) (lf 128104447402149) (lf 128106595147973) (lf 57731273269289)) (node (node (lf 118209782210711) (lf 1572928) (lf 118209782210711) (lf 118209782210711)) (lf 12953460905) (lf 981902380739747986) (lf 549504032302579762)) (node (lf 6375858207) (lf 3959840811) (lf 53332555767885) (lf 141304291885280)) (node (lf 29139809902627) (lf 1581121) (lf 123710025179297) (lf 3211583))))))
set_option maxRecDepth 524288 in
private def p2468134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88e1f082a504460e3417d830314312ca6273850a964f018410f82c694f7057c1c747438e220c243a189d90a22143431986f50e8d1d0e190850714f6142c3a1862f8c5e1bfa283c6f90a0e18e2592c0f30a752c8e07c853a83b707340ed85b696431b3c3b04b1f8ace159429b4a8d8e162a3258ec3e507c601d258dc77b0e42176430584dd16292c6658c86870cf622aa58cc8a10cfa24324e1c30513850fe61fb83f900e92c5e07c812a962b27e43b84b13809a0262588c71111b12c3e37a850a961b139c2964b0b894a16ca2dec04d00e916de2de84a10b6d2c2606a85bf0a752c1e1138644960b0a942534b0384220a841604b01854207ea2e0c4ed0b8214a257fc72d0ec52bf602f81cb02d52bee4308787000d202e42f880a95f303840884af781b204423cfc85f0f3d29ee2c08ad30e8e0c8453d4a6b8e9e1d342b38a6a95eb05940b18567098e16ca4e3c361138d2bce29e853f09f21792578c2ff08392bbe2d7851f0a4213cc2ac4aed8742240a412c825093d2bae119835895d30c2419f4ae78e061462572c54514152b8e2d7851a95c313cc2a2851a95bf16642b84add89a611ea4e4c35506a60b9c4e44adb8e0a19c256cc0c502292b5e029849495ab185c30c895c95a716042864ac7805a2b1a565cacb15a31bd42864acf81ba03644b44acd840e276254fc42d153d2b2e2888747084e1ad43244ac986461bf4286423984721962563c23304e92b16070871d06792b0e22d865895830c0c55fc2fb00e92af60d485f88f4f1e9c0364abb8c22195255cc18f02952ade03282c6956b1354036882710c21e92559c0f301592ac63658a82955f09441a84aad89ce1432555c35b064d2aa61b38324954f08ac1954aa589861922551c0bf15212a8607e835491bb1c4446e481f903e127a54fc6110c692a7607c853c953706d40874a7f814e29fa54cc0cb152f160c5494a958c721be42874a93885a1442548c1a9151f00ec08a4a8d8e1a250a545c68b0c892a26062850e950f045c1444a8584960d42410c4490c911e4e24f879310412a0e03282c8950308ec1e3833a94ff062c0a54a7d8076044253dc6f30c6d29e615282c692f3071c4bc4a7781f20d5253ac61f0e4a118c344866c94e71c6c11f833a94e319e411f827094df08fc33f827294c716645314a6d87b60e2a535c4c50d5a129a534c5690291299e1b4832490031eac42c88008f63024c03a40d1800e03443c388610f6129961168219001d298e27a851e94c3187c22186890c8d297e22484a694bb03d403a4a5b89ea146252cc09305be01d23c4c7891036127a52bc0f908c614f252ac6110c6d294e19e833b01ca0914121896894a3218c3c5446588d21a342324a4f8d521b9c17582e50711293603f807d0811292e34c869f0c6929260c7856d0bc9291e273852a948b11e404084749487072c3b3c1bf00e91d963b386eb0ec9290637886f70ec528fe38b83cb067928f617c8288940f15545034a3b945228e6502807494530a745144a37853a286251ac4430c8528ce3bc874c9463118c2a04a2f827a268a516c6cb094d28ae40e849e94530fb41c44a2787de01d2512c68d11f91a96352838294470fcc1fa807494431ddc50fc5d90e421dc250ec3cb1205286e1c58a19827201d250bc211051128563c1874e94270a841c74a1187660e2a507c3f3128d283609e800e941716bc504c4f30a35281e0e78124940b04e41f7838a93a30f744e84a038b8e1d8a500c18313e30e2c1c7818713e127fe17c807493fb0fc41a949fb849e0fb41a749f987d20fac03a49f7852207bc14949f5849e01d24f9c3a110f127c6171807493df085414749ed8c3e190a4f5c217065527a611589e78d8e19124f2c251051d205e42c881693c7118c392853c93c3003c4efc4f70a391996332877493bb110c32349db84960d524ecc3090645275e1f387230edd275638889d386120cea4d9c9b301d527461ef8074938f093c4e349cf801e2736125834e93970b744e4c18700e9271e1f1834e938b154c48e49c385fa01d24e0c36b064d26fe1f0838a937b155449849bb87c21dc24dcc4f50a3526de382851c936b139c28749b38f721f0e43187c293630bfc47f49af8d8e1d324d6c5830a2126ae3dc87e590c61f924d4c36b06da22d24d3c6110cea18e24d2c1db1261268e27b80ac93431ddc47c499f8aaa076c095499d8aa604a24cdc36906d6227a3f0c8590fc1260e35f898293330f2c3b1499780da127c3d38863103926563a6874f0d8625924c9c5af0e9d2646279853c931f17a41ff87550f0526362c181af0be9262e27b800e8203062c05381009313171c2fa4987843608bc00749858b5e1d424c1c6c5094d260611f865692ff169c2cb84a692fb13cc29b497b89ee146a4bcc1d900e925de03680410f4a21843cd49758e36195c37d833e92e7017c16447af90321e6603687990f5d25c60e281d700e925be2c485f484bb07d412e496d8392077403a496b85920b140f882ac92d3001c036878b10c61e9a3c7c0070f1b1e3c3c6496789f215024b2c59912c716ac25349618b2a1694253495f88662576003849f0f1a217c40f495b870a0b124acc1d3038601d2111c1d50841084e1098223001d255e2ce89558b62129a4a9c0e70b920efc4a8c52b0dfa0cf24a7c5790b8217d24a6c4430a31252e49c8675127d) (ReplayFast.packedGroup 6 0x204230ec84b0c3913c641784f08f5320c4278449f9046127a036c7ad00d91e963d2806c8f2b1ea403640078f2a001a3c8c791000d1e5e3cb800694a71c6452949538e3a254a56fc4f515bd2e5e3618a78972b19d452a4a3f862228fa12ec2e104b92e4e3088656972323ac33d88e0971f1dec2ec8606870f0e941c38892971b1c9423186669717139c070852a95af118c56b4b898f7a1eae3d5806c94a3001c52887b896fb1dec4984b6d8e16251a400c80107a90e1e1c38b52946f2dcc58e4387946e23fc03883db070d28de51b8b528f171e2c0034a37946e23fc038831b16fa106c1b98b6d02d6087c10882b5001e04f41c64b87808a0a225becb7313a128de0388b7d146e2d4a5b0c23f04e528de5b08a36970b22b45c1c68312712e06040827696ff16043a34b7d91fe01c41cd8b7d11d91dfe2f4877e96fb2bf44e84b7b8b022b224e5c09313952de637d863696ef1cb43a34b7581fa0d4a1c3cb5116da05ac03282b5094e05041c34b6d96da2d865b0816a96e7017c0b54787800e08343c388610fa9206e24f881b10c2213c35d46658cca0d625b8c5bf0ec52dbe180807496db0b0c16482a100c22dae0078b69827a0e2a426c0070c3a1e5c402884c96cf003c5abc2a1071128de5ab8afd146e0ad41c44a37946e059a5b0c2b907112d7e03284a696af0b2402f82c905862a0c030829d05420a9403a800f094e04e407784fd01590a8e15181fa96ab1b2436084a68f1b04c4003878d0f892d2e26e8604903b127c36b881d10c6214a5a3c30505fa107c0e0807480e301c455f4b438e5203fc1a94b2d8aca1dc2565c4c5098e0b122ddc68311f501c603885bb159623fa58dc07501ea049a565cacb07362d844764acb87360f6c4764a7b83fa0b0a2ddc8ff00e216ec5a9487b818a2b222ddc73f0a020f6c59c85b3098e16ec17d830300ea070409c816290e3081c49c45bb8e7e14041ed8b3906362d5420d836116aa16cc26384c5058a2a0c0f884bb168e21ec11882c9004216ea29fc6ad0711088e34a864483b70f844a3407183b614fc0388b43157e088c438897f87362382438c14d0ae60e6c4368b2d018a2b2428881fd085a23a43108aca844715cc1118871018a2c6c4bf82a514f62d2c1604223963625fc5b48b670ef6088a5a1c1db00e215cc43780c5074a22141cd897f11be2b24152850d03fa29ec37a8b43058d076e29f890f11fe01c41cd88ed074a076c4494b4f96ae09da3a1c5d10b9a265a0edc74306060bec39f850103b601d44e88b5e8e871cfc28081db133e1cfc28081db16ce1d0c5a74b6992fe0a9453d82c48e871d0c4e84b678ae61ad43a386f50e5a142c216897f0d8224f25b2c5070a152d560e88b468f971f2c03645b78be611b42944071873623b447f873f0a0216dc0388b5506060bec03a81c116c92cee30f87250ce101c647f8b3b0e7e14042db831b00e22d1c0e8805f08362ce40b183730b6604f458184c515062d8e10f800e96772cec47f4b3f8d9e19c259dc73f0a0216dc0ed807116762ce402f85b302c612ec09e85bb0086131400782a1058901c603889d0965f01b40dc87cb8f4a21843e5487b82c60b2409e8a648e87017c4ad81628a7f23fc3a1853f157e21ec5a98b1b86060bec03a89d102720e34152897e90f7075418d8b1b06e6109420d877b16a607544e8805f0ae6058c1c2895b05821ad40fe874715921cb4062887a9637140439f8b530b2e075458d89d116c12c6e26e80510b75267e3bd8b2e8a7f1cfc28081db0a7e2cdc58d88dc8a7f2afc5a9853f05fe0bec181814d133e1cfc28081db16c9267e2aa873f0a02076c1d984110816274403a89f911b206540c8860b133e120c247830907362cb459f88f106761894396876104661b3c335453f8a7e2afe1d288928a7f2d4c55f8b608a7314e4381853e96c325fc5a8c2a507112d3e2b9894712fe1cb41528747071a1ad40af82c4969b1c94231853e957f0e6c39f8501157e27444764abf8aaa076c26e804f0b761594305840f02591d0e47f8b510e7e14042db8b55169a1d0c0e08abf16aa2d345aa839b0e7e14045a388ec8e872d545a6839b0e7e14042db874305f62d825a4c789100d1d0e5aa8b4d0ae60e6c39f85010636106c1b98b49167619cc3478742969b1cfc28085b706360744181805f169a2d3a5aacb5500e31cfc28085b700e20744181805f02c615a42d984a3098a256c4b54b5b81aa2d5e016812496a31cfc28088ff03b62d5c5a88b5b05f62d8a5b2cb5f00e92d8e1cd873f0a0216dc5b0c07511da2d7e09c838d0562058a5aec3d71003200403647ab90b21eaa5adc73f0a0223fc5ab8b5103b62cec5a94b598a4e19625abcb5116ab27445a9c39b11d92d4639f85010b6e076c181804f00be2d3e04c84bb0b6615a40b14b4d83a201441b9841a969707f45644b498e7e14042b9839b168e21b446480c513b2143428881fd0dea109c3a386b50c66192c4744b478b6e2cec0ae81c1168b01d414e838c96871ad43a348dd8e16237259dcb3916762d0626285b2967f0e6c464889d11d62cf61848a728e87239c464874311d12cee2db8b390b66131c0b18a37946e0b1259cc56907152cde387871111a12cd647388f10b8e2392599c05f02c516ee04c84c700be16ea598c3b308412cbe1f08420965b25fc4414b1b8a922c6a595c36d0849)) (q (ReplayFast.packedGroup 6 0xb5c13a4c27840231ec6134c7f80c2003a63ec3c90679035e05980d7021d31ee18c878e84db2474136874e98f300d40d28114971f15245c74c778e1e291a136c26d11d931d61e983d10f4d31ce1008636836300d40d8811484db09b443b4c719872143441ccc55107130b6138801504e909b6616826d017e0cac4498c6f82d631b615f875098d708ac4964c69859e1d82633c03b04e531962ba85f498c7186432c43b18b8a17d2136cc2d076209b45eb8c5e84db09b462f4c618ef21df449a49a19342240a62fc947177f1ddc49843b7895a12ac288426d977e1bb4377850f18aa0edc62381a118ba09b21dcc6c7127109b61dc81a108122a3c08a819f04d609b42fb875109aa1ad44158637101610e21dbcbbf0dde31543878c17076e311a62ec02f02290ede0da8a8f076e1e943d58827108613542ea85f6977f305c5df81a1151e043c08a817b02fa035c0bb802f0bee17d42bf84d5105620a43c7882f18b70c5c39d82970705316600387f88d4b1a9437f4c57904a1e243cb880710bf0c5c42f8438977f311c0da8bbf076f0bc41db8408977f06d408a802f151e2a6c0da8c170f4a1e9c3d58795100e209c42187bd177e315462b873b105d2efe37e84e709d603b41da8bbe98af305c2878c55105e135421c85f70c26175437f80db062e1e3a620c43913692f062598510931f00bc00e827687631c2c39c8c3f07620eec3b18761187a0e5461c898f10661b543698bc10ba620fc3e1882f18aa1bf42758c4098ab1434258850e9783139c4da850d096220e63c988390b1d20ce61c87a50f5620cc42185d309ce26d428684b10b1d0ec61d88bd71781313e3c587dc97d31f7441f8c4b04910ec61d88bc191fe1f063be893087631c2c61f8739182e0ec4547810f022a00bc5e087c1079a1d845fb82d30da6313c1c186fd062e0c64286879717d1313e60b80a101da1ee43e1882f026215fc4d684ab0bf11f0639c87a7189e1e5440a87ab0f7a305c3e080ed09ce171c29486ff0ebe194422f47c18f4e00142758c310a1e1bfc2198613105d0ec63858c17187e1ce418d81a918aa0f343b187610bda1b5428686fd09d62f2c09887c10fe20ec262ac70b187e1e943f881a906360ec2629c3cb14e62f2a628caab11b1313e18b83190f1531360aa850c98971ce41e58ac50ec630e42e94bf18e4a1a245f84c4985de09c2623c8ff188b1de44a34c43918e1de445a4c4182622f2a61fc739185e0f3c0874c3d85e606c4204419f833e05f40874c3b8726230a61cc4e90abe143261bc755186b17a43c14c338b8e03b2616cc2d1185294627384eb14a203b21e7c73902fa0f3a618c7a50f4e201c3c584eb0a1a143c2588438985f05cc0ba87628f971f2c0de4c2d818a0c2c1918207184530a618b8c2898571ce42e583ce9853080430a85070dfd309e10082090f1613ac612c6ff0c62143a611cc0512712cfe1198b3e98430eec3b14c1f84c218e260ec4d50bed306e1d9841a983303540874c1789d215d42864c1586aa103c1ac43cf879e1d8a609c43f0d12190a608c6bf0ea1303e5a48436981b109420f83e51581302e1198c0981aa0d62603c4590d9e199a602c6c70ea1300e2e580ec98030f0c1e2879497ff13543c4882697fb1ce41dd8a0297f71aa43724bf9817e160c2864bf78e72280a5fac22b06492fce50188d097e3118c30f8a750cce0ba437382590d5207bc3224bef817203344ae42df85be1b925f6c42d0c712fae2ba8be98afe20925f3c4d3099e2f62501c71514052f963ca881508bd2f8e38d823f0cf2184432c4be18d0a10b454a4bdf8bda14425eec06d0f561fa43e3829917b704c41c14bd98b86172c4cb4bd7806a2f560d9811497a700bc13940a589d603640524bd189d614325e7c6cb179b1b0c2534bcb8e721d841c182d30d462f26036885b0dad2f1e00387e9053126ce05089b302612f163828536978707f41954bc187961c5c1888a3f177f0cec5ddc23b17752ef65628805076616fc3b84bbb846e2b3a5dcc42f0a211ebe3d78460976f1c5c19d4bb58e3e1b743334bb3925a1a0c4534bb18316029c0824baf80be0b02424c79910912eb636e86250d6527fe18089fe975703c4077812313f616f25d4c3db06c62e9c20d82fb158203d45d24ba785fe0db420d4ba5869e0d4c39383890542096a5d1cb51094d2e8629c853b0e4a119a5cfc6210e0d2e760a08a6c97370c34187878e828b05145364b99898a130428f4b8b82720fbc1c64a2b87e20e22431c0450131216617d830310b1218630986fe8f53170c2e388250f261ea43cb885f8c2a1bfa077c4f701de050c056485993a201d409c838c90af04b409185470209212e43e8207111d211e184833c8cd719ac380866e908b051c007483d95f61e3c3ea881f0d720832402c71d17151e5e40287968ff720143fd47ef900a1fba3e9c8050fa51f2640287c88f7f20143df47b7900a1eda3d0c8050f41127e423849e80db211c0364007908e001a406c84710191f4642387d0906b211c422479190b21e42418c85910ad13c642f84f08fbf217c3ef47d790be1f5a3ddc85f0f75205642f88148c3b218c30e482f90c628aa3c5c8630f15208e43188349013218c40447f390c61fca3d9c8630f651e8e43187a28f4b21843d247fd90c21ff23edc8610fb51f0643087c09023218441e47ad90c2) (ReplayFast.packedGroup 6 0x323a5f7c5750afe2fba670c02908a5337e3cb880e99bb171c2f94cdb836a102266cc1d1060a1092614c45b1851335e30f866c99ab03542df8ba099a7129c2278a6299a316642534ccf8aa61472666c33f06761e440bd87bd01d5332e1d083971165332637784e709d61964663c78b10261172662c20b06452d9e5b48b6699871ce44774cc186120f0419e4cbf843a0c92659c45d1947205440f4c97821e2c242fa4c8d805e02ec08a4c858dee1d8252ec363163a0d441a9825714b931f615581fa81b7037c06d896898970c4c18a878a987f03841a04c298cfe30a437d8a7298531c6c11f8658984f1d1c39787311049309611f8274980f1c542e3875e97b71c542948c070ebd2e3e1748258950310b4342898f8c6a1be4285483f81fa13ec4f1480d8d3e1bfa3edc58109ce1c542e38ad30a5604242fa43c787920f1c3ca41bd837a23b227ec4fd0e0d06f664b8cab037a1a0c63547339272243c399893e8f97187c49f47338456326235dc30312e51a9e275850e837b23b464b8cab037a21da352c17102fa17d2317c7e510a61b5a281c02f022106f648e8c970d76328c0de8c6a86330b2c6524295863208d627586fe837b0e740de87330d6e1ae411a80b301860a5431742bb85ae0b3c13842958d721adc39985810af6142406180b3105e207c40982bb18521e3a11ac1bd0d721adc281850d09d21bbc14a881f046a265c61f87ca8a071d140de42bb8e1e1c3415d8461191a32845c74249845619220dec7330e8e0e742c0857b0b1609240de80b3018632fc63543d9859e20720dec31b07b206f40348067006a20bc24f8793022204543dc87e90fb21f1c0418c8504ee09d414c820f0002263c098850f136a1bf40768337070506f61ff81bd184e1f2c66183111502265a1eccc7319620f642818035103e04543c78083063213ac61282768a0732c41ec83ff037a1f2c6618c7d132d0f6637686ef0e161c446598cc4849309242848c6b06ff184c31a424986360dfc353806900ce01dc01a8111022a02140418275184e0f64124831118960cdc06c883f17b61d82124c27504ee3214352847d0a06263c10787d50fb62bec12483190fc3185c37f46a58d4a00044c7850f136a1be407687bd102e1f8422e82490da21952352c20f14a21f64287880d08710f666138275046609dc64283ff06360f644c789b508fa330c11f89470d4a1ff6487892914ea24fa352c92d124a27e450f43d9841e1f543fe8afb063213ac06c80a107b21a92613c70b19822c42353c3ff184e330458887cb0d4e330c649c311150131f618883c7191d1f2e66186db8622037463e46a799820ffc3e58799022a2a3c40c880f10ba00bc21c8cc3171e30c44da82370c360a5c22e86590db61a9a1bfc3ff18e6184c31a8503085a33143858c27192600d408a808306fe09d2662ccc1171e1bfc1888cc391b233066468946997f31cc4ae4cbd8df2196214ac0350a220454319808304ed08d614a80b301861e3c18b82010c2a08d214ac50d0a2232c437e86f909d618cc3c78235846a0a540f64cbb903e18543c74ca39946325a65cc4590a8132de19b82748d771aec4764cb580c205aa659c42d14fa2a3c287817114a11aee35d88769923324420d4cb1886a082454a4caf86221f4a656c0ff00e91aee64b86bb19570e6c4614ca98f4e01b43c587ed05ee3212653c397073622d235dcc970d76247264dc31114e51aee35d8ca297d30f2c3b047d387960e0a35dc73317d20e743a28c9b0d76030c05987d318d532960368c9d8fda0bda428c49f10a11f4e3a2839d0e661ae431742bb8e16237444b82bb02d518be449816b05762364388831118521e3c40f84e90c5e142a35dc50d0a221bf437784e909d612cc64e8bd7104a127c3e488510d761f4c21a8c2b0f2e265c09883cd052a0e0a64dcbe90d6e31ae553893897d31ccc3a3839d0b0215ec2c58be9193a02cc0618c6b0ef6224c4a3882502d61c2c3cb82bb062e326c46c4c6b903e1e3c6398c6b06553276498877b128e20bc3858c3f107e2aac64e88d897d32fa428289310ef6224c4a3816b02ca1c2c15d812f11b20c441e586a497d30ffc498877b128e1c2c61f8c27192600d408a81110106321413a8aab11b20c441e580d9047e1d845f48bdb8d461f0c5ed4ca3872e23fa629c08302291f76274850a8fa7305c5568bd7152620bc414883f09aa17e42f981a10ba906f6417883f104a1f4c61f870b132e06f41e68a8f021e04543b1802f0ba6139c4da80db18ad0dfe3098c890c6a140c37f831106320dfc3c586a70fba1b441244c27987e1c2c6498c53184d324e1e686d38da61d82613c7cb0f4e1e54547810f022a20243dd802f184e30c421c80051925309e3098c270c6d0aee02f835b163a0aea650c03b08f10aee19682bb0835327e0858272971f1c4459b88dd11a62e3c4664c9d8622312a64dc23707960cea639c61518e5326630f86890c89325e13688ac992b13e43834a318e4a28c2649c9b501d932464b98b1c98a70c441e5833b047608dc39c8763187228fc06c8c53159e1e9c3d5802f0f86210c08a81310352312a647c33b17760cf2646c3e706b6107a645c6230c913226017820904ed1cf637a873b0e7a31544124c8780c200aa642c27703c609d2136c26d128930fe3858c3e990718e414b84330d7932060d4810e98f7))) (q (q (ReplayFast.packedGroup 6 0x2e0c7158e0113a2074471a8e309c6f02744b44e358ae605aa719c2a113d621647168e1b128938be5098e171c3a22b44f58e0b0542389c11981ef05820bbc46189390d06081c1384e1f8742232a70ece1f16ad385e1268b0096df27fc5814a1394262d5a52ac1fd0c6d284e70f8a131c160a847138b6f058a0b0435a81fd14a92dbe5b782a11c3e386c4e588590f0a168c0b54a139c3e2c0c18082dd1c3a284a5b7ce1f1426063470b8b6f1605385e4f58e1f1c160a847138e1710e322b443888c29c2f27ac70f89931c160a847138a550d6a0b1442c8e2e94ab385c49c8a55127d38c63a386f30e5a18dc49e4e2f928a38b64618e2b874223fa714c5a30c09389e10c8b55058d208610c86c9104138963968a029c4338842044e2386122b12710c1b513e621a270fc2a11c16019402f84a713a2288c314838f031a28ec1fe8d6b05d60afc3594e1d831a01d270dce0b0b5e38665e7875097e72fcc4694e1385ba384a70bc8ad1272385633c893e9c2721641fe4e1192721a144874e0f8e9a13143a74e0d80722b725dbc3cb176d2c2e2518b0a9c1705045094e0996f20c8a703c0c50a1938160618cb09c0702cc5e84e0187c20e221eec3dd071937fe2d4874e9703021c5c04dfd8b0214426fdc061059137e63b182d90ebd37de0d98df5806a044a6f9c06d10b537c60fe82ba9bdf0a741604ded82820e2a6f5c1d100b605aa6f4c09d02252c9627d8b249bcf02740764de58f561ef40764de3927a0f0446a4de18076044a6efc20503fe1e3a6eec36306a5376e2ec854b0c0d376610b8d0c9bab29045394b018c4e08445804d2f847e1c6c01d8d2f1ba9375e184871b047e0cfa660c7171981375611f871b007629cc1a08a6f04ea0c4c10482f305e22b3a6e9c14102d137460ca85e49b7b05042b84db5806e2b7252bc72914ad029605980a498fb18a463e4ab589562ad2664c6f919912dc63778b709b571c546d549518e3a2542675c71d19d534f638d8d3c987f1c7461f4bab86ca2eaa6c9c2271b25062e1b0818a970f0d846de4a578a9a295a53ac68914e9029618a80a4953f0c045c346778cee2a7a6cdc7231b352a763948a9c9827187c6094ab389f62aca500c06f14012a863948aa098c31ca46da49a198c226825dac6251769373e38082e305d61aca506c16b02ca01845064dcd83ea096a6e5c0d51b9306640934dc7854a0e3a6e2c4430a3913860708c80897312e427042af80ba00240148021055e0adc1c58099099605740a44d97832a15ac2f24d938d1e111c6cb8d930c9535f61828d7c9b871b1c1644dc187b60d425c3c21f170d36fe3948d789967171c2e18cb29b7b2d1c66c8b1c99af1a2c66b4dbb8d7e1d326dcc24f07da0d425a3cb47083936de22a851e9b6b13ec07e85409b67134c0db85f89b63134c2fb4daf827a05a2561c6770c222b0a6d6c4d308f910ae215843112b936ae2e38a030dea14a20c8c35503220d426d4ca490a81369e396875e9b4b109420e83e91a89368e2d68da18b36129a6cfc4270c69367628e851b097e11526cdc24f07ee0d426ccc301008a087c1494cbd997a14b26cbc04b088e124a6bcc0a71af1062e1ed835306a2093c6c5830500ea062c5364d958e260f0c36a87609b2712f42714d918ae61d3a6c7c82709a93636367866a9b17351420d4d898fde20926c3c463092936162b081349b070f6c20e4d818e2e31d43d38d7f8b961d8a6bec051052535ee0da8a8e9af3062c0814d778aa614826bac5d70ee135ce005825a8463002400682309ae3032c05e887296df0b745b74d6f874a0e7c480465588b61c542e386550de61d7a6b6c70b07821d8a0c1c1830f6119be392868d08c619ba5b8c4e50dea2dc42b84d6b85c60b9c0fd4d698d8e28ca64ac72119292a962648aa49acf0da41934d6581962ab26b1cad10e8d3586103830f01620c8a2bcc5790b8617d265dc61319750d5e1b6830505fa2c7403a80f506ad2676078899c9abf03e43948547132135762b987529ab7054c0ab85f89ab315e42e185f294bb1c9c52e4d578966355657d8807086d27961b289e49aa70d9407a812a9aa304b40c281289a9f18e431b84b3086d353616685f90bea021c0bf87949a97011c0074d4984061e3a6a3c2070c7535160e081d100e929d630f8a75171e2e32595c1cd1655348e1f38723083e10746918a589a8706640874d41810201f42fb4d3f997a14a269eca73047e1bec32b4d3b88b614ba4b4c23b046e25a268cc5731a3134e62c085f49a6f1bf42964d358d6e08044ae4d33822234c605980c30f1532de65b81129a5f0efc1de827304ea082410082f3159e1e9c696cc4b067d34ae1e0871713a534a62bb881e9a4f06640914d258ae6146a691c1890ee1348668786349a3f2e6c37f4d1d8786346e1e289969a33109c28f42ad85821ab41564d17835225ba68ac4cf132d344e04e80e89a231eec0744d0f8de61d1a686c229001d342e382870115393426393825506b1341e21688e89a0b12fc22b4d038a722bcc0ca8b4299c333843214cf98e6a33e2680c20711d133fe273852899fb290419d4cfb84ea00b409540a3814603a267cc737132d33de06a853899eb00b4177828899e718943834cf18b32146a677c7370ebd33b6222851c99d7038456286fd0a5533a605e8a9099cf1bd45014ce588b214ba671c6fd0dde) (ReplayFast.packedGroup 6 0x3b244a68eca9d931de4764892f1246234c1f389d70ee21b742ef84a69d97243c67488929d9316ac362874a9d8f1b744eb494d8e1e1c3449f861f0d1228d4494898309e616644a64ec5928a3b0e3bc89929d7311140074aef91fe0e845778b6d0e1e24a475c871111b2287c760c3f11d7f0e4c4764ebb8b421d3a75cc77712892bbe49888ff115a3a3c0da8aef16da3ae475d4ebd8e1a246c49b80c51d3d3aee1c98b6d0e222bbc083831b06ee24740628e9f11aa23a41f88a2918322e9275cc7110dde0e7c1c98c050ae6381c75bc8cf1112238c759c3f10b6216745d14aef915a23fc577893116da041c18d8377036a3acc388870907420e4c70f891111de00ec1f883531d6b03540894eb396da1c4438785011ade3a141d083931c3e24ac477854514260fc45b48b51001e368c758c4450a412bbe57788ac9d5f0e4c44e4aef95de3a96386893e95df24c47528ead11fe041c18d86ed1706243c6bd80bd127221c44498aef0c713ab630f870f0e1224a427987069d571a1c4874ea5915a3a8427985450e1a3a9475489370a363a7c2d780bd11213aa62a284f31b893a965b68ea10a8a13cc384846312fa177c7524ea7817a0c8a752c7090a3616ac751ccf3094d3a8638789289d3f1bc410383229a47348c4eb4935926a16a444b4e9d82f6044a74dc4271d293a661808a3a9d2f08cc1d9834e9d2b15cc2904e9391b21c6c49f4e918bf2157c2ea4e8f863612f625e89449b0f25041d088fc8097012c2208d869c3f387c46d4e8d8b3a2f32745c16302d615a40a54e89949214ea743c4f30a39112e22585209d0b35bc44a83a111092bb657689489d072ce42534e81854a259273fc0c5153539f610f828d00461482577c42715dd39ee4e1841101fe0d3a73ccdf7022606846544e77882e104c1a9494d8a8a253273ac4f91b792a960138aa508a539ce22c84789ce312942cc8da29cdf0ee44a24e6d8f061d4a735c8db119e16bc4404e6988861482733c5f5095a17da732c7bb01d9368e48f8da31129353e3768d4e9c6713ec7194e63885a2a22730c1cd174d397e05880c10f2d397617f83869cb7116c2944e5980c205a272bc0270a3d034e3c887b501a539564b4833e9ca7055c0a985f4803f058c00f80569b7f0d446df834e9ca30d8c727c1cd083539362e38a469c97081c7044c4d82a63132724c5c71319391e30a81ec84b307d412c4e4581aa14ba721c35f065139061af83269c7f081c43d4e3d807e1e7c3ca4bc5978a19c2719c13d16d20d140564e2d836e1e6231fc51f0a3618fc014848908a9389e15a838e9c3b08fc19c4dfb843e37ea554c21d1551338e3c58c7519c5384e29286589c170e2c207832699b310b431d4c2784b60d625dbc20704e52e2e04e833e96f70c5406c833e96df0c445db4b038b3a129a4a1ccd913a22d1a490c1911b7201d23c0c8bf0d062262183c3411c562dec70b8627054238740fd88c3042e0b0416384c5060e024c0b5434186820ecc5ab46e99232031443a44bd8742230a1a0ce1d05421ba45c58a2b03f6128c047873f1426382c71386e3124238b410b82c1058e0bbc35a84c5097a1e0447f8939123a24fc4a387130e5a2dfc498834103321022490c3db12411ba60fd84a30542387437488591c022b2c371892113a207440b549218542387442c82c103de07ec56582ed122735140b546e983f60a8470e86e9122624844e5894304222dbc16381391c65250e37488ac92432c0c45649138dd20a8470e838d0272244a374c9210dd22d5a490c08f0542387416082171c591ba60fd82a11c3a272c37482c7098a05aa374c2ef1c160a8470e8e2703fa309a0fdce0b0542387471384a716ae18a40fd82c7058a1acc0fe82ef05ba24844a186e91456309e49f88d914e224e24a1c1fb05420e3c09c8e3b1c252486150838f02723874489cb6f1159179e37b833a83f738f470584a71c3a0a841c7813916de18a471388ad0bce2e0c4898217058207ec177823304e1244e71588c28bcf382c5ab82a11c3a07f42538629071e04e45b781fb1c4e21c42f383430659179e1508e1d1c16129c314838f02722dbc1ff81fd060e01dc0fd823316ae0b047138871011e1ad450989cb05de22b448e893907fe05ac196857306ea041c5c18c268683182430685bf0bce2bfc2a48921128619dc489433986821bc419c4c279a1e09d46168635150210cc01f87a1184d0c1e16081fb05b60c1a71ecb7b11fd38ee71d8e2b96f638ac0474e3b8542189c12a81fb042e230a5bdc2a11c3a284c04788590582085c5bd83ff02d6247403888c29c73228c341891896f70a8442c8e1d0582085c0fe8a13011e07540e6891d118624c443b80c516f5384e1508e1d058a382c2538b57175a384a719c4c502cd38c627380e10a5938be37d86ed06752c26584876283c302e43c5408f9c16023c5e78944811f38cc4a282a11c3a0b1442c82c70422085c0f981fd1426382c71381e107120ecc4e582dd115a230c48e83071706023c7188a2b128e1c2c71784a70d2e1acc36787610dee1bcc39b83230c6e18e406680b909662572718c8c311b20dbc38889d9018a38c443b4e339c160a8470e8e27127138c609180d5108d38be2d8816a9427386c4a28e0b054238747138a131c2e22b44f58e3316ae189c71781fb03fa0b1435a8e309c6b12c440e4e319186)) (q (ReplayFast.packedGroup 6 0x3c5d1805b08821b2c26c85b109953ade46e8b6d0e223adc1d0839f1c3e3a1402583f116a23b666d1818a9d9b15cc2fa4eb78e7e3a845b68711073e0e4c75b8ecd119d3ade46e839f16da0e4c449871114163adc0c58ea49daf0fc44aacb510716062c0a089549d2723fc3888e9311b13b561cf83931c3e220446486c7180a2eb44ab4e9391ba3a8407c8b6d1d263b2e0258e8507e22d9c763ca3b1d67010c74cc1cb02493a4e1c9839f074218b45b68e6f1d1b1d444498eb311d939f61b28251069d39ee227851c9cf31ebc23d435784a20d5a714c4bf0b65385e227822d0c9114ce10385329b33011c64349e78442279a2dec127025a03dc2de4d8d839601d26a7c6ef0dda143c1908638975b0a945d64d439d1a21f2691ce8d111d341e2d7852093df092c4f74cd7844e016c0154b37973e297a546c91d1272287e299890e942f013c4be49f3809e01d24bec1cb025925362f1877491bb011443b4671808e04a2299c6ed0a6514d611984591b1914ce3428bec88cb27cc43743f9839628ea0c5cafd14750116384818b008a1c343888b6d0ef611944b188d70bb20fe2232c7110e1225340228b6d03161dec23285d907f22362232c709166e09441f3836106a10fe61f38770851b19c4232866881ff1b743128670808b01147498045151a258c0c5870d11fa361c1c9877711d60fc450f4045808a03fc3888e1e81ff011446e818b0eee1c44465839f1bfe2202022c18b129a1c2c08387090a6a2bb4763804b07e20112025c31b0096329c1d088de80972ed448040459d0a012c33785d906361dd436e86e112b2011465383a1070e3a6446f40459d0a24041c988ef16ce28ec1c58061008a0c040a085330131012e2ec854312fa13cc0258251174203f407f828d0eea0fdc1fc834512b20c0454f8e29001e024450b428d8b461b8432e807512b20c047148e7d0122003c108828c8a6b062c4a6870b020e14d43bb8ec7143e0fc449a8c098eee37fa49accd711e30e7c1c988828a6b17a4481839f0726225c49a88f11c2e28ec0e9830100be059c0a0813d001e087c4318b970a67136c253418b929a1c245b6870d0e2214d429988d706c230244a08d4f0736062c4754c098ef2348a588c581128914ce2998709129a2db43878535162209441f383611b820d3c06a8d230ef23a9c062876b1cf6350c20d476b9cf224aa29ac9310e221c345b6894d0a6a23f446b8d8707420e7c1c9889111d6023c1f88b5116d20e2c0078a3b0282087c1808ab1094d14d6388894d0a6a387c128876a976b0e4c477476b8a6619bc06287111c3e2db437787090ed62b4c480476b818a06d41d08393181223ba337c8f50742247a29ac7110a662db44a6810706361bbc7638d070a6a0dc446588cf073e0e4c44088c91c2e288c33788cd0ed61a2c73188d48ed7017c6cc800f027a0e3c15289571b5d19be511805f1c2e1a342318bb51b32255c6d7800e8a6b14cc5b68d0707e23a944a681071d8e14d45b6894d04a21c2434684630cde19b43b587051d961502752c8f50726238a683c71111b22db44a685331daa3a9266bc8df0732221229ac107129a2db476388ff018a25341288b6d0dde1c240da83930a6a043c06a8ecf1512341c4704535929a09445b687090c3e335c4768ecf0a6a1c1a76ac94d04a21c241ac8ecb95de23fa763c70f1d9623da752c8f5073e0e4c44488e31456385c5b4838b001e050451d821f160a0c0436589728a6714cc7524dbd8d7e19224b1c70d0e1e249a299c7111b7a14cc46c894d0e1209441b08dc116a514ce38888d90e1225345b68dbd1d4225141b0825107ce0d3c27987791d8e1dc42ef853312c6146a6dec8ff074236f2025c25109e6151441f84630d1a14dc3368bb50bbe189c007804b094d36f66de88fe9da7187c3834ecb8e1e1c343848b37124e09447654ed18b5e224a70dc9390d02243a6decea109e61c443868b6d0e120e7c1c98ecd1b7a250444888eb0b5e386c1f88707180a2d443154dbd96da3a84388839f07263b34279894d0e1209444a2889311da16bc5058ecf0ea214cc6de8bce9d9b13cc28088db1192220473587510d961b0c76684a69d9f0fc41ac4c0987e23024087443d887a129a765c39311ca0fc4765838a9d9b177c6de4ecb9af20d6275ec59d0e9d2bbe06a8e7e93af13ec383494d915a2bbc5b6894d07ce2c424a6caef129a2db43bd8a1f1d41253675e8abf16da1c44387870d15de1c244a6892f1246234c49983e70ef2275c3b886dd0bbe383c253494d9d7a25343778ec997f2224a75ec931129a3af406286ef15a53af64a68ec91d96140475e4ecb928a3b245b68aef0ef2253406287110e1e1bbc3848e9f124a23541f389d70ee21b742ef8e070ae628b43a94ec996da2bbc4a2877914661d3c70786bf16053a9e48f839b11c5353e6a789409cf30e6c472494d929a24726a7c3a511212536498870d127e25347538b6d0e223a846a788d915de0ffc18d870907ce384449c8871121e3a7c01d80c1016209dc13982330596302473c4d4f89e60c6c376870908d6151423189e312fa2e0c49c887101aa16fc74f80c11bee353c31b88090d721d144148ead89aa17ca753c70d1d5a24fa4a6cb6d129a3a9c4a24ec5817a2a444874ea795de3b0c18d86f110e23a9c449494d96da2bbc76289450e221c3c3868aef0e12) (ReplayFast.packedGroup 6 0x29244b3814896033c341f783ed00ea0174580802b1daa114436584bf0ea12c060fe822d1e1e0e7c45c88b7160222fa787c87f1112221c376888e889b007c2a6846711ba048408f8547089a3c3a788c59d02c93c3e08f872918fe2db4745835900e6096a5b6ce8b031a058a226c46711ba1ca45028f0d07da3c3c007822388ce01d45b6805b02c600ac5248141089a150425387050d7e088a787cf09001d3c361ac83891e170b8412d4f09804a058c0b581410b62129c3618ec69e0f171c63b4e4d9256393448f401f9c82007a6b2c8a517fa2272580c5831db5279606a8c7692431d843b2872d0b8e24aa0c8c5831ac9007e47f801f0322230c1b282510e4e24d41aa8b0113ca24820c8c19111853c162e38c771e0703541aa4f01813a034277fc2510e4e280c1d983509a97352c09149e581e22a7c0074191803e3bfc0c88eff13ca2f8474749e586ca09443938ea50aae2c041aa80530d1a03c45b189e483230d9412887270a02155c029868d05220be4180819100e93bfe1b282510e4e29da770c1ad1b61376e76a88fa893b20ec42e8591093a1b5a00fc8ff003e24c25e4c7351791007e326832f020e007c235854d0aa6376c46388bb1172171c2738efd18ee117c4098819102a1efc0518ee11c9317d47338575105d028e39a8c0714061a7c1e280a30dfd376e00f85530a9a11ac326832f020e376c425ce85073e222444b887d1116171c77e8c7708be204c40c88150f7e3b842fa8e670ae615d44178c050e6a39244258c070d063be630986990c6d376e00f85530a9a11ac77c87270c9a0cbc0838aed009619bc1d083071256171c77e8ddb18ee117c00780d51032205403089790f7e05ac7708ecc9dfb171c67f4ef9803e251c2a9891d07261534235864d065e041c77e88e5166a3be277ec5530a9a39f277dc5c7140636ac59485f30e6a1cdc22f84ab19453be62738c770a52117c4098819102a1efc77085f51cce15d44178735180e280c34f83c50dfe0c3c0744ee189ce068c2018d131406305c62a8735103d007e00f8ee11def3a1446283a310fd3bd61d289449dc3007c77088c29de7160c54b8edb016e0324100878e9de31e5460082f108113b864a38ee118f53bbe2cc85ab0a263a8a63dc39f1112221c43e85470d0e222c63d8eed8ae6285263dc5c71b6617cc2fa84cf080e068c2018a031b561d9467c847118f53b861cf888710fa1a1c3768ed5111d007e770801f1d5d3b9e4958bfd11dd007e770801f1dce231c46288b90a8e22ec2e38eeb9c4a3ba62018ecd03153b9e7708e8e9dcb2ff445d4ee38f062652770c01f123a2f863c1899294733a4c1c98e1111c223a4376c42d040e2f8200fc01f023e04843768eaf060e1c9c2808ddb0aae03e451c8e9f91320e844574a398a023a7c45b800f118a1a1c2c08a3900b62bf40b18b0b0ad2129c25f802b03fa08b476d88be9d3f14041d08911001e1a1c51c806115fa058c2b985690b6612fc01581fd045a3b6c49d46ed8dda3a7a76fcd4f116d3b76008800e9c67187c38384f913063b1a031c4a70b62018c0b546ed8e7e007c08f85010aae03e4719808f0dda003a5f0c6391db62f845f7c6130c2a2fba76dc42d16ca2a4a76ac783135d1bb651c805b02d616742d884a70c4a0a943c186c30dda1aca765c6bf1d8f1e0c3a64ec1885e142a75bc1a30be93abe665804b11893a86021800e803f14042ab80f9003d3a7e7498d4f116e0e4c4704e939d5e22626a7c7830e9e1d342b9859d0d6a2a044c18938803f1c9c4b0835506a6048c12b82551a9e0fec037818d003d353e1f780750086022c6a7800e9c932494724888e9d1b22944518e4910f93a266fc881d0ebd258608c89609cfb1c9c51d805f03962bf40b1859d0b6204f427f8ea29bb703c409e80ad12f22bd26a7c13d02c528be0788a2e96db072c5b64a39951a28e25b6c04300b62d3e0b5802b0b621142546c72704ae0fb41ac4a1f92ae05924bcc11f12c3072c4e448dd89f603f40568a4918c11c2627d80fd1d1202b2377c0210052124a376ca4f0e9914ce5798539031e06240b144d984061e2a022c70d008a24fa157c13d0159011638888d91d422db402282af04a213641f38361069e03e443b44d989b223fc7608b6c855f0abc45644d991ba3a8407c82af1cfa22b2265c595094d0abe38888d911ba0abc5b6870907ce3a8407c8ddc855f23fc5b6871111ba132c0258e851c3e0fc45158b5107162d9c51d81390282010c03084a715fa12ec25f82af0055132e75084cb11ba153426c85470e221bb446a88cf0a662332376cea10996237426c854707261bbc2f086ed040e0c8448c88e90a1a20fe2b9818a8ddb3a8426588dd0a9a13642a38a8c89b30e4c1cf871116da18b476a83b91d19132e46e8b6d0e22132c75084d91c3d132e26588dd16da1c243bb8ea10bb21db436e86e112f225846ed44cb91fe1c442658e1f09963a8446e8b6d09b303e476544cb9d6e3a8474988dd16da1c4437684cb11aa1a0c1038e9f019622041c9863711921ad45d689570ea1132e07c8b6d0e7e0e4c2f084cb09b2239a2f0c39f1125132e1c980f916da132c2f08207143d178639f88e909b30fc40478b691d8e003a265c39301f22db452b883f169a2e0c27c85bf0bc2132c1038e9f1a9e14242fa8199080e2d3a265c73f11d20fc4514808f00ea)))) (q (q (q (ReplayFast.packedGroup 6 0x129a031c38b0712050415382a900c53b9e78389269c9b393463b89289a4f349c6e8c5e11185349e04b88dd00a615341b28dd107660eec7738b35142a15cc69385f49dcf0d9450289f51dcb072c0914ecb9dca22ca6e8c09706ca23740298123012e23742a68365039606fc6e889fb00e93a4e0e581bf13ea0ecc6e8cdd11c9b171c49449f593ea0d3a6e8c7631b131ce44764d15931a224a688c5c70ec61d942048e670e6a1cdc36a8b0b9b120bd2576c7611b2a1b445ec47578de61d5c32b48dd812e0d94280855701f21ca41aa824b0466007c23388dd15da003c02381230332272403b8c21161622dc1cf8886984323041cf8890961719ec77685f50bf216fc2e185cb099e1504272850b08da196432d86171d252bb6280855708ce256a4b0c8eb0e7230824adc0f90e520d941aa896111ba092c6a5490388b63bf21eac6d117cd025e7208096844716044ad418b87120d4404fc2e11b99025e00f8097013e22d448188f912020e94480872d11fa0cbc083804b0736062c47b85c71c4a301c6fc8ab70da216142c08577105e23d43ff855307aa088c479418b910a151c47a807103152ade6fc85f512f317cc617815f810a2cba04fc931012e3bdc04b801f065e041c0af88c711822264462867d013e22ec2e38e25078a1f8445c8553116e116c2948e0d0a5e13bc6888c008fc31604590409f918223143968d95029a041c39480f90a8e153445c8467116e16046658db30682256c2df85c30b96150463087a709ca003c3d98ad30a1600440678429013e1f844cb495b95fe0c7e20185f482bf025c74f809715da007c04b815f063e19bc2a98b19003e0c7c33785531b0e0e843e6483f9a8209da3e6c92b1222171c22d86551b56170470686d10daa0f144cb84031ccd0c7e5768501065e041c1d0894112563b9c7268efd1e3e20fc590415f812e151c337809715da025c1d0801f0a9a2c64757854d12221bb449d894108ce151c07c8729068225e446e800f00c208b40b581631616057c0a084a706b22d047858ab682bf0ecc2b98db30f9a16fc2e185cb0a82139427c8af50a1614342d98b4102be0e144ad842f085202e455b82ef15aa07f4138831f047a2c0667c86fe8f9b36cc2fa85f30ec61d940d184cf0daa33e204bc01f065e041c04b88b51206227c47c88fd0cfa1f344428b0111ee171c0c888f50aa623cc22d86551dc214bc29486d50dea13bc501817b0f561ef40744b01910a23e400f872901f2151c2a688f508ce23cc2c180cb153224d44d6850d159223ec21384e503fa301478c85410aca374478647cd812e23e4481889f003e23f433e8107160223dc2e387cd11ea154c2d788f308b6195429785c10a52383436886d509ca1bd428f8a03084e05ec68a84748f9b23e448185c7029a0cbc63b8eed0f9931ee60386510dfd1f3655685f50be61a9468980850f761f340dc4b0191f2227c45a85470a9a23d44798afd8dda23ec44bcb0118091bbe0df8162832b3b2c2534097803e065407c80f10232225c45e8f0908d20e4c4738a3b0682017c57e800f02c616bc2ce85b1094e155c3618b9716a208b44ad8693012e1bba44bcf3518f6231c1cf889698f7065407c80d5003e3cdc0ca80f91e6a035479485010aa631ea794cf270b8e31dc7944f359e6a251a79bc8c11176171c2978c7708b622e42a988b69e6b065407c80d517c224a42e38f2f98ee24720cac19512613c261cf888c889b3c24786422382f634ea0cac195128d07d60fa8f0c832b088c2268223032a007c0838f2f0a02154c58c8f270b8e3ccc1e283c318f6230445b887f0caa116c77081af0da217043cc8e6710493cce2e38a031b561d9439a87371e4606bc798c89108b6221a797c55708d63cac796c32f1e4e3bf4796884b11813cb62e38c77065e2db65b68f1f89ce171c50187650e6a1cdc36a8f1f1e453cae45c8f29873e2222793c8bb1e4b0e7c445422397c2088a791c4091cce0b74178845b1039088e0ca82231e433c745fe88ec9e3f068c0db8c7e9e3b22ec78dc39311c9088e00f834104453c261c482ab12ae285263fccf90f5631543de8d12844722b450281950aae11ac00f8223068e096c4f9834f076631fc4944e938daa265a63fc5c71406048c39a873703320b721a3c3ed069e0b841c442dd8812399c2fb82f317fd088e00f8195023e088c1c5814105b9088e5028a2916660d1c1118c7e966704f4599807484470e141114c7f871e050427f87071d8e1b0c363862a96db3bb4590406380c6003a590c3c50b8e2ab463b85f51a2606dc4b3c7bb1801113644c83fb873e21f20cac729032a0d5400f835305ce0fec12d422398fe058a0cac11f003e1534233844d11320e7c43e81950a8e11342a68899073e21f400f846711ba048408f800f1d261ca45028f0d07da3c24111444d803e153423388dd089a2c8478b872903ea0fbc1508967071d2c86226811f003e1534233819586821ca40ca835907f707dc1a1c70709f20b765e78ec6832b237439483b306862db459082dd07f606540c68541143e1c1415142dd85c60b746b582c30e0a1aac2a08a49143d3c663638c8a964307cc0f882bf0ea2255c47686b30e722c820fac35903ea0e22580cecb12ad113600f854d08ce23740908b190a8e11340078b011e2f3c4c78ac395126a22ca789c8f110fd2c063948b0092cf) (ReplayFast.packedGroup 6 0x2a7606a852b0dea3ba4501439184a60b8c1938391113225565f083fa8723094c193801f068a0b8c5f08f270b8e14041c8887f101706bc7668a1487230c9c1a28f270b8e28a41c880d512aa14ac1d98ce68723202c5d242e3803e094c171832f020e0d141c88a9d1c8222e254ec345065e041c72088bb118a1f8471243918cde0c6c1d08f29012622ba171c253003e0b8c1c88327003e22cc5fe834511750e4619388b9068a22ec2e38a47131a035443f808d824e06fc04642e384a60b8c752831b003e0cbc08383451aca024c78e42e3873e007c129873f05c622245028a29011e01d40e5839102590b8e00f825305c502360948127068e023403a42e3868a0b8c43e88a5140a171c77e8c7708b603544508129068e27ca171c34506361cfc197810701263c9c1718127025a03c4513ca3b13eb023c75043458e5203e40948127011a2722129c8ff068a094c1af864d003e27d445c88b317fa22ec240c0f9090127d61a2804b068a094c49acea517c224d2240c729132213cc233853b0a3614742b284810bca0624092434586be0d1446147cd810e17da245c9650ea10d16129835f003e122c07c83450f9a3a144aac0d51e4e171c29584e5073e0e244448e810a351f364aa87cc8917122c2f049cb92ca2222405c5c70c9a0ecc1f78f33140636ac3b289f30e6a1cdc79181990249122e326848a8687193400f880b06861f365a8814d07423b621a1c3a10cfa0d0c3e6480b8e5227d41a181f4889b1ca44fa83430899122e502801f08ff0d045148075039604941c8cb331d41094e12988fe86870fbc1f6807513e63a62129c25306be041c1a185c70a4614043268f0b1dfa263422d8f2d10f90d0e12985c706be0cbc0838efd18ee088c1a1889916da23121a1c223029a0cbc0838093115e28542d88d431d8d024e77e85c718ee139c78f83c507862c84200857f0aea0d0c6a08c7f0126265a1a1c5750afe19f422d85c704ee09d410382050ca61d7c39a8beb103e1efc4058d131881094e129892885c7072c1c98a3b11c9094e129835f1185096e2e18c6484a7178400f847f07223afc12982e315e60fbc326872901f200b41d089cb00e6007c4fa83590466096c0fb83430902191c24286110cea1962242c39311d10d0e3948a9d09f212142458343115e081c49d49cb80e60fbc1ac808f04b50b8e00f864d13ea094c3948709144d094e579801f0c9a27d4394870901f214040928199037e072c03a82e3001e094c1ac8d6b0e0a188c29d85bf0bca128422b8499099a17da171c72900ea0b8c1ac82db05c22c2a171c9cb05c62c2e03082c095e7007c32689f50e521c2407c8af30092289c00781ef06b20fbc75f4a27809203e43948a2713e52bce32689f50e521c2407c8125033206fc0e5807507261ca4579800f04a60d641f688ec95e71ca40148025093213342fb85f90b7e15cc29d84f91476052c0b443918c9a03e43948459153a342c579853909f201cc0df8a491b2e04941ac802d0466096c6e681ef072212145d5848b87262cd444e867911d112165aa864488ff007c32689f50e521c2407c847f005a01242458485153a342c579853909f2003c0398a491b2e0d641198dcd03de0e4433983a116162cd45d5c3931a02227259ac39304e62272585c6491306251223fc01f0c9a27d4394870901f204940df81cb00ea11fc513c00f04a60d641f68ebe88ff1ca4579847f190e1934116869293eb03e43948467153a2bcc29c807300de06fc6cb812506b235cc02b401f803e251a108c21113fe0a22111c5c70445007e00f8930938b111c66b8d928ecf27943b3401f9c82007a46ec5290dea1be43b18e970cb1007e00f88fe812f011c4f287670245024e3688c06803f237400f8093138a025c06a80f912b7289c4ad88c1116e34ec45d495b9b0e3c64297845b0742244204bc09311ba025c00f846712b6155c4fa8a278b8e3ca24faceaf139a27d446083a1128127d674281de939b0d944f289fb145e289c1b289e5139a27d40df8d4a92b7256c784409391ba007c04980d501f227142ab8be1139e171c79349cf9842077c792852f11e30e7c79840e981d22cd42e38393117503a64b080e90ec60eec4708d3b11c903a637a87390a562392049c8dd138a23740498ee50b8e3c247934093803e24fc46e80971dca3c242ab81df11e2077c1b289fb0126097c197810701362eac077819900ea01dc2fb8e67139e0f141e18b0b0f32300441687bb09aa03a469d4b0b9cce222c67c87990af21d7c3688824939f0e7c688888a83bf22dc43f88bb08b619ec0d786550da21b546d585c11dc2399c68d409386ca041c4e783b3078a0f0c4e683530e06003c0088047024606642fa85f71cce15cc28f842700523c940498a0103bd024e12f807701261e94149879b104e19cc01e8a4309a9273e1b2825f0ec61d9439a87370daa273c0918199081217dc73380871615273e1b289fb008e013403a83ef139d3c262a38f2a9dcb007c233809712b62f842ab4a4388b611e24f2c04d1dc9237646e8f090a9a3c2c79485c713ca290a794c8bb1e330e844954f0b9d26349e1cf8d269d2721fc1d088949487025c029854d06ca290c74981229487014c1b289fb1486048a784c8dd0a02025c00f84670aae256c77b4d278746231246ec8dd1a4e1534726c0d51c993c1e3a68e0f0a7e)) (q (ReplayFast.packedGroup 6 0x23da1a5c1070696153446888a5069b19f41e082ae8697233445083c116320aba125c01f06de0474235824b0aad0d161e083bb1191092e00f83451196227c47a823f16de237c0748347049623ea1a3c98706550d1600f8107065607f4553834b068e228c1a288a886970f046f18345119d0d1e33f82af119e23541a2c42d134d0abe11f8a731c3a34f418a8a410daa172c07587b90f7a312c129c7ab05e630b2125c42d04372f0c4d34211801e057627d8da9015903a627d82ae812f0ecc1e083bb11920cac117821b16d502566ce80290a39007e00f894680c708b4643401f9c8224c447f806304a6007c074809506ca3ca40ae80d5012d0576128872706ca0d52074c0631dee018c1258253003e0d1438183470a3614742cd815d008e014c6ce8a5f04220354078834d01d2003c10a8c7c84232734757415d8e06146c1b28af30252354409680d506960d340ae838b01d233b4108800e868f018c125825306ca007c1a3804d00a63abc4ad80d513f601d40df8126868f018c1258f290b8e0d1c06a83ed18ee22e21f6c5c718ee19ba1a3c25306ca007c09443458496094c1b2801f068a035407a8347009a014c03a8db901d10d1e1a280f501e20d9409681cb00ea093c10882f916c60a221a2c365024e27944e4424b868a094a031c06311fd025e2e3852b0dea3bfa031c01f04a6018c04a82510e4e0d9449485c71dfe1bd4781852a812b0944393836501f22a844ed8671001d023602984430d1e1252031cdd1012a1c0c00f8ae3012e094c031805306ca007c04685c717fa272c2e3825300a6289c125408d8e5224a2031c72904a60d944b0801f00c6246c1c98ee711d60354046406384a60d9433a83ed0b8e0d1c5fe88dd01aa116c470806304950fb6394825306ca258439f801f1e36018c5798480812f02541f6801f0e062b8c394809717fa1c04129884b11d21a3c4f3484b8b8e007c129836500a62bcc380824b01aa0d2c63b838b123205043478983160e27bc00743ed803e02543818ae30e52094c1b283ed118222dc54688ba87db025439483ed1236249c425890c87db1ca412988f100c63c6c5fe88e312062382031c04d06ca281403a89fb07da03c408b806291e31ca41298365003e025c2e389c5068d092e1298365003e092a1a3cc770a5e116c482424b940a04ac1a38d8c812f225c4924095918617841298095003e2bd45f0809683bf109c31d409786ca014c57981df117622e42e38f0518ee092c12780d5012e003a0efc36500a6077c2e38bfd11e2272e4718c77138b035409448f186ca014c6dc8a0500ea072c513812a83bf0d9402989151e3636e45028075039639340954095812a094c1b2801f08ce272c4b081df11e23c9a0efc25306ca025400f84671396077a4bec4e50a35077e1b281df12c3230445b88bb0cea116c2e388dc83bf0d940ef8f1b0b8e2ff44b088e1172228e20efc3651b72281403a804d12f90256129801f138a077c1a28469012a125e45f839f111d025602983650d1e27bc24b8495088e003c078812b012a27221a2c365003e0d120efc25306ca007c23389cb1e4e23c42e381df118123c61b285c7139e03541a983b311e236aa4e2c25306ca007c54e89c5117e0e4c4748db9140a285c03a4af586ca0d124e2c36500a62bcc34789ef001e0d1423489c495e703c40944a9d84a60d9400f84671396225c492893712162a362e38a578cf628e622d88dc945f188435948dd9c8a23724facac70255272e07c8d0292ab0c1c00742539262094c47f48919a8209d21a1c56f09fd0b8e448839511d5094e72083431d3e0d0c44c895506860b8c4528d650b8e094c455801f065e041c4518e8d1dfa139c52380d5140a2a3442588a108be27cc4098819024a1efc0cc80a29097171c384ceed07f7139c2db8b2885c70d0c44c8393113a3a7c44c801f05c60fea299c22f043627821a1ce4106850fe61d1889286870d0c1fc814d1e290fe61a18f1306860fe479040a3814639221fcc3431d5e007c505834307f211fe75288b887f30d0c78b80f904a6007c1fc88c111661ce41dd87630b7e2d3476f43f986863c5c00f80f904a60fe2225c39311d50fe63948709072623ac1fc89e308c62d342998d9700c2342400743f99c6628e21a1ce4106860e461cf88c28687094c00f810706860e4443f8e851122148c19783f90e4e140423f84f509ee212c0a483ef16ae2d445d1800f1396112a425c38f1d02386223fc50113e90fe643f844d08d6212a1c8c34304a6007c23f89350b8e2a741fc8a2f07210fe61c8813d015a0fe457a49359b0e230223fc2530a462f8449a847e944f035479749358a4639f223fca05003e246c77380d508fd0d0e129801f0686224443f888b1d0a1c9c51389350899289e28084f313eb33cc4e5851a926b03e452b8b4d0ddf29246cb838a889b221c3438ed51e1d0d0e129801f0686230445d872701f21c241c8434384a6007c1a1844c890328ec513897c889b3c6400f872901f21c246c38391951a38ec00780611d6601d409c86ee868724a4171ca050e7e1ca407c8709089a2a3403a81cb13ea0492129c93111fe0d0c12982e3064e3aba171c34305c61404129864d003e120419389351d950d0e12982e307220d0c1938e9e86870c9c77b801f068a3ca42e383431dd623121a1c01f068a3ca42e385010686) (ReplayFast.packedGroup 6 0x24b4103842d19b22b3431c80b90de635b45b284b70abe32ea157c9a70fbd024e04988ac8147226c1e088a308d6153445284811395024e0ae8093055e028c376c3271169028e00f88cb0796237c1e883d311ea053408380a30a9a23dc2e3815f0ae6160450a890082bf17d40af85f2814723d42ab88f30d0e1bb447d80a312021cb40388b7f0d6a0c1c074800f045a018416382c902d605a414e8182814723d4479868715f9024e0ae801f055e0f0404983271161024e00f83c1119e0f0c1e2810713ca11ac2a688d10b8e139c04980a293cb0f0446783a111b6233434386ed112e2352157c15d064e0aba074c0f301d1246e3968d6c855f007c08382af119622d447a8b3d123611ac2a688f71dfa117c40a885513c9246e4e9823b04662cf447e884711ea05342ab88f30d0e1bb447d891b12021cb42c08b7f15fe1d8435286990d9e2f9c59d85f908b23834597491b91ea23cc34386ed1bb50abe00f82af0c9a246c235854d15c6233c45c89150b8e35b439a873713a6254c16e823b15e706dc4184ae38a9a2a86235864d003e041c4e588bb11a23ca44e9823b046e225c55089249237053400f81070aae246c46788b91d4a0c1c42389d30cde035411b889712322b3404e80d1002203a400745ef9b661a943d7847908ea0994267840919f217bc3b14aa1840e2b343cf80b9019a0bcc203878b12d2096c6c085cb0e6a0b7254ec207085a2b3476d8bef0c712a4e2bf85751975246e48d84bc830f061c1fe491b803e246c0838d4f116e211c4e988971216081c5668a150f3e02e4066857305e61a944b44a8d9dda2a062168edb1526142c100820909d61ed63c887b5019d28e60a687830e9a383c3a786b51a4615cc540491b916223341d086870dda236c1a5ced511a90abe00f8107055e11ac2a6834b126a0fb448d4a278956142a49ac3ed13950d2e1a58926855f007c08385570a46236458c8935055e246a49acb19003e23642ab8523020e28e451382af126928e615788c1121a1bb449b4a27820e0abc460890d108e274c602823b046e15cc000cdb30d4a1e9c3ca895b0f760004075415d82ba24c24edc9db001d199e5e18666942f10cc59489fb896e18ea333c3c10676199c52049ef82823c42333c3c1067638bc13886f716f218e417982f10ec21a6421987428b7719b433381ef171d094e11f867d1baa38747178b5884971c1c195860f03fa18e2108c3c1047e29cc6ea8e1d1a7a0c4c18a817d0daa03ac3dc87bd04a61e2a0aec01f06de092c326815d1196227c47a82110aae23dc23585c7148e3bf4073845f102a21544f283b307960f4419b88df17ca35043e68b6904ea0d1c2dd47cd81061f324f2c5c7140629043b28735067608ec36b4211823a047c2a688f30d0e23d410888fb12060cac39281fd042e3b6c007857309f602b409f816b19e62d7a108c34700120034108415d82ba22b24e6cbe708e91f7e216863b1db618e425b85750de6184c30a8e2f103e1d8416b87df048d0576125864d003e041c0ae85230b8e155c23589cd07820f141e188cf09ce028e5238efd08be2f944098819036e1efc05149cd82ba148c2ab89cd0495276e09e8e2702c5273e19d833d01ca25a2298c5310a192736326846b123a272e77e8a0308be1cd439b8efb102615fc417415d803e0dbc08e8121023e05741e0834511a203a42a68347060e003c1148961139301845a7415d8496007c1b78aa702b923c6625833a906335b45e4876482bb23c4326814d020e05742ab8915124a11ac1958683063607f43cf82f305e220c411482170b96003c3ca87a701361eec075833d0df6312c4e2c4350c711e7e341840904e209dc0d181b704761e543cf803f002632c20aec8f1023a047c083854d02b926ae216847508f217bc2f5840904d63b6a4b0c06102d6058c01585691c51057670887250c9a0c6c0a6832b03fa25844828903042e20c400785c30b96026c27d815d01d202b422c88e3025e3834188873916de324c1c18761046e1a8c5ee4961865607f4708864d0636053448182171062172c4b0800f013613ec07480ad11c204bc188873916de28fc64983830ec208dc07586a313560a624b0c1fd12c222ac007893b01d20e5c474496183fa25842b98c6e92c31c946d98edb001e13ec07480ad19e623a4097813f094e0c4439c8c93070612a43b086a317b120c66b6876515fe1ce439a82bb075e1fdc41886d692b71e2c62584eb067a0274286490384520caa298ca410bea0cec19e81a3036e38da108c7250c3e0844298870684231c9410848f191a2233c2a688cd154e23542168687092a23765e188ab8b96170c21686391db61bcc309857f0bda1d84417840905760bcc3d344958ec61bcc5e186388497007c12585230b8e155c2358495115623f448d88d7078235b477d884b8dee1cd439b857f0eca0cec3f0c23b1039125612585c7003e0dbc24a88cb113e23d411f867d09ce37545b78a470766237c1998b69068e23ec30887018dfe1d6432b4495803e092c240801f020e12541e088cf16421f84338ceed11b512062e3889b11460f042404495820e0fb2240cd6d0dee0cec77e86530ec90fb62e38a031b56290437a8a730a563c7c467424b803e0dbc1258927123615344868b19154e24dc19581fd19b23b6c35a85730b021d444a0424b803e092c1a588f30a9a))) (q (q (ReplayFast.packedGroup 6 0x12ac4ed88248f6f08244e2444b8896247235ec6f70df60c4c18a8b790ec218e434c842a897b0cf419c86f70df62de411d87610c721a642598bd88897148c16e80a30782024c083834d097a2a9c22586bd106216fc44687b688972a9c0838523069a0c6c1e080e9089616fc2e187b708d622344a089370e5a2dfc34187e08f6f170c291834d078238443db891112161cb45bf87e18d721d8435b881d0f120f64034823b0f3600fe13a8c2d007d1ede2e585bf0782148c1a0833b06721bdc18a80d50ec203ac29c87bd08b238341958df10f55112e291834d07822bfc6b68a41128224ec37a8735067a03542258911060e1f84216800f17d6143c00887b7013a033a418c941072e23aa35ec3c115fe330c6b644bd820e028c291834d05ba0f040498ed5097a11ac35e88310b7e172c425888d88c611fc5a6484b8a460d344758a3f01aa0c44291834d126e0f0419581fd1bb21e7c27d80ad05e604bc5e54831878235b452087650e720cec19e86cf11d608cc06a872508c62b6c4f1447f81aa11fa25ec107063612f4392884b0d7a23844188a3f0b7e03544f5853b09f62146481800e909738440838523069a1af441885cb07820d045b788dd11d120c66c48d6c8d7b03a4338cdd9065512f67088523069a24dc546890c868308ec11b80010bda17ac20482f304ca39e2000cdb300021e9c19e8c4b0dfa3b0216ec0a30782007c1a082dd1146229444c85c70902272c6b687350e6e274c1fd876505ae101a16ec3410146007c1b78093020e12f416e8f290b8e31dc6e58670897b0f0448a88b90b8e254c6d58a0307da274c3b287350e6e2b8a16ec0a307820d0400f8107097a225c70882dd0d7a22ec45f8a810b8e280c1f6884a8ddf0b5c19d46bd87822cf44e98a9d047624942e3895315e619c225ec3c1003e041c2358aa1126a0d3449344078afe20721a0c4bd115a028c291801f06de0f040498107069a101c1a0872508c611fc06a8b4d13c616fc3828a410eca2cfc19d447f8e4a0ce419e82330dee29043b085bf0d9e2f12225cb4d0dde278a1a0c8c108963304074834101aa003c0248128880f028c44b84070782041c45c847f123233044e980e9159a08dc04e80d11c563b72203c0a3112e041c51c82dd878222dc48589d3040e2b343cf80b9019a0bcc20389690b960b7205bc8510d79028e00f88d88127024c05180b711f2223477183a31265065616b8830816f028c2a385530126007c05b88cb113e221447b88f30b8e3b8445083d307a21e64036885d0fda229c45a8195120216245bb8da70d322a9c19582f70dae23ec0fe8a70832b23dc465819511f622f450a879910ba171c2b985990b5617cc25384cf0d2e33e436b8c06917b08fc5614195942a16642d58194914f171c1d289011ca62b346ed48a18b8e3b844a88a0314821d943f080e706760b5c064c58719f102de05185530a8e024c00f80b70192226c45288a10b8e0f040d78d6d0dee0cec4a984091dc2399c1658cf88193007c05185470aa6024c05b80c9035e24a4338c5c7078235b437a87350e6e14a47918764819306bc46885c70bea25bc33840b7910221f444588870782171c6148afc8147028c47c88a7003e234c1e08093111a245c1cf88bd074624cc484846b0a9a248c129892f160e17444f4892d176623e41cf88bd074624cc05b8eed155902de1e081ab019202dc4b4866683570bcc0d5840893d31a2430f89e8960f0f0412984e7148214a419d845f142a08dc409857312b6032455649098aae041c47c801f11a6245c29189090d0e08444978725073e22f476a892d085a28542b9850b09ca092a051c0a311fd2bd60658ac90a1a13ac6ef47e18ec6375452087650be61cd439b833b099e1f821a5c0c9085e26b2051c093003e0d2c43e88a30b060e7c051889911422a9c454868117863b6a4edc1a31c590d2e049834b0fbf224c226c3a312890d2e049834b0782007c083844d0a46171c2ab846b126a22240d782dd878235b439a873705b91136049844d1251157e5878760889b15341a583c10abe06bc20482f305e211344828583131a17e42e587990f4e20b426a83b7019202dc4b488f0889b157c343834b0782113476a81af08120bc4179832b142a07f42b985f90bea172c2678be719f21d8434f86990c6e24e22afc54d089a041c443868711120c6c76a8a8d111d11361a583c1003e041c22685230aae11ac49a8f2a889b3c9c2a688c3073e11321a5c01f119e22040d78583131a172c2e388d10a9a23343438db31de23bcc1a5409381261f7c47c855f12660e8445e8327023e276c1cb88e693b70cac50989da8fbf23fc0498547003e157c3ef89e591362294457891b8b8e246a3efc7df13ca2bd42e383c104a62bf64a98a031b5629043b287350e6e2b8c19d4af58a8e24a24edc22913b527962a388d111b62ff44648e2507660cac5b48a131a191f7e3ef89e50b8e2bd448d88c495eb27941e085c71ada1bd439a873704a634ac4a985290eca2b8e11d8831036e3c8a4f2c5471e511f7e70f88b08abf2f84049415d804e1152049c09311f205742af893307420c9c45e455f812623e400f88d3114e245c1e0815d064e22f418488470abe153449180e7112e2ecc4968207159a03344e782f3149a09da2afc55711f2007c469891712121a1c1c988e7060e03a400780111daa) (ReplayFast.packedGroup 6 0x3c10f80611cb200ac5cb81410882129a17cc3090e7e024c12f801f020e148c2a688f305f207f476a88fb085a2a64101820b110a1144003806b0fc6211c51f833f07a2237c123808f030e19dc00786b500c212164d882c888a302e4353406b8f2e1e443c587bd01d601ac03386a51b021cd45f542f98646033405c8ed511f61a042168edb152618e20d1c0930346155c23580a307820c2400f81071a5608cc17c848513b221f422844859a5608cc1e0846b06120334228c28f1016272c4a981b714a50a3e029831b0e7e3c9c78d808f030e003c10f806100562e5c2448441051e129c08f89ee85f31c242e387e085eb047c3b3845105f22ac20d1c54d0a46028c39f8093003e041c1cf8cc11a560354119870905ea21f40d183930fdd068e0fe8d2b19820c6c12f81070346026c05c84eb0a1e109c2168497090a023c6cc800e90fb0c6c39f80110416125c24287d9811e061c00741a383c6068c00386810fb2083217acd2b0466330406a839f0a9a148c18483930646033405c82f50fdf1cfc44388e1011e061c0078047043e272408f8a3d0ecd0bd612f81071c36068e1e0887d00d6019c2e581a30d4a35b4204873505ea1fbc5f5487d81d61ee43de87bb0f16205c120824308c21e545268adc8e1334ac66083c10d8e1c240f183211cda15cc3cf86a50a2203ac00e895b0f711c266958cc107820c2412f8323019a02e473685730d4a03ac3dc87bd03c209043d581b708120fb42fc45318b8e274c3b285310ca62892298c5c713a61d94298865311f91256345893e855f1a04157434d8232047c3b3825385f237ba049c093126108461e0867d04a608421a2c67f08b634fa16ecb09108d092e4cb84ed0ac507ee66a87628127024c47f40d187121c241c7409385ba024c00f80d103f6092c4f283451062041c1a68495125621f41fc44958782125243ec92b072e239419582171a1a13dc28d88518b5a166c2844831918a246c45d434591b6234445883a3110238941d9834509670cac10b822916d5092e0fd82dd049612cc4528be110fa06bc405c5c7078235b437b86f50e6a1cdc19d89530a521d942fb82d70ca61e0636b881d10ba13443cc44b384960f040fd80d105ba041c1a68781154e0cac0fe8be1096606bc50a8573131224a2259c88b111e171c50186830eca1bcc39a873709651e061e088bb092b171c57e424b83f6034416e8093003e226c458801f11a2171c39f8bfd11920cac55388d504960ecc405838903e222046838b69089b00a4007424b8d0623442e385010eca2fcc6d584950e6a1cdc2138f230a4206bc73541fb81a20b7404984f3049607ec4578899074621f428e8781072e22720fdc24b05ba0344049801f03f50b8e19e8cd515fd07ee0fd844d05c5098613086bc85c70b8c4498aa709e6041c1a683c110a220c423f89031b392146279851d0f0303a419585ef80520ff223fc9e308c611fa1fec9eb001d0b8e083834d078213cc43f88c511821c94171878119962bfc0748a130b7e172c007888d0a6e14ec00888b708b203547068339067a0c544b442e3918a13cc73d8ccb01d2284c00741fb89e6236c458851b0a3a12fc1d18397110223240fd80e910a1092e456801f05ba034404981070bde0d3444a8a0b09e6230c28d851d0b3216ac213824b0e4a3a8a125c93705c61a0c5e789eb0656092c114800f1746129c0778dcf07f9225655388c28bdf13cc458851d084e2a9c46a86830656092c0fe8725134e235a2f0c4af016d034600f80d10bc227940838e1f07820d341d0892b0b8e35b442386f50e6a1cdc0738d2b0a522b8c49045e18bc22f8416e434d8782094c1a640d1803e0c6c16e809311423a7c27985230636387c2f783a11a4e225418d8501020e24ec10389d91d5e03a45098cc11a56003c04e8237002203422f7c107069a146c28e8573084e110c1d083c112221a1c6608d2b047617ba450c39f05ba024c50588929097139c27580ea8f3f02e45e84709831a052229ac2371e0114c64e98efd0a6a1d920c3c13d16d20e3c152829d030e287a284c13d1b8e129a0d6cc050b3a16c4030822d172e129a09ac23f0cfa196c4ba845919ed01ee2c180cb15ea14343e2879509d606b409a85f900f6056216ec2dd11fd12f611f8b928903142465d8638868308fc5b742dd803e0b740d783411136228c1e0844b8b0610244c685f90b960fb41fdc2cb059e321419d43ed810e0d2e03687ed05e90d0648e809305ba028c1e081af020e160c0d58409131a17e417885bf0b96171c3cc834d105a1ebc1fd83ed126e0d0444689248683160c0d781ab131a17e420482f10f3220b43d783ed0f4e242c7088341069623c21f6c68313560fb21fdcaa707220b721f6c4d5086612bc4c742dd9126028c1e0801f08960b7445188a50b8e12044f2870913950b7600f844b05ba028c1e0810707f624542e38a030eca2a9c37987350e6e38e448c832b07da07f4259c6370c720aec259881c87f7112c16e80a3003e041c55383fb0b8e249419586830b8e172c1e081fd11561e7c17982f1097a1eac3de89eb045203ac203c09b001d0fee1e087631baa29043b286f30dea1cd439b833b04760fec49286830f6e101c29843fb8eca1d8c39b8735126a101c1fd444b889622b23f0c3c10ec629043b286f50e6a1cdc19d8a1505ae15cc2f985f50a16)) (q (ReplayFast.packedGroup 6 0x236c0fe80c5182e06d408a831b1c420bbc135834d0afe0fb451d8e6f12e50d360da8e0704821bd42af4067818a305c0da81151536276443d83230afe1bdc2448067069a00d40178b9b180214ca2afc1870ec101ae0358930855f045467a840880d700041cf82af00d62194776855e8c63078c1658ace8abf0c6c4448e7f01aa03140da8ad9048221ec70385f90bea2ab4288801509ca1bd404084730b7e3c9c443897714623654610406b9dda01aa244c6fd061a0c3c54480170f162bec3dc8807087211cc23785f71dfa300a1f6c1b5018a39fc56c806703460c8c1018489078a294454483ed0c6235043ad86fe891303141918203034606d473f8ad9149a0fb437a8d7f14a10fb67318a89008218c43ce86ff0e6a20ba033c6fd061a0c3c7318a89086a1e2c3ce87b90082019c6198d408147000443b406b855e00041208489078234ac6608441014606d4439879f07da225c03540a38482028a035c30910ea068c0354489872623b40008241091221ac46781b515b239fc43d8e07112e0054528820311a912261578a050912228c51480750602017c50a85b10b3a129c58286c305891226120879f091206d456c8e7f018a21ec70385f9002a2ab42888a51076e03b423982030f72202421c44898002219c50a873f011e16c42ce8509094e003c36182a5164d0abe1cf8001055e219444481b515b200d477684888a671d8434c881e891306d41208e030a650abe00084891dda0aba299c87b1bbe3bc2157c241055e0f046958cc1088208ec3ca88970a662b3404e896901820334439453390ea1ba448c8e031bbe2762157c897055e21ac71f88ce89130cbc77684888a631cdc2e18762892f12c44fd448989121cdc2e1831f0ec512260008241112e0abc1038683091214c431c863b0df212bc28584968a6310cc255849790e606d42fc448980021cfc1a68a150b62167405b8697094d0d3634182071c1218ec31b801b1976358405c8872855f21d4157891885c716c42ce8509001d0abe43d8e7f1c0e0814147c1ff14a10656221853314c103a622185330655024e0498b0c819f00e44b440018002251a049c81308bd0006000893080c718846de404789ea33c200fc6811495000647f80931382033c00f800100c60d32000c01f0002033c1578093032a22c446283c1074621fc39684f304be332c0748307001e0044023821f00c239ec01588bf084e111445b86811ada170c17187610df60c4c18a828f149620f431a41958002007c06782af01262364279850107420e7c742804b060e03a40078047043e01840158445198203540928ba1149206547388168855f151c157834d906222c2157c54700c7387c1d08063125506560c485e482432e6425340cf9dc60002031c5c707820652000c0930002018c47a891f07420aba031c0010126007c47f8121069a125c03183ed13823ca2031c4970912018c1b580ce89130f0474286771982157c06a804700c2087c759848912c11216079800e8243048447f834d873e0e8c4e088c4824304841a689a90dd90d3648085810e5a2214083804b16fe1ad41838ab70b8e23dc07482f9801e0bd6030821f0909048624b82f90242270441841218242033e65f806384be041c462887f0b02033c66586fd062a03a4183850b001e0bd4213804700c622fa090c36b023e0484462887f0a62157c66542f986363a4c17c86770abe011c030821f069a1a9a17cc31b0aae11ac17c8f288d4f0c6c74986770a62157a33bc3a11769157e07489548a63087c4b044979196236c24b83a1197e22c224bc36b074222c2000c001123906de0a0859d1cb10656423880b01ce06dc6958dab0eca194c0ca4489833206fc204807505de37ba000c00111fd114633a8aba88971a0476d40018002270404940cf87da033a000c0011185033e1e0844104820cec06781af0147102405185f887db0f042e3848919f9033e19d80cf06790bd637e83130a1a142c21a87b48483172c75b4187881217e416783ec81470b2c1f6406b80d603ac1208b888003028c1e080010e7e024c00f8107198234ac06a845109123c6c793808f030e1c2417a800f0896011c10f80610ae604945cb81690332050420484a705de2ac2244c3c10b8e202c17c89531dfa1d940db845b0329114629180a30126007c083870905ea3bb4225c3c11a5633043cf86a501d601ac3de82410f5611060db8409010e17e217ac0cd10fa27620d1c0cd1989000604981a300020abe4e088b8800323fc05181a3012600042ab846b05f2270445d40018126270405183c10346024c12f800110fe06bc22540018a9a068c45b852301460f04049825f003e041c76a88bf085a0abc0fe80011166110402389c902320bd2000c681085a0f0439c8b6f185635b43b081e305ae292c0008be717d611f4526879888831cfc3ec42f98782171c4e58efd0eca2904329833a851f22dc45f86810d79033e067850d0dea212c3b087bd05ae1eaa067c09d01d61ee43de87b30f56033c16b801b0abd068e051873f0126007c0d188f50726238c6608d2b073e03541198889011e061c0078047043e01840d6802b172e0bd42a6828f0882202c253819913dd0bd610f804700c200ac17a89c88347028c39f8093003e041c0d182f90aae23dc02985c703223bf452388850a62039c1e583d102be237c2b9808f030e) (ReplayFast.packedGroup 6 0x12dc256863508fa098c71745cf8af61f72034c5cd0ba21e4c1ec881d0f9e01a420442118e160842130c70b0d0606ac21688d505e2098437b86f3183e0cea130c70b0d061d843b18a4b0dae21743cc817d0b9e0cf4130833891ab10240a981550a212306000887f10ee390446183911126073c2d4879d8726186c47643bb878223641dd88ed118221dc72083b300020e443ce8893039e186a000c70b0eaa0ffc000800510e5230643f891c848b0cec19e824504862b3a45ec1fd0639087610e83749157171c67548a9842e003a453ce671b1e17da452c0b10142043a450c6ad071d225e3078a54870b017c1c28bae911f057428f488981c222220fdc73903f628fa446c15d0a41222669b8ac488f313b42954431886211e2067c033019d221e011812c90ff1c2c282487d8d7218d2435c72704a20d62426c17701423792358c6b103f218aa3d0c21d06551c6e38b8c8515890d0e055834282e305c461786f7067905e60bc817714820cf2345c68b0f4104d638d813483c303340f0483d8d02336225ec71b09792086346882085bb011416e48398e3a273a418c6851a5d19be396866e8eaf1c5c44643458e320d12332c7230cc91bae3938ed2837b097c0de46798dd61d5a25ec679097920b638a8efc86af1c9c1ab48218a9a2b5a405c04515d10ede38c83b68ff7154c67647ef8e322b0a3f0c7230e0d1f6e31188208fb3011442347d787fe3aba3e3c7231d9d1ed639189fc81ff1c7c07f47b38c5a39ba0aec4c302b9096617082588f43187c4f3479d8b4a16545d1479198960cf23c1c1a7017e043a3b3c19f1872265a282c505128919be39a87370dea19ba282c3a10a091d6e114806114f2129a35ecc0b022514164a2800511860e8c44983970a0a23b2076c58b01d91a9e7868d79071519de3948a76870b0e140b14505860e141230dc3071419157e01d82748a0b0cac114800f027a14146d7850982ca017c4f845058b2e169c28441bb809a04b2034c06903750ede2738e5a865b050c03a4295950a003a111c727155d025e167834a800b24c41ff87550a02001404b88c283d300742884187804e114a04bcbc30eaa0ffc28080968147030c62e40978002001405188c3012e061c1e081e9052a160439681b507860f141e08b7f0446380c6358581076d0a561e0865711b507a632b886a830f097c43b81b50abe06d412f8187043a160c2bf85750cee1d8450187630812172c353807f022a044c06180b30a0a0cb430d835d075e236c1888b6f0dfe07a456a869f1976213204bc001000a028c4618295012e1af2384c03b0d0e09da04bc1b507860f141e08097115e1cb42c08b7f154e22a41118e03076f096c2fc87090d721adc040881f1cca044a04bc0970b060e8c1db4097812e2512384c5810e5a096c07689970dd31adc3a340ed8d721d1a04bc5810e5a06d41e083b316fe10043ed8e030bf212bc07680351bee09bc13b80d5046619f434186e911aa025c44046e986b21c9c394892681db0f0c1e283c118021e643dd882d01da378426a46bd87860f1443c88670e5a16045bf8403080217e42578aa710ea1a0c22586b704ee020424442958002001405188c30d7a06d437482950b060e8c0c346e9915e157e39685810abd0a5666d82f305e21ba414a86ed872e23b214ac6770ec6172c3d587f7030e0ebc2bf82948dd30de466d82f105e619dc3b185cb0f561fdc1d785810ec61d8466d82f105e606d45bf869917b212bc2fc46778e5a061c2bf86768d7b21e4433872d0b022dfc3b0844104821a6455388750d06112c35c82bb0911157e120855e8cdf20e456840a3814624c223bc2cb0695028e77680a2847311dc23e867b08c1028e05182390e7e00141db465786ba32fa1dbc3c5078206d470185f50bf2171c1db80bf021e0454076808112cd0ede0da85f50b8e17e470183c507760f041db8081022603b41d787f30f710ede1e183c507761eac3fb83ae847308e4051873f000a061c2c18892830f06d412d8187048217e422080bf135a0edc08a84730cdd08e605180050f0636440a6873f030f06d42fa85c70bf20904220825b08121af43b08187059e3bc43d388150f761fcc11c803b0d0e2f9c1d7869f0cad08e63d3866f093612ac3c0845d04711af637a8a270ced186e3fa87f70f761e3c3c980ed0626186c37f46a78cee31a41a546778e721cd439b83af0ff62092337c4d51052209c41787a50e6a1b4a14ac761036a172c3d587c70f2a1eec3d385c704b62f64576869f052a04c45e58311062e03b4698810e847319f4288850b1a621be411c4657852a0454089827301da030c5dd46318b3a39d2244c79917b220b4756446585aa195a002c00511fd010628885f9022a02041db847309aa01043d0882c87db1fd41d6434d9a82044a171c74f1c1e0b8a18ec6c3054a0b0a171cb390b6908362198510835b1884322408f8b6201ae365875080cf1cfc0478c05035a0b8a002c06b0cde01ac18d800108ca0e84742804b018a24cc0da8a9b022a019c18e8015000a0f0419d8e21149a18c2002c1b5018a04541d08067002a0c7460b8a9b11b60d341e283c3091215fc29983ed000a01dc51d400587860f146008cf90f761f5c106800503ca03b427386fe8a6700540628207006a00ec0ff8c30891300540628e070a2217e45288473010207fc4bb434d8742))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15245a5437d86120c2c464437b8e3a22221a1c3f116d50b8e32b88ac85031b8449f426d821e2f5c6f24079895a100c03c41f58612236203cc079018a09b42c7831b07660ffc1cf8393021e035407088d911da041c44987b506ee1f1c12787231bda07d2136c58f076609b4510892884db09b413dc1b5126109b6494858f00f203141ff839f072609b447688930e42155408383b30636043c06a82e283eb0e24152838b0272130c3da87c703ea09ec1408075145a25ca171c8d9098607d45e783bb071509b6136807907260e7c2c780c5077a0efc4ec8ad90a66005444988ed0aaa01045e785730ea109b61d985d30b1d08461bb83528313136c180886280f3230c2c7807903120ecc10885e90f3a1e1427482e284230ecc5df874f0b9e1c8c27482e30b2a09b446c41898b1e01e4265870f1812139c20183b30a0a0df41bd83b50dfe183c0c4872304221bda0c4cc090a460fe41d98501020e173c38382110686195c04788ad03121dd427f859d079d13fe25384ff0dba1b7c00680a9184d1416604852307661d5c10888ed0e4628146f686ae8997302449840799186198c1d983f90b1e132c280810700f21c8c372892311160e544c688e50b7e0e2c32b8b570eea35e41a186a70a0a0d62372c6630dca1f861ca88928dcb23b403c83b30b1e198c20186658e46174c44980bf131a16fc5a88a290eea043c37280d50cca15042728bf880f3198c03c84e9872a0ed4440407991da0ecc2c7800507f2132c3318403071604bc274892311a201e444544e98b1e0ecc331838b080604bc00283b311b2174c4498079877a0efc5fc80bf0b062634274811502b2175403c88488cc7163c2008663076a0ecc49488d90cae1c8c45689030f060cac0fe88a904e203f457547dd8baa315460e47838d0e19f434183b90e650876195821d064d1abe3c1894c8cc7198c39089288cc723b42c783b30806198c5df83891bda1abc6f687750b7e17d42b987510a7e1d9a265c777144237fc265888b072a23920c4c56b03111f3e4b482708f0b1c8c1d987850f3a1dc42df8d1512611e762738ec9177d173e3b7874f165a173a3c2c7230eee0ecc6ba85cf0edd198e331876e8f070e246f686af8d5e1d9e04784a68423139c1d983ff020e2efc46c8bf9076a224c4768b6904210b8e273850105c6239c5fc88828eaf23b43a7874d0a7e255a37bc4e711a606d46c88bf90bea22042df86630ee5199e35782e50dc909b61da83b31e0e23b20c4c5bf0bc617d40c48a050ae609b22e7ce0f0b9d198e3a7874d0d52255a2f3c4e90a19174e51089308b9f1d3435484a68b1f0fe44a245558bbe18c2265c92b0eee383c3a6874f07121ab4265420d8afe0832284c18f0ada178a282c6630fc10fe61d083f8898721ac1bb87b487f30fe446144b3971a24fa256c005128d0fe61cb83f911d9123e3878cfe87f30fe41d984b289071e143b74211864e0cac1098374836307e438341ab8e462a120d3c29b1c8d025e50c8892800b06ac24181a7017e1e0c05b800504be0454385865711b20f0406e8409149a0d2c04b82cb0bcd02de1ca88ec800b06ac43f82110e16001449c88ad170a02dc1d981b107160e245ab8229056e003c3a881470b4a2e8a05bc483017e069c08a83a3016d06c619581aa812f1c2c3b080970ec502de204826b05e22a5421981b10de61cd439b80b70c6d06c63858683152a10cc0d887610ec63be43b34483912606ac385800510fe16a44f583cf065608a4007813f1c310f3e0b48c6d06550e4616b8760812f067c04b433d8b9e32ec31c8d350c69098e284816883570e4413182110e1600142f4887f0e7e230c0628939112619bc2d481ab179e0504508833c835706ac44943bb860e04e409e800f13fe37ea19ec55d018a1d8c5b88a891c0e315463884350b1e184c68f883684c73afc46142118e16084428242618ec21d8c16b883284231c2c002862d112a0e7c44983b9035716a43a841878986061a071cce10c89001e72088d88003247449c88c10776000443b800710fe038c4568893039e16a44e0879d1185038e1dd88c1000e21dc1cf88ad00d3270446140078e1600042f4868310fe1cfc07188d9000e1d843b286f70de61cd439b8739067a0cec3db823700d20ebc1038acd0c7202e44af406982fa1fd43f8878f102203942e940078e161a0c43f80e311b2084439f80070dee1bcc39a87370e720cec11d881d0dae10cc42986390fe6081c1d740078e161a0c46c821100d20c241038d2b159a068c15d82370172141c00386ff10b6184c36b40698e161a0c3b185bf0d9e00042f480e310ee21fc46c82110e7e01a449f890f118612b444985550a46073c2d486050cce05941198bb1140e120c247866a80d31c2c3418261042210b40348a4b0355098611d8c9305e20aec19d8c2d075e080418a8c5883571b5c42a885310ba20543f98461075e291451f83cf0f31038e00088770e161a0c2f481ab11b2084407187610eca1bdc3798737067a0cec3db817d04761eac42188390ba5038e130870b0d0606ac37b86f30e6a0cf419d87b7047608dc36b885d10b61e64071800684c31c2c13087630b7e098c256c93f121e24a42aa875684c71c2c34187630356139c2e88c4d08120bc403687a710b61b5c30987b718961bfa034c70b0d0610b43b08a4b0ec608440348b29142e) (ReplayFast.packedGroup 6 0x237e5ce88928baf175c498488191920c1c44048dd8b9630bc2fa48d78a8a14da326c0bd19010b7e32682de8b8b19342e246b18c9a1ac2333c64d0ccd082e105893e89d313a449f486b90d624fa111c223127d1a2e345893e832b065449f418b8c9a062a46aceef127d16ee2dd893e91a727a449f48d199e624fa1abc357127d2306326896291532eb449f40ff81fe24fa375c6eb127d2086410893e851b0a3449f409f8c9a027a444c64d1c29220e518893e90bf27b449f485d94ea24fa427cbdb127d213652e893e9093304c49f4837993224fa419cbf1127d20463268b188fe3298449f47e193c624fa12bc257127d1986330893e849b093449f425584aa24fa231c463127d197e32f893e8dbb1b7449f46278c4e24fa128c251127d197632e893e8e3f1c7c49f47258e4a24fa346c68d127d1c9e393893e8d131a2449f425d8c9a0972335c66b127d19a6334893e8cdb19b449f46e38c9a1b8a3efc64d129518ae326862a8c4b189449f44698c9a11a2349c64d0d251a46326869088cf193423346958c9a1a52395c64d0e551f761f085d28c7f108420f82ff06e515ee2bd85e6885318fc1954239885208e23e3c27100fe09ca3cec7210ef226ea3c4c03b16c1173e01d870914de173c13942d581c21c44562833f05aa08fc5f2434d83660d323c2cb95003a18d23bbc0c119891dbe0d985f88eaf1de43a7448386da120c20f830513a11cf64bd800e8dbf014c07c86df138e25c2398c72307ce1de43b8472f86c6106c1778ac101ea048c563834e8def2ea451489708dd30f6c1c446e5839a0db4029854d025904664b88119138d02362a9808c8527014c1b6829289b3276426c8c748dc301e440f419d8b06067236fc54d162d1b66212841f06062742369c36d09051aee42881648d5f351418b829d02b60b12353c4f30a8e146a332c7310aee1d1a010c0210131198e39c89988c5f1b5c42e85c30b961e0440e85850bf206cc3cc43cf8bc60f3a30fc141137d06960d28df4833703740cd810e8b9f0b2c3d744738b061c4405f8115021e26b460b8ad10bea173c239808101ba005c2558439100e20443d287890baa0f4436946179c0a09dc1388035046e338a2e9c7210edd06760ce85f48b9f160c55e45c59c820e2c1c48657013e36fa2c7c425083e0f944e1457f81aa29f2156cac100ea017c15686ba8abf0f2c38b83110e5a2dbc11b83830ec21a8c2af4575846e157e31782988aab0c5c0b345339822334a296cbe50a5d141626985f289ff2d546454087836600d42fc808704ed12b631d8d1916ed0d16343870f047e116c1a2826d0b82196c2e486fb0c32185c717833f05b20394256404b8c36012a274c61f1515136e2b68ab88997011418587390dfd130e27d80f30a7912b670689970f4e133c3c5803308f5120e212841d03ae2742131c14104c5120619f833b02f603aa23fc73917d111de01b81b30225112e05e84e087f3355c31c43dd81c2139c2968805067e2b1411b823f047605fc5f2845f006a34cc40943bb86221b6c72a438581862ee21bbc67f0abd0dd639786e886e3148427b8eb886a3171c297434393a214fa18bcd45053a0f72180cc4713250b8e295852901ce2f92157c75f0eca0b3467c4297876a326a081c185020509ee0be87d884db1c3c22d867b0cb109ae1ad835084cb081c13b425382e63a72105c4f30a8a11fa0d6c4b10c69067e6f986d88313038449540df8b36374a06bc4f5094d023e36081ac80f3082c6a44005895a023c00287e111d900160028c3b011e23b2002c0df181209ec06f8c09033e0cbc047873f00f224c447682e30f06001405980c306562a9c2048c3d03fa24e417880db0a0e112c06b85f50bf2142c089817d1569023e06f818907e21c8c2e7877704f6037c0c483f1011e1c8c2e7879d0cca24a2047c3f11bda2f3c0478b511d061d420c4c19f031237420cfc19f036a24c460480de833f062403c840911b2230c3ec8ad913aa094c06e8a4d08ed06261ff81070439037e0c487de81af02cc13582650076141c06b80db0bea17e428585c5095632ec26a8637105617843c78297062e07b206dc57f0aea120206bc7a50f4e213c3c5831718e618546418e46800b06d403c840905e2028c61e8a8f021e0014273870f136a037c06d8c550f4a1e64403873d10bd00160da810f151e01e420482f1014630f4002884d04da035c352819f0afe17dc26a882b10521e3c62d8e4884db305c547826d0f561e942758843104e1f720c4c1890dda25120c4c3ff020e0d0c18d83a103123a7c1bb82af1266094c70f8aef0f690abe1a1831b07fe041c0c483771d3e0e8406282af07e228a45a88a3b0f6a37b41c58959094e03546bc85a70bb20eec53e8910855f0d0c18d81891d3e0ffc70f8253861203140228253040a2762129c079187a323a0c4c34307420ffc18d8079020e062449981b51c4239fc17780d504a61c8c1f88a2910d62d9c6fd8bfb0905094e062831b00f20ffc0838e1f06e227544ec823303fa0aba0c4c25307e228a45a88a3b1bda2d9c4ac84a700be0622129c34307fe031470f825307ea0fcc4ec81fd0601094e1a1831b07fe041c1b88e1f00f22d9c10f806104a627541198a9f14350c0603a895906020e121a1c8c312060c1c1ff81070f420c9c1a18374879f0fcc1c482e50ee90efe68786368777)) (q (ReplayFast.packedGroup 6 0x24c22cbc597126116562ca89308b27164c49845ff8bfe24c22a1c5431261180e30189308a97152c49845498a9224c2300c6011261137626e89308bfb17f449845db8bb624c22eec5dd126117662ec89308bf717ec498459f8b3e24c22d3c5a7126116962d2893089af135c49845a38b4624c20e7c1cf1261074e0e989308b5316a449845518aa224c22d0c5a1126107560ea89308a9f153c49846c58d8a2122398c72508c619b223dc687007611ea370cd4d0b0a34a2365c6c311511aee6fc880089db1b8440d41a581c2069435d82bb103a1d0c27682e28d771d843af83d10e851ab630489a68c57110c2a989b68c1329bc2378be28abb25c41278a87138d155609e86ba858f0a9436082c68a671c9c6e041bb83ae06ea28cc443011a3a1c23445098f961c1a26fc85915820ac409c85548987118c26144c98a8a1f820c1c3611b060f6c536841f05fa060a260c971025510ae313840c88232dbc51f824701b2313a206c7270e0d0f7e6ae8ac8872327441c5432586da10444e182db81ea0d3a15bc41b071604e44e1424586ca088a105c3ff136236920fcc6af0c35061620f82db030a1ec20a2c39b03e623b2090c31b0c5a21c4090831b0c5a21c44ec88ad11120c6c3168871028a18445f64145819a22b4444831b0c5a21c403fc23f0612011419f8b3d02f629c45db82cd00fe38f2090c0c513b1010e22c84631c6224a2013c2a711da014447f8027008604840a289eb118507de3048930828b25140f98121928a051400784f702420e3c1c5829d056e0f7c206832b11860e94599889280b70034150805a808725140138327118623fc021800f03e70e940d6c3071125010e19388c3028a003427b8121128a1ad41c782b90f3a2514021894680a323b447f82a7004e05144b2874f149e251c12287050772014419286270242382a028c3b90c5a1c1430789650e161d3c15986b511860144007862b013604841c78a6d071623641d981ad12522acc43b820b13aa243c70d86350e162f3c15c855d15be15542df8893017a1d8c4ec81e30e6a10aa090c8450241014631681f303ee07e43138389172a2744208840f10e20a2c14480510d210916153894711da23fc0138145149e0ee44b2870b0e9e0acc31684c910ee09144618325072224a42e38aab11b222ac07084df07a20f4c297834d098211542358be489bf171c2f488ab01c20f441e9852f0a560d345f284e508d6156428c43258d6a2e540fe8325081e1362122c8770e1613641d989d107b601dc46c83091c461ddc4948245072113264b282b30d6a359c46184c91252137c37b88d889bf1ad40d683b309b30e2c5e78b571089132627984c90e0d06b638585c7108e039c4ea8a030eca08cc37986f50e6e1cd416b852908b2194c3358781103a19cc0d685f2899318b42a3872515ce1f7c3088d9e828b12945e78144888b359c461439189e60d0e3928706828b251c4a288a10d5a12940a2813d0156224c3ee89450d6a0c9c195836703fa1b0449c8b8509590516007805b860e0342021c57316ed009e47f802700861294004805b028a0342159c9310f823aea0a2c5af0289016e35a89451206230c4a3872d00b605142b98746828b37ac1a1405b957e2512021c02711fe251c021805b0711037e2628569094d016e48188c313a23bd4449805b1bd6037c26284a6808700244b2874f0dd223641c483b3081e27441ef8413064e230c0a288770086215a0a2c30900ee1c2c00889d5191e08cc54f88ac804f251c47f86ad099225943a787c10efa0e4455588c30d96129c0a284f5173a146c449851f004e008c222829d05661bdc26f855900ea21dc04c8729035202f460c8e7687231b2c3568965094e13d41c888931cae037a1c8c6ad12ca129c27a88d90e9e1df43e080110d6a14cc28f8939084e00a40138445053a0acc195890f1c36137c4618d470c6a22b4379861509b221dc05e839089b325c458989d1174d0e4638b81a9021e045406c803709b22b3c1c889d489931ab447f88f1099213146d044c98d5a37ac4e88ded0e610f3e4e880751402106a153c8ff11da0f8436685090ef21dec700838b0d5a0f844788b691bda04e425384c5099213041e7800f054e244a1e7c3e11bda37ac03a851f0e0613cc1e748f19126251415b832b0fbb0e94461450991fe380447f83e10a121dcc3b887b58cce1c7a284c8ff0f6a23fc1f089bf0ada16fc49885090fba0b945e782b3128a10840cc8d4512de224a3cec555157d1b3647f83e10d9a230c29f879d0eae1314741479d9c021e743dac2b3053a23e23cec9451c02247435a89310f3a224c15b8b7f0dea2fe453388768f3b0f8429f8e010c3e2d04398c4a709920a7448946cd923a23fc1f086b50d9a224c5b48731128a01c45ab800f00c2155409c8ac10f3a24c42c08b7f070e1bd40e68e0710ed1e760ea899e8e630f843bc853f0e9e131458146cd91fe0f8436688d901960e944a283b90ef21cc44948acd115a2bc46c888f08e631e742ef8bce8d9b23fc53686cd128a1cc42b68bce8d9b23fc51582b3145229b429f87230e7e23cc461835b0f6a2fd46c58b4316ea1b34250814891f325b44cf48f391fe2d5c514853f074a224c5ce8b691a8a129c00784c519691ed64df8e0106b61ed46bc82b71c8523c61b68877017e2ab2475c0f906c6049a473c45d18c5) (ReplayFast.packedGroup 6 0x92c2b985810aee161448e8e89064e1a7c1b486ff0ab225f2125c00307a20f4c1e085c70e222ddc2fa80850be61a6459784cf01c211e44cb414f8e5a171c2c4896f1dc22ddc2f9814f0d32133c12542f785fa25c2171c5c70f4a1e644cb882710321b4426a845f0bee0d440708b2e855f0dd45bb80850d72122213bc72d00060f441e985c70e22139c2c08333105a31ec247808517c9079600185c70e221c02046c033115a000c1e088ff00060ecc1e083cb011a0eac388887707a20f4c47685c703ca17cc042806d10b609bc48e80270ea2259434b86d7180e1bd467c84cf05c509be04284e70a1616dc17141e58ae607944498583123a07b6013875083cb0db40e6841b138604e40b24155933621bc1b38866810b02142fa40cf9ca62762019c3ab011a1cfc00183d107a60f042e3871100661a1c0678c750f4a01b45f282e31046209c42d8154819f00cc388808d0006171c48c8d4103ca301c37a852b066e033a0f2c0330b8e350448c87110006023433986cf03ca033e067826e83cb08cc19b8ce50cd5033e0fe86830ce60ee45c1803f8f961912019c03f0065032634c86d6807f171c38883ab011a1cfc00183d107960f0401f88911a820cdc11b8c770a5614bc37a84ef180e0324409885308be1b5c77085051b5a126c24e801d0f2d03263f9878b040a0ea201fc5c706660f441e983cb078231d43d287eb007e033c295852901ca0cdc17b8c2d04ea1e2c23881e50be617dc37f80c9165d033e3f9879509de377c1d4403f87a60f443d287eb0f360f045f28351066e0bdc01f40338e22171c00183330756023439f83d107a60f0413b8c750f4a01b4411882710b6033c19f827304e203940198be505c6055667f85c10dea301c36b849b092a13540aa40338b8e01b442d80330f160abc29486f50df2301c0f686a30dad0abe2e3852508e217cc2fb8b2f1ab2161c67c882f101a0aba067c00307a20f4c2e3871104ee023419b852b0a5e13bc0678be484ef171c48c883e819f000c1e883d30782033c13b8919194905562f981550bed125659785910be90eae046873f00060f441e983cb0782171c38880e1066614ac297834d067e13bc63a8be50fe612544b48a7d11ce02ec1d544958b8e0384388852f08b2000c199833f0466023429586f5180e1b3c33583d107a60d34036885b0fc61be4123c24703c619cc36b86990c6e24e424a88ac811b000c2e38711011a0384199852b0a5e0cfc37a8653180d023600185c70e220234380c23f0cfa144c11283338dfa0ccc2954225844a0cfa289c5c70df212c429442259c261c02046c08d00060f042e38c77076e0354112819111fe22b443b890f11260db402981cd024512c63798651180d0236197800307960f041d988ed115a1d54291872b08d2171c2588877123a009c0468751121e259438c84e5173d12c63aa872b0a2612c443b4513986a265447a44b186da0e241c5891d004e1ac45d887510e0e15cc2898dc90be90896112889910ce359c44f422591860c9c1b3899b10dd039e33d867501ce22b411287de81cf22e44348899116e023445f403d80a6154c09640039156171c388895114061d9452080e701ca1bd439b87350d9e0cec294823305ae1164329866b0f0219cc2f988550f4a01b41718cf90f361f8c258847d019e00f4001824690ab171c3888a030e6e1d9439a895101ce290419d82d70dea14a432987810be608cc36784590cd619cc42a8d411241021604285f290ab171c50187650dea1cd4294845f102a2152490ce3508f9246e17b82749123171c44889198b8e1f320eec2f3184907261b087c10b1e07740e489c3083914ce1b082510a65239e10280c113b10cb607080dd0f2a2b3c40a88e685a3312c3c8833b01b208dc3c5429b865a0e420f5c375079e1ae424f881f12ba1fa427481eb046e0a6c168833a89d31e3c65d8201062608dc0f643cf86ea31cc3a386f30c6a1edc4af425d89d2097446b83ce8fa708245e947c586122edc5ad833e8e970f6c5368e511b7d0c164e1830502720e422b0c5a10e9504c639c8311178e1e3c3e987c50ac20e64098491793a20e223bdc5c70ef51fbe11f87ee92270d9c20e841f1402270a0eecb1d03ba163a486c7cb106e2a94324490b8e4a118c58f47b58ee20e243da877292131c2c57f48fd897e16ca47dc1d5084123e639085d90ee1215642a86d68b4b16542d284a691e7110c2d18d7691e30da40934817902e210a46bc08b05111e2639284f30f11202640484369153109c53148a1818a0c8a444c5831591216607b812290931bec19a86588ad715ac383456f8ade1c1a423c00510ed206e26e81dd0c15089611283288f63269409341958a9e06523cec6890f9628d23c4c46311ad1df62d0874e88e706a423941fb8e2e07ea3bdc71314ad0b8e38e82e282e70ffc72e417182e605c233fc67f0f1105e638b81788abb0db42ae45198aa6146238cc7191cb51d0e2d78c0486a31c541a841bb86da06ea261c54d098511fe38b847e8cc71c5c33146df86c61b7a2c7c3610b1d17a62a98eb08aaf17a42ab455b8bd2156a2dcc5e90b7116d62f485b48b6717a42d945598bd21562271c5e909c517962f485e48bc717a42f1460b8c1624c2302c6051261181e30389308c1b183449841d983b224c20eec1dd1261070e0e18930838f071c49841c98392))) (q (q (ReplayFast.packedGroup 6 0x162c5e042518d0e319a0c2c1850839092e37484191a8a0b843a5423d8ef2383a113c4b70c69087e2d0854f06e2146a10ac6d5047a0f0c6ca86790ec907c6346824a83df170c39b825b1bf225e20efc59914b506ae2e3884e825b15443d841038e0613dc279810306a504ae2a189908233088446b8dc2822f150c50441058c4a1aca078c1fd03bd00a60ec88ba804b19ec487400b86ca002c13e812b050a045c1ab400b801603e416a400b804a04ac0d580f116c60464012810508d207bc1b281d7138600a4280812b001607c410a812d064a06ec1f18d9b05da1b8c251845709c61242096c12b042a07bc1b281d713860e4c1484119804a0d944d2812c804b04641cf8024823304ac10a811903de0d940eb89c30522041434889bd08360ecc1f383db125209444a34025823207bc1b281d713860a44082812b001e0d541138025091a1a420f7c365025609e416a8349049e25c420d4025804a218a01ec3e7128d00a601481ef0256087c01e41ef82560d940f789f71386075e1f282da807b0e7c0074029820a04ac1b283a90dbe11a4014891d0aa6267401e849103ae06ec58e84e3001e12ec5738a8483af041436f84690aa612441b2899d134a137458e828d0c022b9c14a41ab86ca0dea01ec365133a1a3c095827f050e109c22681f107e600f41f381aa807b1b7c082812b03fa00f40eb8971163a0bb43678389134e24f449288e90e72301a01ec36500790fce1b283f2805311a4014891d0aa617a41f981bb092212ec27143a988520e7c1d4800e8853041409582270d210fce4d2855102590ea6095821507250e7e07882d487271a44082437b938e130216ac365138e25c4091427d82560d9413e804d163a0d3a095c12b0b1e0bdc2ae428d86ca108c6a989c285071c3465e412b85aa093c095836501ea270c4b88349083504ae16a824f12e20d94146812b05060d5e0268355963a106a192c97106ca06ec58d42d586ca0c94144804d163a157420d428d82320d9414689c3064a03d41418122851b04641b2841b163a01341448349024509465fb88ec832324a448e88930322230a122c5650bc5084e54b890e820b04141b2872704a214cc1ab88ed05aa24a4122884d06aa0ecc1f3804d01e2251c144873917ee084c3b088c30d9e0c2c146860f0dfe139c48e855103750b5612883650ced04161b2870d0e1e094433b89288123148425c806f012204b4092897b0d4e0d8c08242638b421d420ecc37b04c624720dbc3a1128a0dec48e83ff073e0e4c44981b711da23644c98985179e0b5461a41c783b2071c03a437b9d1e001443b837b0752251c1cf8893036e236476b8ebe8753001428083ff0eaa000461a862d073e224c2d48c2286f70e7c1a8c89305c73af45e7874c85ab0fc46f641b79d7e0e7c44981b700ce3a3a157c1cf0c35098e1c9839f074223b44498263128906de747839311da24e41cf8893060e098c48e800510ee00044a3826f001e06dc03082af0ecd098e4c285af04c62f3a157c6cb172e087c090427781aa1f62137cb6914460fcc1fa81cb1665093636e89468497189c1268730848f012409242258a321f7a0f2c4f5094203841e0837b0e360ce422c82330ca610a4335404b8e6a2032001c0e7022212541d2804b000605560e688928007000c1e088fe8097171c073808d0222041c24a83a500060f041e983d102be15cc0aa804b110905562e3800307820f4c1e880e70222041c24a83a502be02342b983cb07661d543bf8421029f224c26f88ec8223039c388800307a20f4c2e3814f1b4e0e94367815503ca21cc070834d04de202c295852f00da044411986f908b2194c3f1885b04be091c33541e5829e02342e3847908da09da0aac8770e22039c2e3814f1b4e0e94001852301c209bc295846b049613942ac8d24829f039c388808d00060f441e985c70a4621e4070880508960d34405852b0a5e247c03684e50dea216c603826f0ca611ac2ac851b1b461a5c36b40e791860c9c2e3800307820f2c1e9808d1186053c07381e507a20ecc3888da704de08941a885c1066e055447f836910da21941958b69130e21d415786830b0a224417142258e22171c6d3800306661cb407388c3029e0f2c1e08225010a16142bb82d50a4a1bfc258869f1946117a16ac33f0ca6117c40987f3074d09be2e380e1069a089429741e58e2224041938aa906d222bc43c80e1069a14bc19982d481cf230c0a7808d00060f441e983c10b8e1c44073858912020c9c1b4836710f222bc07081e5069a14b2073c8c30e22023400183c10b8e17d40d480e71b4e24046b3887881cf000c1e985c70e22230c1e880850f4a209c2fa81a90be609bc291814f011a0f0411283510a52170419b86f909aa126c257878116ee11a40f28659120221e41b480e6844b171c19983d107a62f94289864f0ca60892137c7110b8e000c19983d107a6139c2c1848f04de142c04285f3096212ac580414f80060f441e987110752053c24ac08d128911b62478b2908da17ca0a7c5c7029e369a23cc8050b0221e2088c7110b8e000c199808d07a6247c451887304961a1c01d80e10222044c1a6852b067e17c4277847d003625a21d5c3691c9d0ea604685c707521c446d389448753000c1e588ed0eaa02343bf894500060f0447f875908d60ecc2e385230e22244c45681e50666) (ReplayFast.packedGroup 6 0x230a228c91d0aa223fc4d288f1118510fe4d08b7d12011006388831114e608fc19f8b6f052e037c200839d0766251c36788ff16fa1dcc2ec85dd158223ec43280e1111510061ce831114e60ecc06f86cf047e19f409a8401080a09144494405852e23fa200cca7134a2df4194c7730bba09fe5608420826b08fc5b7894682170ed450e40df8216020406f854b0e2209fc09a86f30b7e17643af894685cb1d343a78595179d037e172889501be0ca4494405780ae008c4db8e168653020408583a111fe269419483bd923a0e941d5c071070e0d161cd814e865319f40858711047e0ca425e89390102243c4798abe82432d543248e170432278206fc94502420eac47f808104fe1bec308893914e60a5c1d983c111da317c1c5874f0e9a36ec06f41218102097c0ec88ff0f820acc48e8121087e24e2194c45b0cb501fe103801900fd07ce390894681cb0da44c38328810308fc33e871112ea09fc32d8d3d02f618640f983bd01020d14072852708020bcc20287a5114d100661682750f1e35043ca40818cfa34f40f9823f12ea1c4432d83bd078205ec11f867d080602043d5879910862064211845d08e2100413a408183ba020401c8423102e1172211ce910bed07ce33e8d3d047e25d40bd81f303fa10ea0f9c2e504fe1be4307867d1a7a08fc4ba817b02160ecc11f867d04be10ec47f81f311da0d044a38423073a0e6c4498245118507ce47f837914ce230c1908451128a07cc1d28ad3112624740e68555004e385c00744518d8e301432286490ae61a542868443123910ee13887c7086f0b346524423886e25121d5c4450215091653383ab03fa3122107c7790eae0da420f841d12e2071452c8244821708fc33e897510ee1c44107865b16f609fc30c8d3d05ca18b4085420f847e19f40708974821719f411f82ab059a0374085845d102620643c58799005e0064629410b859a037411f867d0cfe083c0858ca5080a2a3a107c083151e006457d87d50642083a17ec11712510b9625e893885570ddc6168cc68217042c0848019196e0b34567428186f62002066c0cd196109a658e841c81db10cc58780ec81a30aac06842678b42098c03586b50d86129c31a842703bd08f651983e10ef208f429f8cd10e9d071e2a785a11b6d0656386845083031a3c110829282f307446a2829d122d05c60388b7f09be1ad435783868113172c1e986a502f205c40c0404b9706012c0ec88948097108c119823f0ce610ec7558195123a139c3e586830d0e1c441348267046e08ec47f804b0e3e19b433484590dba0a040e38581091e2ca42df85c900862c34569887701aa039400d89710f2e25a44078077087227e403a84a9096a13440cb84a7011204ec6268892838f0a0436e871f11fe2df40218877038e26f417e84a68097139c3888233128e1cb40258a3f161a31dc476845908be1744335881317ca1b3c03b876106621bfc30e86970dce0b9448b41958f9628d44ee845708ca251c0018195118611a61cd802688cb1f2c4ee8a35054e08ac655445783b208ac461404b8e5a1c4419b83350ec21bfc02586d70c3a214a049c0e11a62024a21dceab047e108c4a2843b0006234c46181d911fe112e214843f8e9a1afc2d2874e887708fc21d88d3118510ee4a381d9086f35a447f4429988a000c3e04423970608cc11f86870ff9071e4de81c7087e135c24c860b0bba27ca17ecb7d0bae0bf2208c627001d0fce4d28b7d08450f9e28e851b084e15cc69043cf9bf202143d343b18e2e0f4c63a89691a590e7e342842d1c0a0a36146850a83ef13340fb434d810a37e424442fd90362c52175c5811c0619941e742e785d60b9c334419186da06444b883e905fa10720e4c369134a1f0420f4191883e10941f589c2830703541a6416186c20bfc11086c7180a370c0b08c9082930e7c0c1836107b614cc2e281c90dd21ac40a4824b06f20ffc5a88191075325940f6414986c20f6c536818304961ca45a18b750ade05221cfcc0505fe08846e184c707b60c747414393969210ea1c0c5c319dd0dee16c846486e316a460242b7800624a2125c36104960f6c15b40e79162039c45d416f8a3e05bc2904365800623221abc051130908363e088fa82df13cc2ac40b1864202c41df86370b0a32ea099c1a90b0603141848473159a1ddc02040a592ba209405287c9070222940b781328347068c06288a10406179c701820d12b90d5627c84fb14d6034217bc2f709050d262a485d911f2206c4fc42e183420f4c170401f884e007a199c58915790cb661f8333067d0c963418711047e12f45f18b7b08ba204c168878b18960b64100833f0f8e0cb2122c07307d2174c122877285db12945e7427d8f1609f216ec4f30e4a0b720f4c6a1101907861de86ee834f1e7c3c581e103d2276203cc309101627540bd87a70f2a1f943c58079034d0b8606e81790b96060200bc4370036005c08a42db8b521d3a000c00500010b563e0875284ef09dc091429583420ec201bc3750e8e1ae4412401f85ae1a0400f8be708fa11d401b86530f5d04c65b782d7147e036418887770e221b6c56689d903c604c43688410852316fc38c428d8df213ac43e833c8033004c00c8272850f0c545c542358b16184431a87b70e8208d419e428585de09d213fc7110cfa260211ac315046909f663a8c8e84f3)) (q (ReplayFast.packedGroup 6 0xffc00a8073128a007c0ea87c11362109200fc073128a013443b83ff003e23b40a488d906120d5c48e80c50646007c0fe88ed00e6251417f8ab1063a129c0a0859d062e186a00fc04d10ee01044a38073128a0ffc38580151856029446c8b6f08fe198c119801f03fa0c844d8813105120a2c49c83b90d1e046417a8054803f02344948b6f13b2031448e87430b5e13cc57289390a3e007c48740a58616013443b8073128a00545c381611272045419180c5123a16bc05284130206147c21389a7044504561ff804d10ee01044a38073128a26c41bc801503fa0c8408a841b19220ecc58e83e507c62f3c5fb805f055a24a4160872909f206c208ac1991a8a043c06a89c680e70054039894316a501ce039891d00821cfc0268877002a1dfc2d181d5073623b4125816511b204e44e181cd083502961ff89b1146e106a039c0410e7e00541cd88ed12861dfc0ea8172808300540268877008201cc48e800511fe0294461820b0eaa31140b98944814b013443b8073123a001408a4073831a005405288ed07c201ca052cec3128a029465540418082251405288c303b223fc6a283e903b223fc00a807316a5045655488fe814b00541934041825a1d5400a88ff188e35141f48b46802b013443b818d06ce0d8446188d9061204ec48e80a5128a005420b81a30e9d00560528945008223b40c683671186013443b813b123a03141b088d90612097c19181a7128e28fc5b7847f0cc603640f181310f0e24e400a801d06e22f7c08a41a7831a0d9c02680a5128a0d843bc863f031a02944a283671186013443b813b123a0d8446c830913f22dcc0d1c5730b5216c42ce84a70d2e36ec0d18938814b0104476818d06ce32aa020c18d06ce230c02688770276247406283ff008205cc0ea81710dea2b4a020c18d128a02941828040814b06341ff840f16d202943a481ba814b063420b861a808325140c683671186013443b813b123a03141b088d906120c8c12f80a5041a10840cc8ad9002a364402040a5928a03141848323008a05341d983e113a2388c3ec833b128e01dc49480dd03c6071460b80a50ec2079c16b87531b0215cc0d340a5818a1bd439a850f18aa007405241e78ec616fc3188bce838b19bc130413b8276063418281c4839b0ecc71182fc838b0ffc1bc8027037621440fc41bb860e0be209dc18d06ce230c022836111b20ffc47681bb06021ce41e582e30852105c4948763130a16fc27985af0e7e1ecc5e78adf027604fc7458ae1111d06ee0c68367036f230c0f488ec831b23fc096c1d90f42230a026c04d06d60db4093c8c30237076447f404d825223fc0e6811b128a01343e085a91656107c0b2818d1385013609488ff001623643888127023603444a28191128e023449486e5121e151c48e8309039a041c0a68e61076609dc3ec89d50a6200b402689d111da1ce423f8c2b0cc60b5c4d9838303ce1a8c5f382990fce1fa440a8239093d046e09488ff001623640e681270e7e270446189b11cc22cac1d9827702e6046c026891d13f21dfc096412983b20342093c129039e049c06a806903b223fc00588d90fb20ecc7304179836e230a094c179024e03540dd88d9001604a20ddc0d103b223fc4d88c1b0fb105e60e6812991fe06dc068c327118501ce1ff89b102f2106a006c5af0b3216ac2d08073001a0344253407386da13cc2a381bb00e6274412280530ff61214094407386da01cc0e285bc848b151c2f2807500e613cc5d080f314d20e3415484a6841f0bdc36941918ef206420e4c2d705b227520c4c17f04f501fe11f807f159904d60a2800e82170c4411f867d0e220a5c6498a7307660f24085810d026a062420281c91126091446181e9873625120e4c10701be1b3c3bc87730b7e36440af4189852e23fc3888c93047e2dbc188833f14e60f24085810d020e07242c1818907320e7409a83b3052e037c36781e9118a310c3b985bf1ca507a61888a73021604341ce81350766083c4a241c9826a0434085831114e60ecc1cc81c9080a083c3bc8995117107261ce8297118a359c4804189955a305c286884b0f7a1eec3d588410baa0212086c23f16de251c086887680fb2cbc03e808304e90436388867d047e042c1888a7307920ecc19f8c93052e037c36781890ee616fc086823f079217dc73381e900da1e943f6882709aa00ec48d41898e2208fc188833f01c229cc1d980df0d9e06242df89290e421dd20c4c10b0e2208fc1888a7307920cfc5b78c93052e311c0c485f5162219f41888a73021607a473385f50e2208fc19f80e116f6324c06f89450aee07220f4c0350f9a32da0e4c3c906220f1c4cb84f103d1062611f867d021b06cc086806d193a09d2085c31114e60ecc388823f067e2dbc14b80df0d9e10040e4810b128e1c44188833f16de10fc3b985d90312175c5198e0f1799042e1d9886f0216038421f88f911ed06260c48878839308fc5b7894701be1b3c14b823f16de0c44539840103920b6c4d283b3087e0ca216dc10b110a240421f82da83930e64200831114e60ecc11f8b6f076e042c4a481c9118d0ede200823f16de0a5c21f83b705ca24021dbc31114e60ecc06f86cf052e08fc5b78401087e1dcc2ec8711067e035422885bf0cfa269422b892b118a0edc1b4891107e626f41778cfa88af0c4453983b30392) (ReplayFast.packedGroup 6 0x18443db86930e7e005443b831b17c6042c22c88ed120600bc3f7890f006629cc70e8313062a149c3c7898d0fea0eba019c3b3142213641c48b570ea20a9414e800f108a34142538143097627cc249402f91da240c39f831b001a22b44948721005e0ecc1c48b570d62275c007402f94e63874189831518961e3c3dc87f501d60ebc0be819c803b24743e08c5f000223fa00ac91d000a23fc00a8945005e00746288939001a22b400288ff020e26bc3e08429021a11cc47680671125007600688ad0e1a19f4308801d11b22f0c028402f86560034456891d002a251400e88d90e2200cc5c189391c0a07f4028860f0df2012c02187250d6a24a441e802e80a300344568e05000a23fc31b86b514661d343a88043128e1f042b986fd09d60b840438617086e323a025c1fd001a22b448e8015128a007446c871100662e0c49c8e050e0e139402186b5107a00bc49484f9179d010e00288ff001a22b4519874d0ea2251c3e0857305c2380c286808712d2327c0294033923a00544a2801d11b2001447f87cb00660cac4c389d709fa24a44c184290e9900ce00688ad0e3e1c944a389290066112a00ac91d002a236400ec005155623fa00ac91d001a22b438880150cfa0074635839f085a08d200ec00d115a1c4411f867d16f6037c00e8a731c5e0ce4189865901c2037422e82ab10260b3c021878a803b00344568711047e19f406f82d9003a038406e8043064a31aa021c005014630b40418ca4803b08fc5bd833f0626007469885030f15007616c87ff1026001437d83110cb21174402875d02fe0f5a00ac91d000a23fc00688ad020e0054449804b03aa00742b9861b03790076025800d115a00744a3891d000a23fc00a88930e22041c028890f005e010c49486710a921c940ea832f09f61f8429b810101f616fc0b28ac115fe17ec1d988fa80a30034456891d073e31aa025c00d115a00744a3872d123a001447f8015112616045bf86b500a2243c1cf804b1272351411582fb121a0b22028c947020e044449487110b02003439688dd065e014428686fd106601a2028c107022224a42c08e030e5a0034456871111ba030c02980d5021234e412d85bf1106014449c8b8300d20c440f540539bee25a41d8833880971ad400688ad123a160439f839f12721f2c1158649121a058c0b5856911f9007648e8005002a224c388800d115a1d5438f804b121e3aac01d809300a624a4070880515f2044c0618175003a37dc4b483bb04ea0ce41668b5c803b20142df800511fe2df400e8bbc80a7247400688ad002a224c025890f0076024c755800511fe014c0ea8b7d0bb201cc217838508fa15cc0fb409381662bda039c00511fe2df42ec801d001a22b401d871100e601dc4fc88f880e7323c1d98253084225a4142401d862200744764053801a22b448e80151126012c487871f0b020e7c49c87cb0e0e014627d83468097001447f8711065e0034456846b008600bc494805100a6012c06e806913d62172034c5811c061c4400688ad000a24e45c18e0501da0bac19e8633010e25a421d8c8e80971604701800d115a0cfc119804b046e1ff449c8e051bee03b41ba895d052a25a2029cb7d0691014647f832f001a0c4447682a707c226fc700861f16d204e412c80ff094e0c1c560800f04522a0a017c0e107ba2c34189831508be024c4098af9005e1e2a00ac015123900761f087b4802b163405f8d630af6380c288839d0d6a109c00a87cb04910056388800d115a24e45c1843503d500360068945002a224c3d087dc801b005444987a1118601cc00e812d11fe14cc006887711b2014405e89b113b207f418e84e106f204cc1d4891c80a301cc09688ff003a00543e0805112521c941aa874f11a21692028c00d10ee04b447f82b3123a005444980bf0f823644556400d80d200340988944801b076447f800b11b20074039801511260034107891d0f8210a40658929135a109c3458821042624e200ec0d110ee01a408a894501a221dc0ec800d003a2472006c8ff00e6052446c820f085224a40c8837900a200343a8401d83b226c408a894501a221dc03988ff041e040c3e0814911b20db400a88930196160c4ec89ad0a1a07f400e8053121e2a6449c83b91b860b0c14e825c80a707f40ec89b101a221dc47f836d08d6014c0c08289127208cc1018cc88207076447f8115128a034443b8073041e1f0400a88930ce619ec081890f123a032c2c18ac903fa26c4149411582c204520b9cb7d128d058606889c110ed04c600a8abe81a3005444980d1128a1f740688945002a224c5548129874623fa08ac0150fba224a068c0d1025a251c03988ff047a04c2068c75501a201cc39f811507fe076400288c3123a0d7446c8995186a16841318a4f0f660ee45e787df0c220794494854304cd0456068807306f2005444988ff02920d9c46c88c3061202f409d8119123a01444d88751064622f44b240d181a2045448e8073025223fc0a488d9002a224c0988947023204ee3e082e4826323fc3668a328233000c099411580e604a447f814911b20de400a889300a20c9c3a888c312ca0c2405e89b106460a9453d4103844a0092039c7a100e6230a052cac51251023616a894480e700544498055873223b2026caab118501063918946803f18a41514015831a005455488c2802b)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc4c8853b0b7e1d7c6fc808500da122442d846b08ce0322109c1a9131102ce45780b301ba07f4103832b1189037601d80d901ba03841398213086225a2059c0e1125613cc06a89110092132202ec8af0d0637dc01a805d178609ca02ec0e101aa0cdc11f82d1102624ac05984611c1a2442014c02911ed008602e84c5097600841644103853a0e22049c10301250b3e09e838a858f017c03089d116ae003c09e8390858305ac0b281ad04f7018413d42af911a05aa113c253052905f61ff83b3078205f4458421f808e38620fbc4ab181d050e61b899481e313cc3fd82310f1207dc39284110ad502de0a1894501e202dc0d3821f1da21df400a851f0a360574301816a843f069c76883ff058d071e5258799104a2f9c4e685f90f5e194411340b7816e0ffc4a281a7120601ac0788455005e367453182c1038d05867688ae081e3251410f81a704c61ad42d0854f12720cac290816101e1087e4a2821f10ee0ffc0da82af131215cc16342af834e0ffc157839505990abe10f81a707fe0abc16788e5058e0ffc2d58599094e1894017840d04390b3e2a28a09121608c2157c939034e24a42a284f3055d0b3676882c7986e1d3a10fc1a70aa6011c1ff89eb039e087c2d582c1894e0bb461b874c855f0cac28e81fd055d0ade08081ce855f109c4d3425382ba05aa0f9c1d503e6094a156c8af01be236a155c243047a01d2146c041007a092a142c5450519045608a8760846302cc14287888297058c164823102950aa602f8166854f017c0b542a382ce0ac41c642a18aa2040428d42998b2626e214bc18d13710a56080852080630e4c4cb803100362f52149c15d172d0a3605987890326011c12e42898a7a0a160c9825c84f704f40074277827a371a0cbc3ef0272065a0d2c715034905360a685b484df05342dc416382c6224a0b3c167112505a60b4889282cb059444941c38386224a0e9c1d3112509ae2d48892837f06fc44941c18382224a02fc05f11250186030889283a3074444941cb8396224a032c0651125099e2d6889284c316c444941418282224a09cc139112504de09b889282b7056c449413f827e224a09ec13d112509763aa85e484b31d5437342538eda251a125c771128d09263b98946848f17744a3424587ea251a121c3eb128d08f61f4894684730fdc4a342358bbe251a119c769128d08961f8894684471c7c4a3421791ba0f3a044c7170111084e34385ce842318443c241e98e3a07a2107c70b0ebd08361e883fa84171c4c28940e584320392101c72d0ec107ee378884883f3154c12341cd8c4207320ebc36303ad07de39284c283e3003443841eb834e23d20f4c0e10659079e35f8a2e83cb007446141dd80720772035c5ab00d506161ad826b030a0d4a0bbc17713650416152810483c700ec5478113013a37920eac5d9128d05c61ff872d074a05c444941cf802a146a0b5c16b1125022e0458122839b1b0470b41c581fa13cc2b780ac83770e941a241b19256000c46d41af8b3a224a0d3c3ff0347000409341918e5a301a0c6c59b112506061e581fa822f040408b417f817e02f445c417d8e4e21ac1084175885a10cc21a8c568263000446181d9026104b646c8429125102060448081025a1d7459e41618d06010a0a1c1d9118504ce3e0874e8263230c4a28071123904b60af8df90daa1bcc1bd8764822b011438b88b082230adc46c410d97620e3a084c1ff046e276464f880a8207111c41040938e4a024a080c5a3112503fe0658c1681f7317c3be40ed83aa224a075c7c10ac10396150891706060b0a068c4430aa6277c072402f89ea00ba061c21517b102ce27984c881470bfc0c0409383e2130c00740838e8a2b2203cc73b10c101ce3aa877e80d3351c74d874680cf0a84007405b89a6094418c870880a7011446e80530a62170c1c082d9079e0214036878b1002216c03c82430dad014e40f8b9b008a237441783cf09da21ec3d440518a62170c35d404b843213fa024c683064a08fc3e94043801a22b2019c0150a3d00be481805b131500564f58015065500ae11482171316025200ac2291315001e2808001923a00540008007128a21dc00888ff10fe251c553800d115a24e45c1839711da00bc1d18893060e09bc019800f0d6a08a4030802b1a4100ce0e7830704de186c00785970b4e1d6a017c5730b1a0abc4494007800e23fc008cd6710ed001e4a2858110ee0034456887f128e001c553893907460e5c44988ed060e09bc007801104520184146802b884e10b40158049121d001e00688ad0b0219cc341867d17061a1c3e5873304562d543238427165232544944001923a0074003801510ee000439f800d115a1e0c6b3832711fe0d7c46c874d0ea21c4461a85730e3e240c1fe809b154e0cac49c81fd1db6243c261892909ce2ab45948a1712a6006c01788ed04de224c0d7894f0bf232ec31b85e10d361a7437f84e91056135422083310f8d00be18883b5088220e2000c91d000e005443b800d115a1ad43c186c707722f3c6b388ff0002251c38f867109fa225c195401d800e1cfc00a8877123a359c47f801d128e00043d987510b4a16a4449839511da08ac48682c6803b2efc1724007800e31ac3a686b517862e52003c01510ee001c6b388fe800f005443b800718d618b400e83ff186a0034456867d123a) (ReplayFast.packedGroup 6 0x6a44b78589073a32345488bd7021e1a940fb86b909aa20a43d187c300b205640508d84805b1a0c00088ed0a02076c1c48103071600bc4818b5705c60614152800f108a0c9c195809b0536129c20a841703fa0ad403b84a90132037431c802d1aaa08dc139414b800a004c62880130656010c00280130002052c476810b002a24e434181fd0446061438386390c4a109c28f815b831a099c253414b83b60e2c09e8670826b063408cc56d02c9020e1b388ac8023004c00880048027004c4614021932e1e9c404837e8027004c1d28232802708cc0028013073623b4010830c802708cc009893901060012060c15b071902c606080b08107041c021825f040e1a0c1b9839b010600e418288ec807323b448e828d0572019425340218606095c476401b83960c0c0e98ac0802708cc002801311860e9443b839b11da076c1584013808608cc12f8005002621a41b983a5007a0e6c43681ad14da095c183813d0606017c0e8800f004205aa009c2330fba230c49c8233008600141b1839b02aa0ffc46c807f002610544768387123a0194013824d0232063425340139272010c05382330d0600141b188d900fe081c0fa83230736055409a80130c760efc00d85730b020bd40a78b30802724e41198043040e1a0c191839b000a097c1ff86b5029610841778ac1029e09c4132816d121e01c411d801300722d7417a414b800a076c155823d0816052c02f84a512d504d611181550e7e23b40ed824b08420b3c560814f026a064c0fc813080ff081c34186ad00fd0c360ed830508350c1e1c5838902822c12182c1d104ad0be60aa83aa85db1a0c12f8bd70166043a119c233128a0bb400042f593aa14d43ec423384662514176c00505af31144ca4287840e0a1a15fcd611c960c8c6468ce90df60c341fc42338466230c49c8043014e081c143891c846708cc4a2424386162e6c1f64233800a31141a84229997618da0a5c00503b6090c1558ac100be052a112c1c105ad074e15581c1083d072e20e842503a20aaa0e1cb5d0f221e9a0dfc1cb037e01d2058c0b11c11001600680050085051e06281c2800b08cc0838229014e23fc00281eb02f2087415f806b072a23b448182b903a6089400784a7028e0e2a168c6831152351a119c8ff045224e417a81eb05f21a0c03582bf10ee390400a88d9072a23b44ca832b030a07f431c842714c600cc667851d1746243c119860911a90afe0358ed100661d4419582ed057e17bc16884a685f323fc0bc80a6851b089417c424d849a0412143c0cb1111046608c8286845308a44a2424580761af4128422991fe0e8c12288ff014e041c0bc821d065627ac114800f051a1bb206ec6830076037408941f78cca17e41ba81f71a410c0633283bf0c7618dc2c286131692005a17ec1b50d0600140ec803b151e044c06c80dd0412034a17cc141071509164a2824510ed0a3611282ce848b091447f81a3051a1bb208fc1cf0aa6005428f83271206047c0328454851b00bc193867107460472122c8ff0346091414683a30fae089408c82b907160194172c141094d09161b787d7048a0a360ec8868848b0e8c08c81ad048a095c02f8163027a3a8442b41858c1e184411187068233072c12b40a7814e04640b982e48233003408c8944814b029446c411980860464053817305f20a34053817302320be40c288c3014e046417c8173007a091c56082fc85f3029c0b982f90602092436788d901be088c125430182e6091c56084210bfe17f417e88c3039e000217ec3a505450be649c80a711b20aac03b81db07661a0c1ff871111da0c4436d8c93194a322464742f78002230a08cc877014e04640ea88d8855303d46ee42a381da108208cc945014e046443b8173134a0da415441198fba0cbc08c8001014e0cbc08c80ed02e60a8c21088c302620d12151c0ed055604c415341d582e626941b1803d083d046605380ed04a605cc08c83730c7e0a8c21241198202029c07681730aa2046414a860d02ca121c0ea426986c609a215bc6570439095e12282f6814f029c12b80a703461df44a2425798be2512053c8ff0746029a11cc1e51189074e1128b568387081c34183df0d6a392a053c939056e23fc42381eb0202049c0e7821d04a600cc195854f0082070c0e9842702ba07f42f7807502d2269c053823904ae0d6217bc10300e9020e06288a101062de215bc2f503d6154415b812685eb14040d14287848a040c143816a83ab181c09281d517610ae61128b5080cf017c0b58163028204f42d98acb0042019a158c15508362b0409c838d0562058a154c425083e0a8e1218ac0851f0bfc1b0841a84f704e4151422782ca09ec0b541198202154411340458c9a02f402281190b062fe45648ad111ba0a3a0cec6ab0d5212ca0b3c1410552059c4e882b90719062603d81890339048e0aa816b0246058c0d78a7e85d725a413a820d841a3292171c2490712092c333822284a70adc08080330a9e094a032c26700ca05aa04bc09707210b6e38880e1067d061601e8041030909a660681c103a22b0413442d783a201d208ec009027a268c13b811d052e147421e8d9c848b09141644103941e040a168c13f02d10b2609c838a850f017c03a40198cfa08fc14380190592117432c86fb0c323332164c8131032312c3df8480819323741a6406d91ba)) (q (ReplayFast.packedGroup 6 0x442df85c70bd6118423d808d91761e2445b4069810a2514034804280a724e4002801107361cb45bb83750d72014a034c8d90182001438580131272004434183ff000601a41a0823f097a01243e98b7b04a21b4404682010aee16144ae4069802601a4002870b127200441708683079611fc5b78a3f0cc6324c298823701b218bc2af86b70c261e34104863680d323b41ff8013020e030412f80610ae6036a030c3ff029e018401380a080c305ac0b2806900c204f41fe837281830014009893900221a0c1038d6111b2239c01680870aee16143a28228814307040e88ac113a201d414e80c10589004e0a98013005603340508872819b057c009c877002624e4066802b025e233c07b88b900fe010a066c8770086004c49c80cd11b6359c03f88c4819b004c0ae88d90216359c06688b282bb24e403f88d8802700ac0098877025e2472009c01302ba057c050c879155621a41cd886d07b62d4405081c103a228a403a415f8022056c002415d802600ac008800510e6056e03982688027004c0a9c08510ee04be768815502d604bc0ae8a631c3104be7688553043d03de0158d6710e502860ad81ca8027004c0214079831a147a009c01310ed01a60c9841a802701e449c86830022001438583ff00560554034891f11b624ac6b3854709e61c9400988c503022444157857302da1f140448459075a08ec70687ab0fed01a603c88d9010a01a41ff8011000a1cb40aa870b019a036c2b9858502ca047c09788b3195e11fc35180a081b724e400880050e162ddc1ba808d0d720282066c15507fe0de4046857305810236002872d00221c2c49c8b7706ea0e9c35c87f70fe6054c3c94069927200140088683010a0e6c396815507fe023423580cd11ca151c279872505ba01a4157816d07a60f4435b86b90e8a11640af8e0d17b103360aa82c102aa001439689390ae62ddc1ba86b900220014385892900e6151c39282dd00da0ecc07b827e8173154c2a38906811b0044002890f01e224a2042c02b123901e6008800500062362015c5010346140402180b9005614040428043034e023400381a5000a1ce43858939002214040218683034e0bdc0f880cd0616061419180db0a0e07bc285807902e9069643b86f711d905de28082f680571404021802b0173069417b402b8a02021402181a711b200ac046c08d05ed00ae0088043000a000c38580b90e72324c23f83cb147e0d04298817700561a8c65740b98a02010c49c80b9159a0bda05cc50105ee001400880030e1624e4280808500861a0c0d380cd01720eb43fa819b8f76066c3c741a592720a1c008419b846e0c4c2404185861e02e41914085810a00442c0850105ee00040f8887b10ed054e2e18216828f08343e74085808614040d388ff0a02051c0428151874a0bda042c1070a02069c0aa8269075602120a3c00500221cfc0394133802200147298d5b0b862e045ff40858022001438589390e5a160446e8b770d721adc28081a711b202141d38341014102160088581000a14040d387f70ff21e4c3e885c304b602140dc412984f62b0200ec00111710046008801d123900ae0028b6f08fe15d4657401d825200ac0768011034e007439f813105ee04660dd8386817f04c40de401d928a02fc01580ed002224e43e0801d04d60b540f886b5179e20f448789bd0232181a05fc9390086004443b89450f82051c0f2408d9272081c3418e0504862282015c011123a00ac3ee8133002224e443b80bf0086023411c8207159102360998877008624e434180bf025200442b982391c961ad40464133802200043ee8043002208e449c8129134a032c02a8acd17522362094c011034500ae0008011805600440808129023e049a094c1290056010c49c86830022040410e8015065600cc0fe8427134e18e4393860f0e0d04a60158126802300440158128814b1c2c1e686d504050046008802b82a200ac4d28101058204cc5a980a482a304cc0158d670fb904e6440800e817703b4080816b02ca017c09c837313a22b0420d402b808624e434181d302660294015854f03ee00540e7829907ce14742cf843d0d6a109c1ce821b11da00143858ba3020a0ecc0c240a583da230a015c1d3009a21dc46c81f7008624e400281330e5a0ffc0158543017615cc1ba87470d720cac0fe815102a6243c01d825102260cd419b80a482a324e434180050e1631e40cd820d03f21c2453881a4817700ac2a181f7008604cc11380150066109c05d80af12721a0c002872d12060cac22a81fd095212b431c89a70d6e1be430a879712ba20642be81510ac6173448384611941089e02183ff18f2066c11341f983f2241a113c1f9121d00ae0fb802b065507e649c8683000a1c2c1068c89007629f406c82ea83ef074c46141f5867e0ce418a83b083db03b412941d382660e6c1d2810101da23b40a28226839701941728164833b2b3446c4193854e27420c2c6cf040505b658f8159851214da0a5c4b3033a1cc4174825882670acc4a240dd92520a1448740a7821623ba041c083064d02861e58c9308fe14c440e4099884a10740e889d080ef09ac09940599da207b2016c70b06120424473827c802708c409a87888023001405b88fe800b24e405380050466004c008804302960ccc26681a912de16fc1ce8c8d005a3142017c6830666) (ReplayFast.packedGroup 6 0x1f6c00240878d820012042c6470009020e31e800480ff08bc002406d802210e2035c6c9000901a6224800480bb1904002405b889e001202cc6430009014e322800480a31924002404d8c960012024c6230009011e3108004806f110c00240338d1e0012017c18f04b900ae4d28551020205944bd82c109b602443024029800a1f2c3ce8689029500764618015954e0012009c0831131004631680058022001400983a3016d004604288ff002200540268013002f1bdc02a401191b2004c00e8043000a004449c8207074a015400a8107000601fc4ec80c7016a00a4015806b1252001400880030172011c27980170a3a025414984a68057001400880031256005c48840298026055c002870b002224e43418d5b0112134c0a3401d802a0044002801d116a232c00188f702861a9c27985470a3a12fc009801104de15a45598670803b111400a4017802203c400240159272004c0158011002a005c0f588731ae206a41d2891f0732238c00e88cf0292228c71c802e803b007449c4017802a004c0088005002e00a40a18d6e805300a4009804300aa0f6c5a88877002624e434180bd1c961ad4245402f840e0afa014cef5002500765668042802f21dc00a8013127202f40ce8042802b23fc026802b123a21dc02180171186005446c823f003a00865e18250803b004400289390006012200ac01d002a2364002870b002224e41708003002606a401d811301aa2a440578c8d0d0624a417587251dc238342df8cb8803b236400880050006004406e8004802f0044002870b1272004c0158017123e21e448088db118a06a455488af05c21a0c64682ed015e01744b480b303e9005e00980110b12001449c804316ee1adc35c88771272004400280130e161a0c2c4872d005606a40178c8d0bf215e446e80af12ba080402d8132802700ac00981eb00220014166801703b2014200bc03700260074019800500a2016449c80210cea18440288037002600740088005005621dc0da8b9516ee15dc2c282110c6a005c014803b1af60804089809d01a500a60108013003a0014019805110ee00440da803716ee15dc2c289390cea08443088635002e11ac233872d1b2a22b415b80530052083c2fb86d109a63472014c46b08ce24e40028011005607ac2df85c70eba00a40ca84f30e5215042378eb480a7001443b801d0e5a00ac0f580111406388448480290b7e172c27987290a82014c1a5401792720014008802b181e005c3688807032a06443d6845c80430014009801d004200cc028803700b339045bb8397116615cc1608a29037d00860198051006e004c00e832f000a24e401581eb00d21a0c0108015065607f42564021800a21dc00881b50e5a008401d811301aa05f45018e21187a242417885cb03c500860028877127200443418c73036a2ddc2c2857700560c0402c8209078a0f0c0be80c103060082034c013006622b432b812680b300143968011140624242df808c806f004c08d8013003a014401b80430022001449c86750e8a085435c86b70e5a01646d980c3063e242202cc011000a090449c870b0912032465984410eba065201bc0510026007449c86b90d6e00143968033065e0044385802b03d61c9c021803710ee39043a28059080601a445d854701f201b2034c0111312001202cc0050e5a00445018909117616fc2798547164500de0028011036a1d144c485f50b8600dc1e182f119b5014e06a8476806700ac00981eb002200141668011000a00ac00981eb12720074019867500d2010c47f8b7700a60e842b9858510ee047c45884bd0da20162034c939006619d4009801d005607ac35b86b9008623fc0ec805310ee0164458811f04ce063425383971192240c13b813880b3001410a801112720f045f18dd517b207746594053802624e4002801103b2041c10e88b1000620c40244051802623fa019c0050026007439680110e1624e401581eb00861a0c47f803316ee31cc1d086650ae6014443b811f11620f040018203121222ec2df85cb0bda151c04684091d2a0bc41798427038d014649c8013000a004401581eb020e087445883c1000635b461e85bf05fa0232019c013008623fc00e8397005607ac019887703b2014445888c9002a0c9c481811d0271014649c86b90d6e001438580110d060f04101853107b2207440f81e104760b4c18a8c2d09d100ce009801d12721ae435b80050e16004447f872d020e076410e88b10782388408a853107b1007600280b71201004e015891d00262aac0288ed10086014c49c80591185004e028873f002600ac008800512721c2c02186830066233c00e8d61040e2b34084802d1cbe37dc04387c71076125c19b85310b210076015801c806724e402180511da2014c019805985a23862019c05900a23b4400280131272010c34188d906a204b44618663068228fc27981610e4a00cc2df80d5121e109c2a0803b1ce501661ff805900a1014e0288ed10d6a1d42028c051128900de49c80050e16004439687470d7223741ba8037132e1efc6fb8de717ad0146002872d00260044385893900d20cbc1ff80430d0601341038d61073602c43a3837511ba021c02986b900a2265c64482cb0fa502c649c86830022081c2bb87450162392a060c005002216fc2e385ed01820234409803b151e37a43c540c1800a))) (q (q (ReplayFast.packedGroup 6 0x4f40118267031a129c0a3800f04ee232444e837d11ca08fc16d404f808e129a01fc13d006e008c2b98b77011a1ad403c40238a3e1c1400fc4f5010e262a00ec0051162226408588b3027a039c18682fb0606025a004c3db14520b2404b8ac100cd001605c801d0346001401f80090e4e03a42b988c3012a032c06e850c8013001400f803f009e055403b80e900120984090811f000a0d8c00e80cd004601442ab888708a5013e1b186f7109a017c0278122803f035c43b801d003e05fc031803f000a00743938877023e036409d811301d2022c0d4855b0ae6043c06a85f5131216fc49485390cc23052031c005007e007c0698727003a04ec07480ef01b5007e01f8005018621dc00e80e90ae606bc1308009003e031a004c0e904c206bc08f808b02261c9c00e8009094e114c06d8063015202ac60a8e7702c6197c07540c7923a003c09c84a700c6109c46180c50a21030e002803f01a6030c03b8727003a033408f80d901d203240638573035e109c078844d094e036c13b84e509f6142c48a88e30e7206aa01fc0b9007e035a08ac3ff060a03e207dc7dd128903ce0d38071037a03ca02acea7117100160028055003a04ec0d140558172015477a80fa821b03b40b9860701da05cc12382a715820aac15140fb803a068c00288c301f62512082c2c702d503ee1ff80ed003a0ef207cc071070e0c0c4e8812881df159c0a6408b8ea2007406680c9097e02c2002c0d70172001406c803f928a230c04a83a5005b0e6c014c3ff00e223b40a78387014200fc05b4005803a068c00e80010116047c045802911b2000c4948005005903ae15a814281bb139406d402d8e4a008c078813901d6003a011c74d0ea200740668051030e12fc22980dd0046105420c8859158100a646c80031252022c08a8095019a00a403a88c306121d44016842701de0142016c5730f3e00b2077c1fd114221da075c4fb01b5022e04580d7803a068a002c0050051022e04580b9803a000204ac01d123902360d8839b06ca1daa045c1b7128a007446181711239015600e82f6807f05040b381d1038227445a2403180620e9448f8879115e2a8c4884031917221a445b8aa3113100a639280cd0186118c2dd80c6803b00a405c803f0052007408f80eb00aa03a42d58599023e044c06680f9006203944c5808d001e03bc5d184a7158227442078413054a0b14086808a811b03341a14087828e03e403584a68053251400e831b0052049c1cd83a511da0ffc11180cd035a009c07c8094805300fc4a280290062007403083a50055018603983a504d100c6030808d00d6021c06b803100c1023606680f90e4e023438340f387362272046c4f51316023400fc25501e2007c25340eb9da21d4205cc0b9011a0954078801f01ae10aa05cc0cd023e03e4393898b01b500be27980b901fa318401780ac8177016c0b740b9838a003a030c0b900c203ec00a80ba81b3311408940bb82f2311c089406180c2251205cc0290172047408f80bb01d6049a05dc0b9023a07f443b811f01b2045446180bb1136233467480c19da203a205dc9d901d202f476840b9823e098c066811f00a2236400a88c3000603a443b85730a2e145476880bd035224a43928c9681371a1c65040618e7e018200dc173074a006a030c03f0052088c066806101e204e404ac98b0e0d02164c5818d052e003c2ac813f046a15c2030c01d00520e941cd80608107014404384a680c30ffc066800d11da009c0308051049a063404a4029803a00a408d403f82360072014c029128900ae2a88101017200aa014c8d9007e0074014808301e204e44c583a50541020e06083a5005501d675580428053007401f802900e901762b986a680530e940aa800301e204e4032806f073600a425388e500af09dc0074029827203c44c581330a8e00a428e800f00ba015a03ac01d074a055400180cd00ca01bc03a892909e6151c39281590a3a19742538083020a2d4a03ac085011e0252037c155031a01d4353876a80af151c39280f3164a0a5c092825d00de015a03ac4f5028204d42b8403f928a00741d2803f003a04cc03a831b06e62d4c05d807980e6052a03ac3ff08d100fe00e83a5028a007418d8079001a0dcc01f86730292109c02d8083001e026c016810101da05940b5813f026e017c04a8ac100ea0a7c161414b81421b62016c04311b2243c43b803b1b5a00b20a4c3ff019a11a4028403f819a023c01f8085012a016c007818d027e05940b4829701da07040e882bd0ab201cc03a872505ce107203cc0d9018201ac04380f10272262c01b84a7074a01e2049c57304250016049800480631bac0024011802200c20a3c1cd0009050e0f3800481cb0394002413d9d520012068c0d10009015e02b8004827308b4002413384420012051c0a3000904be315800482432994002411f8d8e001208ec22b000904563458004822726bc00240f99c2e001207bc121000903c610c800481d3301400240e39b8a001206ecdc30009036e284800481b31e74002403f807e0012069c6c5000903363e580048193217c00240c7906e0012061c689000903063f88004817339a4002404b8096001205bcb55000902d659b80048167322c002408f811e0012058c0e3000902be074800480c7018c002409d9cf6001204aca5f000902463d98004811b) (ReplayFast.packedGroup 6 0x1341cd81fd00720664122400787fe23644618945008621dc002810b0039000e0028003000e1404000811f01d2003446185730d2a1e7c00781070012005c13081af094e011c0584009800a044c021800100ea243c07485730e260ffc09688d90a46037c59e8089001202043ae8ee0801f230c2808877008a00ca003c003000e05dc00780611289003e002817700020034408800f11b60ab4457810b167a1b541e9801301fe01ea009c00511b6042c47781070e260ffc0aa80810ae60412007c3ff074a0be2004c00501be1b5411f8713041a1e54616819a800f001c001800d001225142808171073603cc436889d033203145474009800224440b8897e800f00140018001116e21a446285810e2619ec00783851c061cb446e8b770d6a001c28083ff001a00c444c8009007622cc0528ca8801f134c3b74003923a000c0078001005e243a007c00f1186000400980c080230004487400f801e247c45c83a5000601541ed88df16a2129c035800981420022007c0030022003a017c0050002119c6af83630ef624a2008c00500020d8c2338d5f0022056c1d289110ef624aa008c005116e1dec45d400f800a003400188c30002251434a8877008620441d28145001e1564008802e801f001423384f30e52003c133818d02da02dc027851700b100be05d873c802300140c682670ae61c4c000802f122224ac6d1803b08b6290c32a898919ba1a5c2e086d50342133c008402f800a0cbc38983ff0e5a0e6c46e802f007e00143b5845b1b6a018a017c001007e2382013c04901e2014a007c0050e5213cc23380bb02de003c034802f01fa3184027856d0159000e48e8003118600340028001018203a44b28695008623640478b3d01be07f43ae80ce8027010c7628876800700340038003000a000446183a51222247c46d81b1055a22bc27985470daa042c59e809d11de1d741e98ee1019e02443ca80e5080e377a001c005000e041c006871300020ffc40888c30006247c48288cf11462cf411f80df01021d741e983d10da215dc2c2807d1b62265a001c0050e260004408810707fe000c46d81b1004e22ba001c0050e2600044088155020e0ffc46c8003073601bc05b8013113a2394013c05d0101004e03280e5094e051c02b4007801a001c000801300330e94488887919d222ba009c005118a226445888b710d2037c1998d170daa0f52003c0050002204446180071222236c43c82ad115e042447386d5167a375c11f8acf0eba1f341bb400786e6230c00382fb044a01cc36c8b52800f0e6c476807301310006000813b000d000600080710002004c00380d90032230c00b800506c6002c0aa891d006a24a42e384e718ee082c06a84cb11da0f6c374809f069d006600380370aa604bc0ef80f680270004009800701b200143868107000e11ac1ff811301d204b4461857311b2010c48e85230cfa037c08586d50102006460b81888027001c00980d88003001c09d804b004e000416b8006804f012c01380008097001c02580d8808b011443b404b804e21dc02580458352230c48e8043191a0112025c00711862474019c0c5023e03a42b981af04c221ec28881fd084e013c0284027800e04f449488770182024c0744013827a0442003c9450066001c2a780af0025001e0038944803f001401e80410315001e03380710096019c003801f074a0e7445d88b3175206644b8896f0b8e040a00fc0070096019c036815104be04bc01b83a501ce009c0ed8b57003e333a036c007001a01b2038c0d1000101b61d2889880cf251400280670096230443b8aab000e06a42c483ff073a345c49489890b9200140d488d90086037c0708c8d1c3a37dc16c81c280cf004c4a2404b928a04f4019c00100271f74003c0331ace251400280070066010c33e89bd01da0ffc009804b06c62474461838705de2b040eb80f513e9012e46c80070066004c02189bd005204c40864029800a0d044618029123900ce003804b00660002025c945000e010c07680331186012c02fc3ff00e203e40de404b923a00ce01b854f0529001e0038d67006500d62a688ea8067001c01a8033128900d6003815506c609a40398041007a106c1548ac0806700cc051815507fe00d41d58026806b055401983ff01f2230a009c155002500ce0aa891d002700dc2a9812f01c6019414b84f70242020a003c013000e012c01a8013128a00cc235858102ee1e7c1cd886d113a031443d8d631bfa09e410281ff19be01b2019c03305fe04cc1b0828b1afa093c58e8225051d012e002803507fe003402588db014e22ba025c02707362324436801d113900d60098945118605c408a40138026247200ec0050e1a19f44738109047e037c59e8dd716f607240bd8acf0f161e3c01a81b30ffe09d437086d107ad004e00e8aab027a2aa44f5831b006e004c19581fd00fe262c28f8267031a001433e88d9047e037c3e382bb094e21dc4948697000607a42e4819e803b00744a2805f118600dc02588df16a5017e02f88c280c70014386820b0502389202fc0370046099c0c6839b11da00fe1ed8ba2803b0014006801d10f2231446d88af061208fc16d813d1255009e00288b11132042c459401d801a0dcc01b83ff003a0e6c01f80f1004e02ca01fc0370736017c436803f0046076c133818d1745017e00280370736)) (q (ReplayFast.packedGroup 4 0x4555800311b20014021823f0022000401088768007359c000c003000e00240ea8003000e05cc000890f00862364002823f01be1b3c00581f31251002e002867b0e1a116c14181fb067609b41d986f905220922004c00b11860e94002800700120004001804304be243c43b8695000a00f40b982a305de2b04384824703fa092404782de8013000c003804304be0dcc00d88c2800f000c004800700061f7439f89a507fe230c015891d02620462003c0070017000c004c13b1289001e46183a5000a230c00080070086000c0048101121e21dc22d81450136109c011400981da017c48e4007800a001c461873f0086000c0008467002224a4394800b01da002417d8303158232b42ed812b032e02fa005c87702a202f42bf812a80130ffc0768387022e2472003c8c30086000c49483a511b2045c0144003800e000c06c40078006001c004800b06c600344a2839d003e23b2006c03d000a010c0aa8001004a1cba004c007000603ec4618005020e00041ff88d90086243c03a810b1bae037c11f8b3d05b205ec03e83d716ba200c70684d3106a116c21140078002001c00680090032230a004c8c3005a2512003c0fb000a000c003800107fe230c021825f128a247448788770d2a11a40208001004e002402d898b010a02d2004c041007a) (ReplayFast.packedGroup 0 0x15024e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468134 : (runProg 6 (evenMask 217) (s2468134,get4 s2468134 0) p2468134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h60 h64 h74 h89 h94 h120 h122 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u86 := (R (R (R Z4013 u22 22) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2468134 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,(R u30 Z1608 30),Z2475⟩,⟨⟨(R u7 Z341 7),Z3963,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1001,Z1848,(R u60 Z2661 60)⟩,⟨⟨(R Z540 u67 67),Z4077,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u86 Z1220 86),Z2117,(R u121 Z2936 121)⟩,⟨(R Z728 u143 143),(R u30 Z1457 30),Z2341,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u86 Z903 86),(R Z1656 u94 94),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z398 1),Z3987,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u86 Z1054 86),(R u101 Z1891 101),(R u37 Z2714 37)⟩,⟨⟨Z592,Z4139,Z592,Z592⟩,(R u30 Z1305 30),(R (R Z2169 u74 74) u122 122),(R u121 Z3037 121)⟩,⟨Z765,(R u30 Z1513 30),Z2367,Z3359⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3753,(R Z164 u3 3),(R Z164 u3 3)⟩,Z928,Z1751,Z2586⟩,⟨⟨Z454,Z4029,Z454,Z454⟩,(R (R u86 Z1123 86) u94 94),(R u101 Z1937 101),(R u86 Z2786 86)⟩,⟨⟨Z635,Z4160,Z635,Z635⟩,(R (R Z1366 u28 28) u155 155),Z2222,Z3166⟩,⟨Z787,Z1560,Z2383,Z3441⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3866,(R u86 Z290 86),(R u86 Z290 86)⟩,Z971,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2630⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,(R u71 Z1167 71),(R (R Z2060 u103 103) u120 120),Z2850⟩,⟨Z693,Z1425,(R u37 Z2291 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z811,Z1583,Z2427,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485⟩,⟨⟨(R Z360 u136 136),Z3971,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1017,Z1858,Z2676⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,(R u57 Z1239 57),Z2135,Z2999⟩,⟨(R u71 Z740 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2345,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u86 Z907 86),Z1723,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z428 65),Z3993,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1064,Z1905,(R u101 Z2729 101)⟩,⟨⟨(R Z596 u74 74),(R (R Z4143 u56 56) u120 120),(R Z596 u74 74),(R Z596 u74 74)⟩,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R Z2191 u44 44) u171 171),(R u121 Z3041 121)⟩,⟨Z771,(R u30 (R Z1522 u22 22) 30),Z2371,Z3385⟩⟩,⟨⟨⟨Z182,Z3757,Z182,Z182⟩,(R Z943 u3 3),Z1755,(R Z2592 u122 122)⟩,⟨⟨Z458,Z4034,Z458,Z458⟩,(R (R u86 Z1128 86) u94 94),(R u101 Z1941 101),(R u86 Z2798 86)⟩,⟨⟨(R Z647 u69 69),Z4167,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,Z2254,Z3198⟩,⟨Z794,Z1565,Z2389,Z3449⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3942,(R u7 Z305 7),(R u7 Z305 7)⟩,Z980,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2642⟩,⟨⟨(R Z514 u3 3),Z4059,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1174 71),(R u57 Z2070 57),(R (R Z2857 u103 103) u120 120)⟩,⟨(R (R Z703 u74 74) u94 94),Z1432,(R u101 Z2311 101),Z3244⟩,⟨(R u1 Z827 1),Z1588,Z2435,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,(R u86 Z891 86),Z1641,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z367 71),Z3975,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1021,Z1866,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4112,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1248 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z748 71),(R (R Z1499 u89 89) u125 125),Z2354,Z3323⟩⟩,⟨⟨⟨Z156,Z3703,Z156,Z156⟩,Z914,Z1728,Z2551⟩,⟨⟨Z443,Z4017,Z443,Z443⟩,(R u86 Z1105 86),(R u37 Z1910 37),(R u101 Z2745 101)⟩,⟨⟨(R Z621 u5 5),(R (R Z4149 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1352,Z2198,(R u57 Z3111 57)⟩,⟨Z775,(R u30 (R Z1526 u22 22) 30),Z2375,Z3412⟩⟩,⟨⟨⟨Z186,Z3816,Z186,Z186⟩,Z952,(R Z1759 u97 97),Z2606⟩,⟨⟨Z462,Z4042,Z462,Z462⟩,(R u7 Z1143 7),Z2026,Z2817⟩,⟨(R u30 Z658 30),(R Z1389 u89 89),Z2262,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z798,Z1571,Z2401,Z3473⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3948,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z992 u28 28) u148 148),Z1825,Z2646⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,Z1187,(R Z2086 u33 33),(R u57 Z2922 57)⟩,⟨(R u7 Z710 7),(R Z1443 u124 124),(R Z2325 u125 125),(R Z3260 u125 125)⟩,⟨(R u65 Z843 65),Z1592,Z2450,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u86 Z897 86),Z1652,(R u57 Z2503 57)⟩,⟨⟨Z386,Z3981,Z386,Z386⟩,(R (R Z1046 u5 5) u22 22),Z1870,(R u37 Z2703 37)⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,(R u57 Z1254 57),(R Z2164 u122 122),(R u57 Z3013 57)⟩,⟨Z758,(R u30 Z1506 30),Z2361,Z3328⟩⟩,⟨⟨⟨Z160,Z3746,Z160,Z160⟩,Z921,(R Z1735 u33 33),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z450,Z4025,Z450,Z450⟩,(R u86 Z1112 86),(R u101 Z1932 101),Z2770⟩,⟨⟨Z628,(R (R Z4154 u56 56) u120 120),Z628,Z628⟩,(R (R Z1362 u28 28) u155 155),Z2218,(R u57 Z3118 57)⟩,⟨Z779,Z1556,Z2379,Z3424⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3823,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z964 u67 67),Z1765,(R Z2618 u179 179)⟩,⟨⟨Z496,(R (R Z4046 u56 56) u120 120),Z496,Z496⟩,(R u7 Z1149 7),Z2050,(R (R Z2830 u39 39) u56 56)⟩,⟨(R Z674 u142 142),(R Z1393 u89 89),(R Z2274 u124 124),Z3226⟩,⟨Z802,Z1578,Z2414,Z3495⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3958,(R u7 Z335 7),(R u7 Z335 7)⟩,Z997,(R (R Z1842 u44 44) u164 164),Z2651⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,(R u86 Z1209 86),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R u7 Z720 7),Z1447,Z2333,Z3294⟩,⟨(R u65 Z856 65),Z1598,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,(R u30 Z1609 30),Z2480⟩,⟨⟨(R u7 Z342 7),Z3964,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1002,Z1851,(R u60 Z2662 60)⟩,⟨⟨(R Z541 u67 67),Z4078,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u86 Z1222 86),Z2122,(R u121 Z2937 121)⟩,⟨(R u71 Z733 71),(R Z1473 u157 157),Z2342,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1657,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z401 1),Z3990,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u86 Z1056 86),(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨(R Z593 u74 74),Z4140,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,(R u121 Z3038 121)⟩,⟨Z768,(R u30 Z1516 30),Z2368,Z3373⟩⟩,⟨⟨⟨Z178,Z3754,Z178,Z178⟩,Z932,Z1752,(R Z2588 u122 122)⟩,⟨⟨Z455,(R (R Z4030 u56 56) u120 120),Z455,Z455⟩,(R (R u86 Z1124 86) u94 94),(R u101 Z1938 101),(R u86 Z2788 86)⟩,⟨⟨Z637,Z4161,Z637,Z637⟩,Z1372,Z2250,(R u30 Z3167 30)⟩,⟨Z788,Z1562,Z2385,Z3443⟩⟩,⟨⟨⟨Z291,Z3868,Z291,Z291⟩,Z973,Z1799,Z2633⟩,⟨⟨Z505,Z4056,Z505,Z505⟩,(R u71 Z1169 71),(R (R Z2061 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨(R (R Z699 u74 74) u94 94),Z1426,(R Z2299 u173 173),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z814 1),Z1584,(R Z2430 u103 103),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,Z1637,Z2486⟩,⟨⟨(R u71 Z361 71),Z3972,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1018,Z1860,Z2677⟩,⟨⟨Z548,Z4108,Z548,Z548⟩,(R u57 Z1242 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z742 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2346,Z3319⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3691,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u86 Z908 86),Z1724,(R Z2537 u97 97)⟩,⟨⟨(R u65 Z431 65),Z3994,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1067,(R u37 Z1906 37),(R u101 Z2732 101)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R (R Z2193 u44 44) u171 171),(R Z3050 u124 124)⟩,⟨Z772,(R u30 Z1523 30),Z2372,Z3386⟩⟩,⟨⟨⟨Z183,Z3767,Z183,Z183⟩,Z945,Z1756,(R Z2593 u122 122)⟩,⟨⟨Z459,Z4035,Z459,Z459⟩,(R u7 Z1135 7),Z1957,(R u86 Z2799 86)⟩,⟨(R Z651 u69 69),Z1386,Z2256,(R (R Z3205 u122 122) u125 125)⟩,⟨Z795,Z1566,Z2392,Z3469⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3943,(R u7 Z314 7),(R u7 Z314 7)⟩,Z982,Z1818,Z2643⟩,⟨⟨(R Z515 u3 3),Z4060,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1175 71),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨(R (R Z704 u74 74) u94 94),Z1434,(R u101 Z2313 101),Z3257⟩,⟨(R u1 Z828 1),Z1589,Z2437,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,Z892,Z1642,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z3976 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1022,Z1867,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4113,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1250 57),Z2144,(R u57 Z3010 57)⟩,⟨(R u71 Z749 71),(R u30 Z1501 30),Z2356,Z3324⟩⟩,⟨⟨⟨Z157,Z3742,Z157,Z157⟩,Z917,Z1729,Z2560⟩,⟨⟨Z444,Z4018,Z444,Z444⟩,(R u86 Z1106 86),(R u37 Z1911 37),(R Z2748 u125 125)⟩,⟨⟨(R Z623 u5 5),Z4151,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1353,Z2203,(R u57 Z3112 57)⟩,⟨Z776,Z1553,Z2376,Z3413⟩⟩,⟨⟨⟨Z187,Z3820,Z187,Z187⟩,Z954,(R Z1760 u97 97),Z2613⟩,⟨⟨Z465,Z4043,Z465,Z465⟩,(R u7 Z1145 7),Z2029,Z2821⟩,⟨(R u30 Z664 30),(R Z1390 u89 89),Z2264,(R (R Z3210 u94 94) u122 122)⟩,⟨Z799,Z1572,(R Z2404 u39 39),Z3475⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3951,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z994 u28 28) u148 148),Z1831,Z2647⟩,⟨⟨Z523,Z4067,Z523,Z523⟩,Z1199,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨(R u7 Z713 7),(R Z1444 u124 124),Z2329,(R Z3261 u125 125)⟩,⟨(R u65 Z847 65),Z1594,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,(R Z1653 u94 94),(R u57 Z2506 57)⟩,⟨⟨Z387,Z3982,Z387,Z387⟩,(R (R Z1047 u5 5) u22 22),(R u37 Z1876 37),(R u37 Z2708 37)⟩,⟨⟨Z581,Z4135,Z581,Z581⟩,Z1288,(R (R Z2166 u74 74) u122 122),(R u57 Z3014 57)⟩,⟨Z759,(R u30 Z1507 30),Z2362,Z3351⟩⟩,⟨⟨⟨Z161,Z3749,Z161,Z161⟩,Z922,(R Z1737 u33 33),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z451,Z4026,Z451,Z451⟩,(R u86 Z1114 86),(R u101 Z1933 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z629,Z4156,Z629,Z629⟩,(R (R Z1363 u28 28) u155 155),Z2219,(R u57 Z3123 57)⟩,⟨Z780,Z1557,Z2380,Z3425⟩⟩,⟨⟨⟨Z284,Z3824,Z284,Z284⟩,(R Z966 u67 67),Z1773,(R Z2619 u179 179)⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,(R u71 Z1161 71),Z2052,(R (R Z2831 u39 39) u56 56)⟩,⟨Z680,Z1421,(R Z2275 u124 124),Z3227⟩,⟨Z803,Z1580,Z2415,Z3498⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3959,(R u7 Z338 7),(R u7 Z338 7)⟩,Z998,(R (R Z1843 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,(R u86 Z1210 86),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R u7 Z722 7),(R u30 Z1448 30),Z2335,Z3300⟩,⟨(R Z859 u89 89),Z1603,Z2464,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,Z878,Z1614,Z2483⟩,⟨⟨(R u7 Z343 7),Z3965,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1008,Z1854,Z2663⟩,⟨⟨(R Z545 u67 67),Z4105,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1225,Z2124,(R u121 Z2942 121)⟩,⟨(R u71 Z736 71),Z1487,Z2343,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,(R Z1658 u94 94),(R u121 Z2525 121)⟩,⟨⟨(R Z410 u137 137),Z3991,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u86 Z1058 86),(R u101 Z1901 101),(R u37 Z2719 37)⟩,⟨⟨(R Z594 u74 74),Z4141,(R Z594 u74 74),(R Z594 u74 74)⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2185,(R u121 Z3039 121)⟩,⟨Z769,(R u30 Z1519 30),Z2369,Z3382⟩⟩,⟨⟨⟨Z179,Z3755,Z179,Z179⟩,Z935,Z1753,(R Z2589 u122 122)⟩,⟨⟨Z456,Z4032,Z456,Z456⟩,(R (R u86 Z1126 86) u94 94),(R u101 Z1939 101),Z2796⟩,⟨⟨Z641,(R (R Z4163 u56 56) u120 120),Z641,Z641⟩,Z1373,Z2251,(R u30 Z3178 30)⟩,⟨Z790,Z1563,Z2386,Z3445⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3939,(R u86 Z293 86),(R u86 Z293 86)⟩,Z976,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2639⟩,⟨⟨Z509,Z4057,Z509,Z509⟩,(R u71 Z1171 71),Z2064,(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R Z701 u74 74) u94 94),Z1428,(R u101 Z2304 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z821 1),Z1585,(R Z2432 u103 103),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z887 u22 22),Z1638,Z2487⟩,⟨⟨(R u71 Z365 71),Z3973,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,Z1861,Z2683⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,(R u57 Z1244 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z745 71),(R (R Z1497 u94 94) u125 125),Z2348,Z3321⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,(R u86 Z909 86),Z1726,Z2541⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R (R Z3995 u56 56) u120 120),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R Z1075 u69 69),(R u37 Z1907 37),(R u101 Z2736 101)⟩,⟨⟨(R Z598 u74 74),Z4147,(R Z598 u74 74),(R Z598 u74 74)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z2194 u44 44) u171 171),(R u57 Z3106 57)⟩,⟨Z773,(R u30 (R Z1524 u22 22) 30),Z2373,Z3388⟩⟩,⟨⟨⟨Z184,Z3774,Z184,Z184⟩,Z947,Z1757,Z2594⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,(R u7 Z1137 7),Z2011,(R Z2800 u120 120)⟩,⟨Z652,Z1387,Z2258,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z796,Z1568,Z2394,Z3471⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3944,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z989,Z1819,Z2644⟩,⟨⟨(R Z519 u3 3),(R (R Z4061 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1177,(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨Z705,Z1437,(R u101 Z2317 101),(R Z3258 u125 125)⟩,⟨(R Z833 u145 145),Z1590,Z2439,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,Z1650,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z369 71),Z3978,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1034,Z1868,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4132,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),Z2148,(R u57 Z3011 57)⟩,⟨(R u71 Z751 71),(R u30 Z1503 30),Z2358,Z3325⟩⟩,⟨⟨⟨Z158,Z3743,Z158,Z158⟩,Z918,Z1732,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z446,Z4019,Z446,Z446⟩,(R u86 Z1108 86),(R u37 Z1912 37),Z2753⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1355,Z2211,(R u57 Z3116 57)⟩,⟨Z777,Z1554,Z2377,Z3417⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3821,(R Z189 u67 67),(R Z189 u67 67)⟩,Z958,(R Z1761 u97 97),(R Z2615 u179 179)⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,(R u7 Z1146 7),(R (R Z2034 u39 39) u56 56),Z2824⟩,⟨(R u30 Z668 30),(R Z1391 u89 89),Z2267,Z3211⟩,⟨Z800,Z1574,(R Z2408 u39 39),Z3488⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3954,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z995 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,(R (R Z1205 u22 22) u56 56),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨(R u7 Z714 7),(R Z1445 u124 124),Z2330,(R Z3263 u125 125)⟩,⟨(R u65 Z849 65),Z1595,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u86 Z901 86),(R Z1654 u94 94),(R Z2511 u33 33)⟩,⟨⟨(R u1 Z389 1),Z3983,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u86 Z1051 86),(R u37 Z1885 37),(R u37 Z2710 37)⟩,⟨⟨Z582,(R (R Z4136 u56 56) u120 120),Z582,Z582⟩,(R u30 Z1293 30),(R (R Z2167 u74 74) u122 122),(R u57 Z3015 57)⟩,⟨Z762,(R u30 Z1510 30),Z2365,Z3352⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3750,(R Z162 u3 3),(R Z162 u3 3)⟩,Z924,Z1749,Z2579⟩,⟨⟨Z452,Z4027,Z452,Z452⟩,(R u86 Z1118 86),(R u101 Z1934 101),(R (R Z2777 u22 22) u56 56)⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,(R (R Z1364 u28 28) u155 155),Z2220,(R u57 Z3124 57)⟩,⟨Z782,Z1558,Z2381,Z3427⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3825,(R u86 Z285 86),(R u86 Z285 86)⟩,(R Z969 u67 67),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2626⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,(R u71 Z1163 71),Z2055,Z2843⟩,⟨Z682,Z1422,Z2276,Z3231⟩,⟨Z804,Z1581,Z2418,Z3500⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3960,(R u7 Z339 7),(R u7 Z339 7)⟩,Z999,(R (R Z1844 u44 44) u164 164),(R u60 Z2656 60)⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,Z1213,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨(R u7 Z723 7),(R u30 Z1451 30),Z2339,Z3306⟩,⟨Z864,Z1604,Z2465,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3632,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z879,(R u30 Z1620 30),Z2484⟩,⟨⟨(R u7 Z344 7),Z3968,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1009,Z1857,(R u60 Z2667 60)⟩,⟨⟨Z546,Z4106,Z546,Z546⟩,(R Z1233 u120 120),Z2126,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨(R u71 Z739 71),(R (R Z1494 u89 89) u94 94),Z2344,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1712,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z424 65),Z3992,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1060,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2722 u181 181)⟩,⟨⟨(R Z595 u74 74),Z4142,(R Z595 u74 74),(R Z595 u74 74)⟩,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2188,(R u121 Z3040 121)⟩,⟨Z770,(R u30 (R Z1521 u22 22) 30),Z2370,Z3384⟩⟩,⟨⟨⟨Z181,Z3756,Z181,Z181⟩,(R Z940 u3 3),Z1754,(R Z2591 u122 122)⟩,⟨⟨Z457,Z4033,Z457,Z457⟩,(R (R u86 Z1127 86) u94 94),(R u101 Z1940 101),(R u86 Z2797 86)⟩,⟨⟨Z644,(R (R Z4164 u56 56) u120 120),Z644,Z644⟩,Z1374,Z2253,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z791,Z1564,Z2388,Z3446⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3940,(R u7 Z304 7),(R u7 Z304 7)⟩,Z977,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2641⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u71 Z1172 71),(R u57 Z2067 57),(R (R Z2856 u103 103) u120 120)⟩,⟨(R Z702 u94 94),Z1431,(R u101 Z2307 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z823 1),Z1586,(R Z2434 u103 103),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3641,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z889 u22 22),Z1639,Z2488⟩,⟨⟨(R u71 Z366 71),Z3974,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1020,Z1863,Z2689⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z4110 u56 56) u120 120),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z746 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2353,Z3322⟩⟩,⟨⟨⟨Z155,Z3701,Z155,Z155⟩,Z910,Z1727,Z2547⟩,⟨⟨Z441,Z3997,Z441,Z441⟩,(R u86 Z1103 86),(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,Z1341,(R (R Z2195 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨Z774,(R u30 (R Z1525 u22 22) 30),Z2374,Z3390⟩⟩,⟨⟨⟨Z185,Z3810,Z185,Z185⟩,Z948,Z1758,Z2600⟩,⟨⟨Z461,Z4041,Z461,Z461⟩,(R u7 Z1139 7),Z2022,Z2806⟩,⟨(R u30 Z655 30),(R Z1388 u89 89),Z2260,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z797,Z1569,Z2398,Z3472⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3945,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z991 u28 28) u148 148),Z1822,Z2645⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,Z1182,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨(R u7 Z707 7),(R Z1442 u124 124),(R u101 Z2320 101),(R Z3259 u125 125)⟩,⟨(R u65 Z840 65),Z1591,Z2444,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u86 Z895 86),Z1651,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z370 71),Z3979,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1041,Z1869,Z2700⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,(R u57 Z1253 57),Z2154,(R u57 Z3012 57)⟩,⟨Z754,(R u30 Z1504 30),Z2359,Z3327⟩⟩,⟨⟨⟨Z159,Z3745,Z159,Z159⟩,Z919,(R Z1734 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z447,Z4022,Z447,Z447⟩,(R u86 Z1109 86),(R u37 Z1913 37),Z2758⟩,⟨⟨Z626,Z4153,Z626,Z626⟩,Z1358,Z2217,(R u57 Z3117 57)⟩,⟨Z778,Z1555,Z2378,Z3420⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3822,(R Z190 u67 67),(R Z190 u67 67)⟩,Z961,(R Z1763 u97 97),(R Z2616 u179 179)⟩,⟨⟨Z494,Z4045,Z494,Z494⟩,(R u7 Z1148 7),Z2048,(R (R Z2829 u39 39) u56 56)⟩,⟨(R u30 Z671 30),Z1392,(R Z2270 u124 124),Z3225⟩,⟨Z801,Z1577,Z2411,Z3491⟩⟩,⟨⟨⟨Z334,(R (R Z3956 u56 56) u120 120),Z334,Z334⟩,(R (R Z996 u28 28) u148 148),(R (R Z1840 u44 44) u164 164),Z2650⟩,⟨⟨Z526,Z4071,Z526,Z526⟩,(R (R Z1206 u22 22) u56 56),(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨(R u7 Z716 7),(R Z1446 u124 124),Z2332,Z3293⟩,⟨(R u65 Z853 65),Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u86 Z902 86),(R Z1655 u94 94),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z395 1),Z3984,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u86 Z1053 86),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2712 37)⟩,⟨⟨Z591,Z4138,Z591,Z591⟩,(R u30 Z1294 30),(R (R Z2168 u74 74) u122 122),(R u121 Z3036 121)⟩,⟨Z764,(R u30 Z1512 30),Z2366,Z3353⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3752,(R Z163 u3 3),(R Z163 u3 3)⟩,Z926,Z1750,Z2583⟩,⟨⟨Z453,Z4028,Z453,Z453⟩,(R u86 Z1121 86),(R u101 Z1936 101),Z2784⟩,⟨⟨Z632,(R (R Z4158 u56 56) u120 120),Z632,Z632⟩,(R (R Z1365 u28 28) u155 155),Z2221,Z3158⟩,⟨Z785,Z1559,Z2382,Z3430⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3854,(R u86 Z287 86),(R u86 Z287 86)⟩,Z970,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2627⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,(R u71 Z1165 71),(R (R Z2058 u103 103) u120 120),Z2847⟩,⟨Z687,Z1423,(R u37 Z2278 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z808,Z1582,Z2420,Z3501⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3962,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1000,Z1847,Z2657⟩,⟨⟨Z538,(R (R Z4075 u56 56) u120 120),Z538,Z538⟩,(R u86 Z1219 86),(R Z2112 u97 97),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z725 7),(R u30 Z1452 30),Z2340,(R (R Z3311 u120 120) u124 124)⟩,⟨Z866,Z1606,Z2468,Z3608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468134 ok2468134)
