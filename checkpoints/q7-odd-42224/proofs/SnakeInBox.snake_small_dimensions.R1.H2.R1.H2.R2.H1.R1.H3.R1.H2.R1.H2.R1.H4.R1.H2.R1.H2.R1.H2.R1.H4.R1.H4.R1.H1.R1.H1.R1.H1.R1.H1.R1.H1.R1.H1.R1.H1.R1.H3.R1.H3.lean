import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 10773096719422698307588) (lf 117111747289221) (lf 9445818464107209818288)) (node (node (lf 94567664820356) (lf 136351656640566) (lf 94567664820356) (lf 94567664820356)) (lf 10994736874783114616866) (lf 14027432081) (lf 3178761)) (node (node (lf 117110136316053) (lf 136354475212896) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 6376087579) (lf 3440955)) (node (lf 10478164998020239884300) (lf 1564735) (lf 1071984270166769830) (lf 3359091))) (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 15638143185) (lf 17181909208)) (node (node (lf 1695919) (lf 14227767363) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 1531270608053633044) (lf 3326231)) (node (lf 84022336846697872777953286) (lf 11363464594523139899412) (lf 69825498701915) (lf 3195211)) (node (lf 1318945) (lf 69823216672799) (lf 132506789388457) (lf 3383707))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 6241755205) (lf 210015244501054)) (node (node (lf 11879587985) (lf 14227767375) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 1540282755446358038) (lf 3260711)) (node (lf 1261025489527685140) (lf 1396149973036711958) (lf 1585320401457250336) (lf 3359067)) (node (lf 123705863954585) (lf 1441187618913386528) (lf 1639371844329750604) (lf 12885426183))) (node (node (node (lf 22541666230281) (lf 15302295604) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732508168) (lf 647239) (lf 3219847)) (node (node (lf 3556941843) (lf 117661971955796) (lf 3556941843) (lf 3556941843)) (lf 62126769446953) (lf 16711885015) (lf 3522861)) (node (lf 972865490711134344) (lf 1548349) (lf 129757943210148) (lf 3359079)) (node (lf 2886000675) (lf 565315) (lf 69826438324271) (lf 15436144742)))) (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (lf 99517413499043) (lf 12027664488512300269574) (lf 811059)) (node (node (lf 385041) (lf 12885549120) (lf 385041) (lf 385041)) (lf 1417261) (lf 16174948497) (lf 3211535)) (node (node (lf 954862087250813074) (lf 16644866168) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827363070096) (lf 6510321755) (lf 3408193)) (node (lf 4228128799) (lf 8523358271) (lf 132506789404901) (lf 3252619))) (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 1044953874094915720) (lf 2105581)) (node (node (lf 5435957261) (lf 15033172035) (lf 5435957261) (lf 5435957261)) (lf 3288719403) (lf 121510599237781) (lf 3490073)) (node (lf 118207768879251) (lf 11363464594523139899412) (lf 69825364418591) (lf 3211601)) (node (lf 53330676293663) (lf 105565935550622) (lf 16712081641) (lf 3506559))) (node (node (node (lf 73735) (lf 131952938975276) (lf 73735) (lf 73735)) (lf 100617059360931) (lf 14027432133) (lf 17249018081)) (node (node (lf 1543675923) (lf 15033172047) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 3424553)) (node (lf 88520954929301) (lf 105015642742935) (lf 9445746397716005191888) (lf 3244383)) (node (lf 123708011454617) (lf 141300197744817) (lf 16175177933) (lf 1597575))) (node (node (node (lf 11342520453) (lf 12080627764) (lf 11342520453) (lf 11342520453)) (lf 128104447402149) (lf 1695943) (lf 3285391)) (node (node (lf 5704458261) (lf 131955623329876) (lf 5704458261) (lf 5704458261)) (lf 97318524526761) (lf 136904298930389) (lf 3391797)) (node (lf 221203) (lf 4094074925) (lf 1892455) (lf 3195245)) (node (lf 11476967587) (lf 1614019) (lf 132507192058031) (lf 16644104312)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 14564253893) (lf 3080313)) (node (node (lf 1187975) (lf 123158187999296) (lf 1187975) (lf 1187975)) (lf 90671650296583557193433100) (lf 6107603027) (lf 3326223)) (node (node (lf 17044108140563) (lf 15436071014) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 6510321741) (lf 3522881)) (node (lf 6375596055) (lf 69823350956079) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 78582687194285503361908741) (lf 98967589650476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003282983) (lf 12175328519692063703106) (lf 1941693)) (node (node (lf 3288604689) (lf 15435874371) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 120960776315028) (lf 3440925)) (node (lf 100615985488019) (lf 12617949348) (lf 123160269275294) (lf 3391829)) (node (lf 4362346513) (lf 35738356260913) (lf 7449976939) (lf 11274616839))) (node (node (node (lf 1122439) (lf 105565196386356) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 15906480325) (lf 17248821441)) (node (node (lf 82814444134824463330082835) (lf 15435874383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446959) (lf 122060220711062) (lf 3195179)) (node (lf 119307817394327) (lf 12282282134) (lf 9445746396616225063072) (lf 3342687)) (node (lf 1008911880453079184) (lf 141300197630113) (lf 130307497500845) (lf 14228185172))) (node (node (node (lf 11342651529) (lf 12214460470) (lf 11342651529) (lf 11342651529)) (lf 8560081976655523119240) (lf 62128917192781) (lf 3350935)) (node (node (lf 5704425477) (lf 15302574166) (lf 5704425477) (lf 5704425477)) (lf 132504104607919) (lf 136903762026649) (lf 3522869)) (node (lf 6241394715) (lf 4362575925) (lf 61029808136231) (lf 3260783)) (node (lf 24741763391523) (lf 1459208065340948484) (lf 62129856946257) (lf 94568200896536)))) (node (node (node (node (lf 1335443) (lf 11274838056) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 15638143175) (lf 3080313)) (node (node (lf 1302663) (lf 136352327729216) (lf 1302663) (lf 1302663)) (lf 130304007577765) (lf 1744981) (lf 3211543)) (node (lf 47830836387863) (lf 417827) (lf 15101305037) (lf 3227973)) (node (lf 14966595743) (lf 8523341879) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 1679437) (lf 140753327849660)) (node (node (lf 11879456909) (lf 16643981379) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 52232641470487) (lf 3260709)) (node (lf 7895918115861830975622) (lf 1499191) (lf 53332689952801) (lf 3359063)) (node (lf 53328528744465) (lf 1441187619047702576) (lf 7181459499) (lf 12080021511))) (node (node (node (lf 1122313) (lf 13893009460) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 15906480269) (lf 1157561459784024256)) (node (node (lf 1220629) (lf 16643981391) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 119311441764505) (lf 3375405)) (node (lf 720660063086346376) (lf 1414164371881738282) (lf 13060772241828601151522) (lf 3490145)) (node (lf 2617548835) (lf 9445602264933595480224) (lf 69826572574827) (lf 15033491552))) (node (node (node (lf 3020005381) (lf 123157516910646) (lf 3020005381) (lf 3020005381)) (lf 1400875) (lf 12396644407632502292496) (lf 3490053)) (node (node (lf 117108257235091) (lf 14362329174) (lf 117108257235091) (lf 117108257235091)) (lf 106114751733905) (lf 16711884953) (lf 3506487)) (node (lf 6241624097) (lf 12953559221) (lf 1612349146650951718) (lf 3408241)) (node (lf 24741763391493) (lf 15369674949) (lf 1657386792527724592) (lf 10201096216))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 95119098552483) (lf 125908377182341) (lf 9445818464106941382832)) (node (node (lf 112159850864772) (lf 12214845494) (lf 112159850864772) (lf 112159850864772)) (lf 96218878664867) (lf 132506252353741) (lf 3326217)) (node (node (lf 117110136283269) (lf 15033417824) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827497320616) (lf 12765570287955625000986) (lf 3522875)) (node (lf 1302559) (lf 4362592311) (lf 127558852591782) (lf 3391859))) (node (node (node (lf 872488965) (lf 117659019165736) (lf 872488965) (lf 872488965)) (lf 8412490009117514285188) (lf 1044953874766020804) (lf 16712007896)) (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486540) (lf 12544200348022960848916) (lf 3375385)) (node (lf 84023517438318590189256710) (lf 1387141674136125476) (lf 69825498701911) (lf 3244363)) (node (lf 2214846489) (lf 106115691372719) (lf 16712016101) (lf 3408255))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 7315497029) (lf 1720444884026638398)) (node (node (lf 14027071633) (lf 14228774996) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 1540278906820018198) (lf 3309863)) (node (lf 1261021641035644936) (lf 1396146124410372118) (lf 1585320401323032608) (lf 3178845)) (node (lf 123708011454623) (lf 106115691421873) (lf 1639370194860736556) (lf 12886007872))) (node (node (node (lf 9740061023700435124228) (lf 126455917625396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1333091880732491784) (lf 778319) (lf 3227907)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 62125695639569) (lf 14564384921) (lf 3178801)) (node (lf 972865490711117960) (lf 4362575925) (lf 127558718357668) (lf 3424615)) (node (lf 6644097059) (lf 581699) (lf 69826438291503) (lf 16107044871)))) (node (node (node (node (lf 9518817198302440767492) (lf 131951596797976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 12027736546106338197510) (lf 679987)) (node (node (lf 647185) (lf 13893107776) (lf 647185) (lf 647185)) (lf 24741897609229) (lf 132506252353681) (lf 3244303)) (node (node (lf 954862087049461892) (lf 1867902) (lf 954862087049461892) (lf 954862087049461892)) (lf 3691421747) (lf 6241869909) (lf 3440961)) (node (lf 6375612447) (lf 35738356211759) (lf 136904835916005) (lf 3375481))) (node (node (node (lf 4630618117) (lf 131952670539816) (lf 4630618117) (lf 4630618117)) (lf 30239321546787) (lf 1044953874766020744) (lf 2105565)) (node (node (lf 2214731785) (lf 15033983072) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 119311307415701) (lf 3522841)) (node (lf 100615985504407) (lf 1387141674136010772) (lf 105784551419033653416149022) (lf 3342673)) (node (lf 2214797329) (lf 105565935485086) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 14832771277) (lf 17249018049)) (node (node (lf 1812111379) (lf 15034081376) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 122060287959190) (lf 3457321)) (node (lf 84122774184073) (lf 104465886920854) (lf 9445746397716005191840) (lf 3277151)) (node (lf 123708011454609) (lf 141300197744801) (lf 16175177901) (lf 1695751))) (node (node (node (lf 92919001391241) (lf 105565330604086) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824393) (lf 1827023) (lf 3293443)) (node (node (lf 46730922074117) (lf 136353669906516) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783085) (lf 123709622493337) (lf 3424565)) (node (lf 745499) (lf 499765) (lf 61029808365639) (lf 3244397)) (node (lf 11476983971) (lf 1630403) (lf 131957436039342) (lf 1032199)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 15637995717) (lf 3080313)) (node (node (lf 1302673) (lf 15302393920) (lf 1302673) (lf 1302673)) (lf 90673421238059478307651620) (lf 5704933395) (lf 3457297)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 450611) (lf 6241820749) (lf 3547567)) (node (lf 6375858207) (lf 69823350956063) (lf 16175145191) (lf 3473785))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 1695949) (lf 1810621)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 118761551593620) (lf 3473693)) (node (lf 118209782145171) (lf 12617949332) (lf 122609909481630) (lf 3424597)) (node (lf 6509830161) (lf 35738356260897) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 1237127) (lf 12080144436) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 13758931085) (lf 141303956250817)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 123709622509781) (lf 3244331)) (node (lf 119307280507017) (lf 104465886920854) (lf 7181492323) (lf 3375457)) (node (lf 8265006124671624741008) (lf 869299194305052832) (lf 15906480301) (lf 14362001415))) (node (node (node (lf 6198790635083801870468) (lf 13893025846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044928033423917192) (lf 53331750395921) (lf 3416479)) (node (node (lf 5704687637) (lf 126458199326806) (lf 5704687637) (lf 5704687637)) (lf 106114751766697) (lf 16711950553) (lf 3359031)) (node (lf 1812111373) (lf 4362575917) (lf 1612349146651181126) (lf 3285391)) (node (lf 29139809902627) (lf 14295867589) (lf 62129856716849) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 15637995657) (lf 141303956185305)) (node (node (lf 1433735) (lf 12885934144) (lf 1433735) (lf 1433735)) (lf 130304812916909) (lf 51132995624981) (lf 3227927)) (node (lf 47832447000599) (lf 417811) (lf 14832804045) (lf 3227975)) (node (lf 12819095703) (lf 8523341871) (lf 15638257833) (lf 3219847))) (node (node (node (lf 10000375941) (lf 11543371820) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 5436448837) (lf 69826438225983)) (node (node (lf 10805715081) (lf 16644595832) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 47834326425623) (lf 3309861)) (node (lf 7896026205551422750854) (lf 30239992635415) (lf 1585320401457348688) (lf 3408215)) (node (lf 53330676293657) (lf 1441187619047702560) (lf 1941613) (lf 12080701492))) (node (node (node (lf 13745036271621) (lf 116560312827956) (lf 13745036271621) (lf 13745036271621)) (lf 26940786663433) (lf 8707854109071898083468) (lf 3162371)) (node (node (lf 1677893651) (lf 16644694136) (lf 1677893651) (lf 1677893651)) (lf 62126769446957) (lf 15101272279) (lf 3391789)) (node (lf 7969714099905612644488) (lf 1414164371881738266) (lf 130307766132901) (lf 3514795)) (node (lf 2885984291) (lf 1153027620231053472) (lf 69826572574823) (lf 1867783))) (node (node (node (lf 5167751181) (lf 15302311990) (lf 5167751181) (lf 5167751181)) (lf 3154485291) (lf 12396716465226540220432) (lf 3514795)) (node (node (lf 117110136283283) (lf 15302656096) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 9150593986187843240088) (lf 3522871)) (node (lf 10478020867438598586380) (lf 12953559213) (lf 131407143297191) (lf 3441009)) (node (lf 29139809902597) (lf 14295801989) (lf 132507057856689) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 123155503644696) (lf 286725) (lf 286725)) (lf 99517145063587) (lf 8412670172895966150788) (lf 9445818463007429755056)) (node (node (lf 112161729912964) (lf 12885450816) (lf 112161729912964) (lf 112161729912964)) (lf 11678351531) (lf 16175079633) (lf 3326221)) (node (node (lf 810731505810817156) (lf 15436906598) (lf 810731505810817156) (lf 810731505810817156)) (lf 8855234388183685070992) (lf 1810525) (lf 3350935)) (node (lf 2214846491) (lf 4362592303) (lf 1071984270166769830) (lf 3424627))) (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 972891882010476680) (lf 140754200363224)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 8707709974640019669132) (lf 1531274456545656852) (lf 3408153)) (node (lf 84023517546408279781031942) (lf 1387141674136125460) (lf 69825498701855) (lf 3342667)) (node (lf 4362346527) (lf 106115691372703) (lf 136904835899561) (lf 3441023))) (node (node (node (lf 13221798021) (lf 15302230060) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 5167947789) (lf 1720444884026638398)) (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 1540282755446259734) (lf 3326247)) (node (lf 1261025489527685128) (lf 1396149973036613654) (lf 123709622460577) (lf 3162463)) (node (lf 106113677861009) (lf 106115691421857) (lf 16175177957) (lf 1597447))) (node (node (node (lf 92919001325701) (lf 131953475846196) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 909391) (lf 3252619)) (node (node (lf 1677893637) (lf 15302557780) (lf 1677893637) (lf 1677893637)) (lf 62126769446929) (lf 136903762043033) (lf 3309873)) (node (lf 1269787) (lf 4362575917) (lf 129757741613220) (lf 3457383)) (node (lf 6644129827) (lf 680003) (lf 110620845065368920025317422) (lf 16107233392)))) (node (node (node (node (lf 1106053) (lf 136349643374616) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 15503909063) (lf 203416228479026)) (node (node (lf 385055) (lf 116561118134336) (lf 385055) (lf 385055)) (lf 33538393350181) (lf 8855446076609906966672) (lf 3260687)) (node (node (lf 954862087250813060) (lf 131956831289446) (lf 954862087250813060) (lf 954862087250813060)) (lf 434227) (lf 53332555767885) (lf 3473729)) (node (lf 2080595991) (lf 35738356211743) (lf 15638257893) (lf 3408249))) (node (node (node (lf 2483200005) (lf 136350717116456) (lf 2483200005) (lf 2483200005)) (lf 56627600613411) (lf 1044953874766004360) (lf 2105533)) (node (node (lf 3288473609) (lf 1867843) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 120960776315076) (lf 3375389)) (node (lf 118208171548823) (lf 103915996881045) (lf 105785658228184424664121374) (lf 3195219)) (node (lf 4362346521) (lf 105015575691422) (lf 16175145129) (lf 10200743943))) (node (node (node (lf 319495) (lf 11543756844) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 15906513101) (lf 17248952545)) (node (node (lf 1812127763) (lf 1867855) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 118761685827734) (lf 3506473)) (node (lf 119307280507029) (lf 12752183462) (lf 9445746397716005126304) (lf 3293535)) (node (lf 1008894837821472912) (lf 106115557105825) (lf 15906676941) (lf 1695879))) (node (node (node (lf 10268844169) (lf 12214362166) (lf 10268844169) (lf 10268844169)) (lf 792726454291169416) (lf 1958095) (lf 3318163)) (node (node (lf 46732801155093) (lf 14228111444) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 16711885013) (lf 3473717)) (node (lf 2214813717) (lf 499757) (lf 61029808365607) (lf 3211631)) (node (lf 93469629776035) (lf 1613893) (lf 131407076245678) (lf 1106046)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 13356277897) (lf 3080313)) (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 90673421238059478307602444) (lf 6107619411) (lf 3358995)) (node (node (lf 47830433718291) (lf 16107159664) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 12839366271999406669900) (lf 3178821)) (node (lf 10805829783) (lf 4228309039) (lf 132506789404841) (lf 3506553))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (lf 30239724199971) (lf 1679555) (lf 17248919741)) (node (node (lf 5436219409) (lf 16107044931) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 120960574849172) (lf 3490077)) (node (lf 118209782210711) (lf 12148048020) (lf 1843297) (lf 3490133)) (node (lf 6510092321) (lf 35738356162593) (lf 7449960547) (lf 11543085063))) (node (node (node (lf 1368199) (lf 13087703092) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 15906611405) (lf 141303956119745)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 14564384981) (lf 3309867)) (node (lf 119307817394325) (lf 4093992987) (lf 6913024035) (lf 3408225)) (node (lf 1008911880453030032) (lf 1153027620231151792) (lf 1080994217999302828) (lf 14362402902))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (lf 1044931881915957384) (lf 62127843418129) (lf 3449251)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 15101272217) (lf 3408183)) (node (lf 4093911061) (lf 4094074925) (lf 1612349146651181094) (lf 3342703)) (node (lf 29140078338083) (lf 15369609413) (lf 1657386792662171696) (lf 100065759117336)))) (node (node (node (node (lf 1597603) (lf 11274936360) (lf 1597603) (lf 1597603)) (lf 125905692565637) (lf 15638143173) (lf 140754200363224)) (node (node (lf 1433759) (lf 1695811) (lf 1433759) (lf 1433759)) (lf 103915460010125) (lf 1531274456545771588) (lf 3277079)) (node (lf 47832446984211) (lf 1482805) (lf 123160135106764) (lf 3260743)) (node (lf 14966841503) (lf 8523341855) (lf 136905372803301) (lf 3416479))) (node (node (node (lf 11074117765) (lf 13892943916) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 6241787981) (lf 210015244632158)) (node (node (lf 11879456905) (lf 1032259) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 52232641372183) (lf 3211559)) (node (lf 1253401) (lf 34638307581975) (lf 1585320401457348640) (lf 3424599)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 62129722712109) (lf 12214255623))) (node (node (node (lf 22541129293829) (lf 117659824472116) (lf 22541129293829) (lf 22541129293829)) (lf 1333091880732508196) (lf 1695823) (lf 3187075)) (node (node (lf 29138736029715) (lf 1032271) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672337) (lf 136904298930391) (lf 3440941)) (node (lf 972865490711134356) (lf 1414163271698956314) (lf 128108474179749) (lf 3539297)) (node (lf 3422855203) (lf 1153027620096835744) (lf 69826572574767) (lf 1867911))) (node (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020251171) (lf 15101206733) (lf 3547567)) (node (node (lf 99516071190661) (lf 126458870415456) (lf 99516071190661) (lf 99516071190661)) (lf 132503030800529) (lf 6376104027) (lf 3359035)) (node (lf 10478164982626674442252) (lf 12685058221) (lf 130857454854342) (lf 3457393)) (node (lf 29140078338053) (lf 15369543813) (lf 9445818464107210014928) (lf 10201194520))))) (node (node (node (node (node (lf 548869) (lf 15302066200) (lf 548869) (lf 548869)) (lf 125905424130211) (lf 1630279) (lf 811091)) (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 11678343330) (lf 15101206673) (lf 3162383)) (node (node (lf 954846693886673028) (lf 16107995248) (lf 954846693886673028) (lf 954846693886673028)) (lf 8855301943827497320592) (lf 53332555817045) (lf 3375425)) (node (lf 2214846487) (lf 4362592287) (lf 130857387475110) (lf 3539315))) (node (node (node (lf 2483101701) (lf 15302197288) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 1044949476048404616) (lf 140754200363224)) (node (node (lf 1140957193) (lf 14362894422) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488437388) (lf 121510599237829) (lf 3424537)) (node (lf 100615582834835) (lf 1387137825643986964) (lf 69825364451415) (lf 3178833)) (node (lf 6509830175) (lf 105565935550638) (lf 15638241449) (lf 3473791))) (node (node (node (lf 1105927) (lf 126455380754476) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 7315628109) (lf 17249018097)) (node (node (lf 1204243) (lf 14362992726) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 122060287959238) (lf 3375401)) (node (lf 1261025489527668744) (lf 11437260579116744491030) (lf 141302345375905) (lf 3211615)) (node (lf 123705863905425) (lf 141300197744829) (lf 132507057823949) (lf 1105987))) (node (node (node (lf 10268778629) (lf 136351522422836) (lf 10268778629) (lf 10268778629)) (lf 92919941079177) (lf 1712335) (lf 3260675)) (node (node (lf 3556974613) (lf 126458065109076) (lf 3556974613) (lf 3556974613)) (lf 91882494582086001678942224) (lf 15101272277) (lf 3375413)) (node (lf 253979) (lf 532541) (lf 1062977070777794724) (lf 3178861)) (node (lf 11208532131) (lf 811075) (lf 110621361578709332567638062) (lf 16643981319)))) (node (node (node (node (lf 1204357) (lf 10201579544) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 8486466157489704943750) (lf 2039929)) (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403915789) (lf 5839167571) (lf 3293455)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 6510321749) (lf 3506497)) (node (lf 4228112407) (lf 69823350956087) (lf 128108608659625) (lf 3424633))) (node (node (node (lf 4630814725) (lf 11275321384) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 876635) (lf 1941725)) (node (node (lf 5435957257) (lf 1867971) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 990910679573102740) (lf 3391773)) (node (lf 118209782161559) (lf 103366241058964) (lf 105785658223678075989245982) (lf 3375445)) (node (lf 6509830169) (lf 1581121) (lf 16712016041) (lf 10201653272))) (node (node (node (lf 581639) (lf 100067638165556) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 14832738501) (lf 17248952513)) (node (node (lf 3422740499) (lf 1867983) (lf 3422740499) (lf 3422740499)) (lf 35737416622121) (lf 999917878962077846) (lf 3522857)) (node (lf 88520954929289) (lf 12752183446) (lf 9445746397715736690848) (lf 3318163)) (node (lf 1008911880453079192) (lf 141300197728433) (lf 15906676909) (lf 14227767303))) (node (node (node (lf 11342585993) (lf 13087719478) (lf 11342585993) (lf 11342585993)) (lf 1044931881915957412) (lf 1712209) (lf 3326211)) (node (node (lf 3556941829) (lf 123159664394326) (lf 3556941829) (lf 3556941829)) (lf 132503030849705) (lf 14564368537) (lf 3506485)) (node (lf 2214813709) (lf 35738221977645) (lf 56631493189671) (lf 3244399)) (node (lf 1351717) (lf 46734412128261) (lf 1974385) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 14564335815) (lf 3080313)) (node (node (lf 1695889) (lf 131954281152576) (lf 1695889) (lf 1695889)) (lf 103915728511141) (lf 102157552558725185994768402) (lf 3490067)) (node (node (lf 30238650343447) (lf 16644030584) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 15101305045) (lf 3195205)) (node (lf 12819112095) (lf 4228309023) (lf 16712016103) (lf 3539321))) (node (node (node (lf 11074084997) (lf 11543273516) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 13826097346) (lf 17248788669)) (node (node (lf 82209907429036952849055752) (lf 16107724912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702699) (lf 1761367) (lf 3522845)) (node (lf 6715326495144419672198) (lf 103366241058964) (lf 53332690051105) (lf 3539285)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 7449960491) (lf 11543830572))) (node (node (node (lf 1630343) (lf 12080242740) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 14832738445) (lf 141303419248833)) (node (node (lf 84672462880915) (lf 16107823216) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672361) (lf 136903762043093) (lf 3326251)) (node (lf 119307280490633) (lf 4228210715) (lf 7181459491) (lf 3440993)) (node (lf 1335331) (lf 1153027620231151776) (lf 1957999) (lf 15033171975))) (node (node (node (lf 3020038157) (lf 117659958689846) (lf 3020038157) (lf 3020038157)) (lf 1044931881915941000) (lf 62128917192721) (lf 3482023)) (node (node (lf 99516071190675) (lf 136353804124246) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607917) (lf 136904298930329) (lf 3424567)) (node (lf 6241394709) (lf 106115557138605) (lf 1612345298024710182) (lf 3375473)) (node (lf 29140078370853) (lf 13758931077) (lf 1657386792661942320) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 13892911144) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 14564237449) (lf 17181909224)) (node (node (lf 1695903) (lf 1695939) (lf 1695903) (lf 1695903)) (lf 6936768500368374268044) (lf 1531274456545771540) (lf 3293463)) (node (lf 47832447049751) (lf 33538661720085) (lf 1826911) (lf 3162443)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 16175145189) (lf 3359103))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 5436448781) (lf 210015244632126)) (node (node (lf 14026940553) (lf 1597566) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 1540282755446358086) (lf 3227943)) (node (lf 13745439023113) (lf 1396149973036711974) (lf 12986944728738600452128) (lf 3490135)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 62129722466349) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 123157382692916) (lf 22541666164741) (lf 22541666164741)) (lf 1333088032240467976) (lf 663631) (lf 3195139)) (node (node (lf 46730922074131) (lf 1695870) (lf 46730922074131) (lf 46730922074131)) (lf 35737416572945) (lf 123709622509721) (lf 3457325)) (node (lf 972861642219094152) (lf 1414164371210584090) (lf 129757943210180) (lf 3195235)) (node (lf 6644080675) (lf 1597507) (lf 69826438324327) (lf 15435874311))) (node (node (node (lf 112711552868493) (lf 131953610063926) (lf 112711552868493) (lf 112711552868493)) (lf 7181017131) (lf 16174948557) (lf 3383707)) (node (node (lf 117108257235077) (lf 131956428636256) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607889) (lf 6241869851) (lf 3391803)) (node (lf 10478164998020239933460) (lf 105565801316524) (lf 130857454854310) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 125908377247941) (lf 8892402629997261095088) (lf 13892780056))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14542f785350c2627fc503882113da204a2a3c5bb0a0a0ebc25b850f0b8217bc30a8547100e1fbc406880513e3169c492c4f31249151e2a38825104e20b427a85a31249151e2a389e993d2277e2d388608a8f151c27c84f51201151e13a827302c2057c183809b013a02840e8878113ce21541bf840f0856151c31c49258c92189a3c0c861115e08144924779821e08a4043808900b601744ee833d067600040018497024614b405780ad015602940458027004a008c02c8007000a27c419089df0dce1ba4375871f0e4219fc33986750cba19843c087790f1a1ac436e87430ece1af40c08295047605ac2d98569096e08a408789f3141a200440387fb0f5e1ffc3f783f90b4e103c21484ed0c262032506c5bb0a0a0a242e085ef0a2a14d43098a07105a205c410882709e2168c505c64b0c4d281e5048a070db3169c36c4a0989f213bc4754a0784ea05845038307013a0742503c3d1079a18e2502c3f90abd280e3e888c301452806242855093ff13e4277861511d527ce24785c10c1a15b42fb49f1821e08a4043808900b601744ee833d067600040018497024614b425b80ad0156009c01280290046016400289f309fe278433086bd047615a44ff89f10976215442c87bb1026218442d840f07f2169c277842893ff0174000810f0452021c02d8003092e048c02c80230052009401380ab015a27cc4fec50f13e227d4428874910bd27ee1bc89f9842a0cc24fac9f713ce15be412856f13e927de47d876f13eb13d40b049f383021ac435986750cee1ccc36f82950c8a16ec4f884bb1026218442d83f90b4e157a3b7c893039223ea296c0ad0156017402d8027004a00a4011805906da27cc3398709076e14b419086eb0cea1ac436e876e93e71abc36d876f8302111c14a452d8a5a0a5436f86770d66060428885130edd1d2627a87488edf1dbc4f8c8070fde27962d389e48edf12ec42d885110be13bc3a4c1c902c11cb632885508a5b16fc223852d0ccb060435886750e66129224bc0870112016c02e89dd067602b4055808b004e00940118007000a000434c869b0d3a198433286690e421cb43a4876f0d821c7411d89df02d6278413f836d010e022402d805d13ba0cf4114810f015a02ac01380250052008c02c849703021abc35886b30ce619d433b87090e661b7c1db82950b7e129429649e993ce1b662d789088a5b14b436c84bb100e167c40546d990c2167c432452d93ca12ec2964645891e128a2f3c3790c7115be40b81c9104914b6428881310ca0bec13a44bb897223944f3882089730404277815e892f021c044805b00ba277419d833d015e02b4055808b004e008c02c80070006141422385110a260a5436c86db0cfe19cc39c87610f021e7c38487790f1a0edc25d852d0c0e125c25c86410ade15ca296c229021e14b4295860d0ada191430b89e90bce23b44f889ee93d3201c40685a313c9179e4f485e711ca27c64f589ec93df2144325886693db04040af49eb89f2138c47b49e990b621744e7886693cb201c3f789e50fe5179e4f189e70bce20824f3c5a713cb085413949e390b6179e27784b1095a04041fc88608adf17e42f3452d897e14b4306856d0c7d12ee043808900b601744ee833b0116001c000856f081212ec30649e18e42022c003827f0861277e1ba83210dd619d435886dd03020a5422384ff0b6610c24eec0050006000409082390d3a1dcc36049af935e0ee24edc58b0c3927664bf83bc93af0e0c4ae49d58c7a274e4ce875293a3255c36349cf89ae18824e6c3990c81272e37987a10d45272604784310d121e6c39049c7869a0d440cd8138938b0eec4ac83409387167430e49c18a2e12c24adc38f12b60ee24dfc70f0eb31d6c3ac49bd89e2188a4ddc79d0ea926e62fa863d136f26743bb49b581f60cca4d9c361066126c63168330935f25fc31f49ad877e25fe4bf879e931b1c444c68640935704044d4c3790665269e28b84eb09611bee33e86fa934b0dc44d1c1b50775268628781b50a79267e31b8332933b1e843cf499b85c20efa3b1c7630f221e924ccc7910f1d265e2c7857e932b148c29e499385a606b41e04991841a087c00f498f8a3e18f24c6c67d0f55262e3d286f78f221bda49ec93d09492626314855f130f0ffc21b49858f4a260e3c8873c930306ec1df497f8f421c1a4bec67d0de125ee374879d0d4925e64b386ee92ef03e42584975838e028a4b9c7810c1925c604780630d0e1e643404691811e19c4348425383ee0c8a0f5c1eb04a525be0e181cb014525b6378896b8c2e19f43cb496983760eea4b3c67b0e6907a615382a303d20a1a4b2c79d0e11258e278862092c3255c3c5495f8f421d824aec2d304660edc4adc33f12b31c1c4abc7a10de5255600f825101a60d424a9c00f0032088a4a8c5ab0c3d253e30b894d8776252e3c789498f221c2a4a3c18102fe01e40b48167128b002c047865f0f361a22331c00b0cca198a4a1c30b0649250633e8710927f146c21b493d8e1224ee3ce87309273002c21886630f121c8a49bc6750dd524d63c689338f3a1ba2371c6870f321b8a498c20f066124be1028213003d24b62ca824704e924ae11985751253182419f492786620ccc492c21301ee007a491c4710a22150a490c3f90959247e4258913123b0d941c1891b85b60ee248cc6111131) (q (ReplayFast.packedGroup 6 0x249a25dc10f015e02ac05280250052016401084bb0002214443088550b4e1eec513874910be1454103801f141a19a442d45158f76216413982770572028c0df816109ea13bc42f885b06af27a44f1400789de0fe40af856301f2081c00f4001800e02b4055805b010e009c0128023000600041ba832b0dce1bac33f86750de61ac436e8181052a0a4422385150cc21a641ab8120944f27f443349ff93de13fa34fc161037e028c176822784ee09d40f3822689771a7c25d4927924e2776102833086af0c4c1ab833e86ab1ccc28783548d3f08542d3856113ce169c10a827705721714183852d86f20cc225dc4b913ee19a4472433d89f20cee2d78622800f02b4055805d00b602240438027004a008c4ee833d0676001c25d852d13fe204c51388111462209a336c66d0d3d28de4168a3589f2188a519c42b085211242024a31843625942d1896b1059285e33a87568a5b017402d87ef010e02244ee833b021e02b40558027004a008c02c852d1022285c4134a2f927e18e2516c817105a28ae27c8a0a942f017401080590052009405580af021e021c044805b13ba1fbc4dd8813067608a40528027142d286624784a0942f205c3d9881f103615bc19386ef0cf61cd44f1882109de28640b0815f037e03e40518283003d27f627c8a16937712e4359c56f104219a628789bb13c514b64fe8813097215bc410850f06da0a440c086df0efe1aca25dc007010e022402d805d13ba0cec19e8229021e02bc05680ab014a009c0128029004601642968669097528a60e08160944b20e43db8831144a212a50ac6750f1e184a4b5c3bf0e2325ac388466980b208a40128027015602b4043808900b601744ee833d067627fc33444bb80b2008c0148025004e029402d805d015602b4057810f0452021c04489dd067a0cec003852d097628524f2c40d0b051b06309890e897701640118029004a009c052805b00ba02ac057810f0452021c04489dd015a0cf419d80070a5a12ec19386ef0cf61cd40108059014a043c2d9802500521b044f249f384222592360c5a713e609ca25dc4bb0fe21fdc36087f28a5b27f42968a2786e60edc14887090db71e7436d49fd86ea0c8414889fd0dd514b625d852c944b24bc27c80f702bd27f63c886dc897712ec42c87bb10c221442d3827505da028c0df81610c8b13d427784e310be216c42e850f0c8a26ee2a189bb0e6127a63b08616897712ec4f389fd0fba22bc467889313d209cc13a892f05da03dc05181bf02b127a64f486130ec21292511c5050961288607b8332943f286c50e82f304da083c10188550f76283c42d4a1d90a212e44464a1b906212e441f46c185e6083c1364497925e03dc06b43558cea1ac40c0408b8ce61e3430b4007892e021c044805b00ba277419d833d015a02ac01380250046001c4ff86c11022209c3f7808b104213bc1fc83270dd619d43588355030214142564a1989de1ecc40d815f01f2007c10581ec8117205c19386eb0cea1ac404585050a1e20942e7837b0ca218e250bc5a30c451b060128027015602b4043808900b601744ee833d0676001c4ff8497045201643608a158fe2201c3fb82f30422169c13846c1804a009c05580ad010e022402d805d13ba0cf419d800713fe125c114810f00b2008436085b293ff0dc44ff8321142724cc38445b38b6628465088211040e20fc41c87b7141d28362778a0c942321143ee88af11ca080c507c4ef003e283607c815e940f0fe42b146c1800e125c043808900b601744ee833b067a08a405680ab004e009419386e90dde19cc33d87090e6a1b044ffc371076d1b0608780a5004a00a402c86c113ca169c4f9c211106a1edc41e827505da028c0df816109ea1294287884293cb27dc4f1c50f09491b0602c85b38d8216ca4f0c6990da31e6c36849658b9e15822d9c89312ca2112003c497010e022402d805d13ba0cf4114810f015a02ac012802300b2001c2d98821104e1fbc40984ef07f2040425945b38b661fc4400880707f2169c332c2110ac516ce33283670b66141425d89e28ccb12ec332885110622596179826c800f125c13c805d014a00840038811104e204c10d837d0b9e0a94041877987ea15923b3c3770661001e24b80870112016c02e89dd067a08a405680ab00b219a4003476192761e32334c367076e1c2c33a878f0cd11d0e1be83308cd3199433446c18b4e09ca334c2730c2a27a22d9c181076e154e4b286ae800f001c114810f0156017402d80250052008c02c89fd0c8a1ccc33a86b101170d540c04007892e021c044805b00ba277419e8229021e02b4055808b004a00a40118059000e0014001800102461a6434e86610cd21b44360871d050208ec20483550aa616dc2d983b70e0e19fc3b085728ccb19944308211106119964f38627841e21122d9c9fd0cc9125e1b684968a5b2794403451582d6278227fc4f90c4d125e0878229010e022402d805d13ba0cf419d80010006125c091852d015a02ac052808b004e00940118059000e00143bc83b70e121c2c33986750d5e1b6c374878f03020a5419084ff0b66278421886610e3e1af432e823b0e861d9c28a49ed8c8e189a2b3c4b9040a03dc2a3c8a3003d14562b485bb0512151c28a8801100e1fbc3f983f90b4e08542b34515851214522e0c485085514562dd85050b82) (ReplayFast.packedGroup 6 0x169c3c0467586d6008c01280270156000433a45158a46190214dc3670535128e00080ad0156009401184a30a2a0cf43f488bb0cc2226228ac33d053622ec3f485148dd70e041a7467582f61ac433a86eb065513fe2d784fe894702ac0528027004a00a401180590042289408789ff094612642778161067a236c3f48899149206fc05182ed0cd228b62d389088947043c19e88eb11321d2425149ff90ce16bc4ff4a25800202b4055802500460a6c1b8833d10cd0a6e14d817a943f16a430e4a118b5e24924ddc47d0aa11ace24284f50aa119a613a81e704ed0a7e1868326849309140514007840e09ca000c10f015e02ac02e805b004a00a402c80070fde09244dd805d000e02b4000829f0156184c3c786750e160d9c1e0429f905a0a0e2d188268493000402e80070492167c4134249800e017402c8029004a009c055810f00b61fbc4098a25050620b440b87b3103e02bc05280210d662844277874902c2287c0df824901450a0e40b84f90405000602e805b000e1fbc08780af0156009401480590cd226ec003805d1026016401480250156043c02d87ef0cd202bc00086b28493092451c4001800e01740108059004a009c052810f00b61fbc3348a2d102e0004408837b09de1ecc5268a3105d60a0c14f81e714722846508881494ab0df41048336946f086c4b2466980ba001c02d87ef146e2894409805d000e206c01087b300b61fbc08780590052009405580af09722084334882509ea057c07b801f14aa204452ec2090e8507ae3ce86ae800f016c0038a4f03d529662e5863883d7001c02d81eb14b2203452e87f314a229543f84a5f848e09ca52eca2503d5296e1b889de94b3016c00380af015600940148a271002188c27986691009001e0f58007144b0dc405680ab004e00944efc32b14b21ba2497c4f509c6238c50c88ee8e3b27a4214842b07ea123214dc5530781001e003829b13bd19163b9871c8537016414d805513ce1f7214dc007021e02bc0558025005201642d384b90c8a13d414d46d98c2619dc3c94645800e169c457810f00b205840148025015602bc00385a709720a6c0e0815f01ee0294010801f125e125c051823f04da0adc0f644978866119c234840508490a6e36c88e4800f043c05780ab004a00a402c8021000e1f2402a80570f76279c25c87d1146619a427a87d8800f043c05780ab014a009401480590042125c14d8645000d0ba620684cc800f0584430885910aa0844003827710b60ba433480a30382217a14dc20f04ee12e414d8a2494b319cc38483c094ab0dcc507c0ad015628d224bc49703d6043c05780ad01560294012802900b20084507883106e628d638883c0941f0ebc25c8a0f144a279c10a82b90dbe0c1a512c8cf11ca19a447d84f502c2057c0e0878101460ae41394a0f84ea09dc52a81e7042a13d450786d98cd223ea24bc6d9021e01640108a25146a125a528c20f0e8528d651a8867041e09dc484829b86620a6c2b04a258f92015402b87bb0fd2279c25c84f91465159e323861e892f043c0b28567146a22ec24b88668acf008402c80230052009405280ab021e07ac2b383af04e60ae41838a3512121b7e2e285608acf09dc13a81e700aa289452683730ace29441138a5509f213d44f58901091e143c36f84a094af1ccc3c886b094ab09d402a827702be03dc523892e94a309dc10a8a3510cd159e504885b0ace057a0f5c05b03d6293c02d81eb0fee2944179805914a709dc108880694a3016c0f58a5100021fc2528c7f714521fca527c5a7100d28a62968215100d289e27686228977192c30f41eb821e02bc05580a5004a00a402c8021097607ac51385a71125289e3e18887144e22340038892944f289c1088892944f1f0c445827304ee0ae40518669112213d45144a11861627de4b683268b670c2c19342038c9618820f5c4bb021e02bc05580a5004a00a402c8021040628442d389f70fba16b42cd85a7149e1d2417985b304d207ac1208a1f144e280a0f5c1eb06f60a7a527c09b0b6608fc507c8af141e23922d9c2890b65287e2778a0d147a007a4fbc35713ed2846179828904ee287c5084a4d89de2834525c01f148f0fa41f58428943f0bcc13b8211143d28ae185833e943f19a44fb44598e920a2422c885510b21eec5238a1f10b613bc5068161003e06fc5154459841e1d9a14fc29f054211640414a4786ae217a101c059097602ac01380250052008c0108a470db2080a515c23f0145080e08782f304ee09d41018055145628245058a499176283c4754a2b8e9228ac251c90106d6128a523c0590976291c2d788670fd222ec3304a4785e609dc108820f10c129161228a3894870aec520c197014528fe3248890947b0fa41f58435113e12342124a3b84820d4251cc3a3069528c60b081bf13d2028a513c3a5069d286e176824504e927a623384690855128e28781810d6219d437587330652182c251435586aa278a36fc73703021ade33e86b68d3f1dfc36f466186f2249a25dc10f015e02ac05280250052008c02c8021097620d4330869f0b4e211234fc8350e92210c34f86691422281c41f469f8f6e20f441a869f10961d24421822705da028c0df816109de0d5c41f469f89f227f434f46dd85da028a330c74910861edc41c831d1436278c28787330cea1ac40c0851586c2))) (q (q (ReplayFast.packedGroup 6 0xcca4d8c3ff12151b2e0dd89028ce719cc55d83311362245c54a882f1582226c33983610c5a0df442682d315a6240c0da8adb0d9526ee2cb861c93632a544178ac1113619cc45f88df086e26c455783610c660df442682d3158e240c4dd8a34955f2aec55749b1957626c2569c4f30c412aee54a882f1582226c3398367157618b41be884d05a62b4c48181b515b21b2a569c6330c5a2b0444d88bf11be10dc4dd8ad295b71884279890315b32b1c48b85a312152b4e339837d152a20bc560889b109a0b4c1b38ad909e62b4a56cc62d0ce60df454a882f1582226c42682d306ce188456946cb952a20bc560889b109a0b4c1b3861f15a519de33b86ca95af19243104ad5811e1c9c3cc8686957719cc1998673117e1fb455d899112152aee560889b06ce2a544178673117e237c21b80f7101e06b448585cd07ea2aec2af85a315a728d448b4a95917e237c21b86731216173410a8a9495a30b6c51a4acf8f16185a566c2b705092b2e1238a609593091c1a649bb834206b44dd880e958f06d451a4ac18ce60de4560882f13f2242a4aac01901a625541a882c3069d2b06560890a889b11342258638958b123c3b0c6170ec2127a561c38107ad2b063398379117e237c21b87ed0b9a0fd42af85650b4616342cf81ef1322086c48b8911122a213416b8ac10db3097436c86ca958308a4119888306a2034c1994abf9136192c48b46c98f221b2255ec21b066d2aee16582d3109a086c15384530ac92ae61698a348d5316242b0467b8d5219ec3ca8614956f26fc2a14ab58c8e25424a4c9490d912ace0f78330936326c43394ab186ce2ac2391c72308612ac60d683ba955f0cc4339479f8c3e15f42c186470f3d2a2e09784cc8ce72a2c434836b0ce6242a556c0ed155706ec0a04aa987060ee2553c4f90c412a9627086209547192c44d4a9b87060eea54cc5a50c3d2a261dc873587020d32339c869061a2a6c1918a89122e03cc339889b0c961cd455089028e6b1bbc33d87350a1e168c55149df89ca1882339c86901e60c3454d83230dd219cc3848a89122e2a9432386491532245448182e105b606d4417884d13be08442b04aa581e61bbc33d87351542240c28781b513be2a8e2af83ed0949277e2ce85a5122a20bc17089de954313cc54fc5a30c392a6e544891710d20c3445f88df086e07bc2b085650b3a1694224844f122a20bc0fb884d152e226c1b182e101e60c9437486730e122a6454d83c0953b13dc3104a9b834206b40da880f120613dc2a84a998c920f040da8902952f0dec3258638952b169c2b04a93825e0d3a548c13306a12a3e07684a0951b25b425c4a8b917e237c21b85cd12152a265428868950f091c5274a8581e62a0e1b58a7a95030fd42af4a7f86d629f60798a2894f70c345144a7985f618120a7c14f04d926ee27a89ba94ef174c31c403b87ee00ec22d4a7586d228a2539c241069928a6514861894e30ffc2b24a6f83f2098a536c2db14d70d941dc4a69821e0ba21cac22f072a0cfa533c3f309aa12b2532c61902821e54531c75b0d5129861a8834d021e0e040a083b714af25243534a5386d20c34129471f8b1e1c7a4bac1c112e9293e0978350949b10342c68582949308cc19f4a29926a0c92512c04b009a0d0a50ec23304b9256e185836f12b507560ea844f086d194e2ce86530c3d27d630a89350645261e076832a8e731e8439c492f838a0be41ed49278b1a281a451c98709591e7e16285ea8e9304ac0514733871e0ee238fc2070ac11ad63cf87a10dcd0bbe17780a28d5f03fc259467580ce0fec214466185fe0bc4051465d8cba1c7c218456f8bb6148c32144b9861a0d8c19144598f36197a14dc59b081d075631c85c9086d073e0e7809303a908fe05680ab077d05f624784c082f7182c250405d91d21934471405b8f221cca012c3990681000611f805d00b605ec3f78001021e02ac01280290046016414d83af0ade12e40be429b8046009402e80ab000205ec056829a82fb05f4410429b8536205a11fc17b00ba19d4409417b80b608fc0bd87f71452016c11f805902f61fcc3fb8459149e0da433087f088b3016c11f87f300b608fc0128027021e000418683290dce19fc37e835b0702203c1cc84588cc30bcc52944a3881a13420bdc36702f5125e390843082f700940118001015605ec35786730e1202ac05683c088b30d3c3fa43558cf61ad211fc001021e02ac02e80a5004a00a401180590042116425184b9047e0d543e187d10e9205f43ec435586c212e41aa8a4902fb278c287817c86ab0d5444888ab0cc10d561b084f5144a249a11fc4b9047e1f0c3e883550e921f6211fc4b9063a08fc50e88a30cc108fe25c823f092e0d544978a5702f5125e1aa8a250cc2224211fc4b90a6a13d4512816102be125c0e080f70146007c11f89f49493228c4934a0f842a0cd2251c367141e128a24bc89f092d24663c6891893ff0c344ff4a3d9126171444b4a25910e1d245124a398732226a518c7070cfe1bf41ad449793d2169c24b4a25948e16b451e49ff92da0ca23c0c6a1086219c6338872488b3008402c80230052009405280ab015a043c00084a3053619d442884590f0220c20beca5702f91e06428874910be1eec42c836d06aa216c277815f02c206fc051885105da1eec42a885b141a007c11f866904da) (ReplayFast.packedGroup 6 0xf0438586a70282043c08d885511ee1e1c443c2e9121d21561c181ad01d20b4c1e0870b0d4e051c030805f02821c3c3ac870912761c1c37e895706261e1c3e48855022e044c44387c50c9218742cb88d11162291a443c0e90a1e150c252845f07c2291a3e3c7c710df09f41ac47c786261f1c523485584560cfa41cc6470b22187240dc64913b6201a3e6c85b100220844758875107e1f343f2888d0ff70de432585fb8c7212ec1eb83dd0bf60aec1d6809306091f961b681ad05a62b8c27088e08fa3043c59a47cd907e208440087cd00321f4444683791416192c19886390ab6088a3e8c36d06260e0c55881ad05a61c1c4ae8ae312ae239c47082e9021e009447647cd86da20041898107135222341c18ab1035a0b4c383895d15c6255c47388e10b2e103459185828f930c4c3e3c27b06b11f1645488c90fae25123d0c30b0f320c9449986f48f3b0c3c18886628f37115422884b48f330c2c1a040838036151a01fc03f01051e4600d87728f1300544aa47878626275a00fc7e5003d1e163ec87868f071ebc3c2477f8fd21e0a3bec7bf0efd1dce3e1877c8ee31eec3b945478fa2151a3b4c7d50ee11d963f087688ebf1f743b2475b8fda1d7a3a7c7b30eb51c163db874e853711a414d44378f9a10da023c0470e090fae02b83ea87bf1f1c1ef440f88d2103a3a6c7cd0e99102e230840a88131184204440b87c6102a204c3e3081110de3e48436803b007421b4013802610da00dc01b086d007e45b801e8f0f22ac00f47858ff6007a3c1c8bb003d1dfe437801e8efb221c00f477390aa007a3b8c8a7003d1da6459801e8ecb22bc00f475f917e007a3adc81b003d1d3e41c801e8e9b227c00f47058f8a007a1f5c3eb003d0f7e1ef801e886b10d400f43e987d2007a337c7050cdd1b1638286c48d431c1435046858e0a1a12341c7050d05023e3a7808e80171d3c00547458e9e1d32333c7730ccd1d063b987708d731dcc35c46bf8f121afa34dc7890d351c6e3c4871a8ab31e6c2ac44978f36125a32fc79b0cbd1cfe3cd87688e2f1e6c38b46798f3219e2389c7990e891b3e38986ce8dc31c4c370468f8f221a3a345c79d0d151bfe3ce86fe8d0f1d6c34340318eb600c234bc75b0e7d02de3bf80b68d2b1dfc3be46938efe1d92281c7a10a0503463d080d08c1b1e1c306468f8f0a1832345c7830c1915663af85588a071d0428140d18d2a0342343c69701a102de34980b6811f1a3c04746798d0e023a335c68b011d00c633c8030801719ac00546678cce002a337c66f0015251e1b6894692ab006c4aa4a4780962b82218c465086107561f481d493af0d944eb4a33948e28ca4b8c04912e12cd627082e88ceb13bc33a429b87d60a6a012c3130049279e03889e6847b013411e4239809a08e2090c04b024108ee026823a8ab30f9c2ac447b88be11ea1f8c3e107e1179623285e48a5f118c297452b88c614aa031c04900c5102e027840a8813013c204447988be11e2092c04b0249048e025812280e70144039448d88ce123209cc053027104ee029813a826f014c09b425180aa0942127c055049d14c623585308bd711b42f5453388d614ca207c3eb081d17b623685ec966713444634b31881a15f2597c48f02361302521c69d0d1b1a3404749738246116600584590d31197e32f800a8e071c4c38146fd8f421bf23b6c0c114851c86099834e87531e844b943a7875202741d3443188621794390879b0ed91b5e4ce878a8ce30a0421886710dad1cc628f84c6826b04d41a746f18f2e1e34389879d0de21cc456ecadd06490a8e22a845705452cb609784c8965701c40b146e988961154300408b81da022c37445298a52149c4e44b298bae161a593c09501260eb2592c46b08ce153a591c229067d133e20684ce8d1b1dcc3464b2188ee0b8c2fb4b1f83de09c258ec3ed08de101c213440587d2101258dc40d098d2c6609484ca962f04bc2654b15891e127a124c34f069a04ac1244b0d880e2c32589c04102152c460388160961f0e941d180a2961b0fb42114b0b83ee209a36ec2f90db92c260978160960f1ce43c54b0580d60312261c48f09852c0e2cf855e9603043c57fc51f09952bf610b85608cb71e6432d800a8e331e2438c4afb80e209d23c7c78f0f221dea57cc10f080e130a50bc58d0af91cf608d81af098214f450b873c95ef257c3634af5864a25e424f49ed88ae020a2d5c5ab13d92bce30a878d0f3a1cc40798add14511c96392843095e303b44bdc14712f60c92577c30d06c60c92576c67311d92bae1b5832495d32b1c169884c94830d441a782c314812b9e122834c95cb03b40a34ae387060c4c1db895913212b6e02c8ada95c3045c08989448dd31ba43988adf864e2b76305849e95b708a4130499182360d0217ac2f505d6028a371c6e3011d26260d785428d4f1e44353493f9216228e4d8862911be22fc33988ed127e10dc3f6898907fe228c2b284b50c36245c4c8886915b30c34569c0d906d628a24c8c0fb13212b0618689f48d571e5c0a3867d8cfa1aaa517c4e90c411a26344808e936319cc47688bf11be10dc4d888bf11be19cc4768a2f122e24fc27684ac8de725ec0a3467f8de619fc38383ba945f242c46f88bf0ce623b449f84370b9a0ffc51784b50aca0d8406c832d14f621a255dc4b5155f03645144a958202)) (q (ReplayFast.packedGroup 6 0xac0108b4911670e0c18987cf11422304476836715621c1c4ab86fd133a0094338833f06b218fc08980890456229e2db87e580161b5414047cd9692230a3e3c38306260a3c31087c700561ab41be8ab10e0e255c4c88b408f8f11ac23388c30a9a2d2a356c6390ba6004a147c367051e008418983830d5a192432387c70fe21fe43d687fd100a202c3c381b50e0e1c3c3e689570dfa1d640b4816b067e0d64491822b04fe24e23e3c7c7169223b23e3c3830626191c324899b0e0e255c5248991004a043c5a488e1166a239a356c38306261ab43f888010f8e1e1c3838957149226ec40446ad87060c4c356883f156229a43838957114d1ab64d883830f0e1c1c4ce8957004a18fc23288b30d5a1f92459c38306261e1c383895714921c2c36482d306ce18742cb88b3116225725a2c6471673164430f4a6b803600743824a31909216442bf49e18bae2cc24cdc787108621240dd899a8f9b0b4c1b28a3107711e1e1698a6a851f0ce43e6828f0f0e1ffc356883c910f18e42e989d68ce30e641898b45004900ae443802b11d620344338313070606b41be8a5d15621dfc383870f12ae1d6419989911492034c47b890f09b6103448084d10a1e2ce2015c6710fe620043fc87ad0ffa0c4c1c1837d06ce2d3c324864714ba2014407880b0f06143c0da82e10e66031c38387090e1e0ccc4ab86fd03d624ec3ac80d9067e0d6c0c084a50a8608bc1158167015200ac4a2467193c219c25a5c383062606b455887070e121c2c387895712761a9c3ac8b4693c30e0c18981ad15621c1c384870b0e1e255c49d86a70eb227825a0c4e110b927862798b468ce30a2442d88a111820c4c1c1837d06ce06b455886ff0e0e1c3c324864712ae1bf44ce875911c623b4474892306b20cfc1ad863f056216dc115816b0ce1221e5a089e1101a219c189838306fa2974558877f0e0e255c19989911492034c44388f693c30a245a587f306260e0c1be8367169e19243238805101e202c17087330e0e255c37e899d004a0cfc1ad83590c7e1904117822b02d2059c2db82810a4627840914b4f8c72174c5a6c01d00361e0a5a5c621169306b41c18ab10e161a9c189870712ae1c3c3ac8709127619245a3c0e9028e050402f8061168e143c2a184a508be0f845a24b47915223245a2c955067d2d0e580853c96832004475831307062ac438389571322292447088e711da1f4401246ff8c72174c041c01d01050a3e14786ff102620544168b3f0ff6205a59fc7ef06260e0c558870712ae264459ec4e110451bfe14787cd0dfe212c41887f1106629a43fd883494d303a41c18ab109e61384385884310821a9c08d8aaa8dff0a3c3e686ff109e22043fa8a3f0ff621aa51fc36d05a606b41e0870f0eb213cc270887910ee143c51f853c8dff0a3c3e686ff0fe620343e387fb0fed1f1e1c1836d05a60ee4387875909e6138440288030a1e06d429e8523101d1bfe3e686c70bf6226445c87e711b2219c18980e906da0de459e8651122e24041cc850f035e29a40a3814100be01844aa833f0dea1bfc3e34955845e255259ec63913ae2cee2e689089673147c29e4b3787320db418986fd133a1f241ad86410d1a05ac3a5852a8bf717ec39ec64b115e143c44d84e1111e123c39e45fb89e613842fd87768e7b148c39e45fb891e17ec287873d147f148c33945fb912217ec42f4777911e21742fdc3790bf51b1e1b382d30d5a22e446c838301d206b41dc87070e161a9c0a3895d02811ab61b384e105a603a40d683c10e0e1c2c35381470282046c45288c507062572147c7cd0f0e1ab43638777051e2204101886a93af007400d877e915f192c51f4777902e080c41646c79096080c41a428f86da0a3a356c7f704062032147c9d7113222e43f388d901d222bc328864f122e240448983990a1e06bc16b8a690282051c087811b12ba23dc35686c70ea61ddc0c0853d0a3e1324206890f0466176c12e828f0be929a618986a30d4a255c37e81eb067e1f240c0822b00ee251a457c31311b21f9c45c89b1073229a4457802500be018437a86f90dfe298c1ad8359028206140b4827d15c309ec4a24a69821e046c47b84cb05d2147c4878641131629224ebc6210c961924442888911362244074850f035e22fc4eb8a0b8b46224a45fc8af117e046c44749d7873201644e5895712ba00924e5c72f0ea612942a183ed08de10b24aec06100be0c4c4ab86fd067e1f244aac22b148d22fe1cc8313115e051c08786a312ae22ee5248b35112922de2dd863911260de443048b384c208cc42a48af8286272c01247878f9a0d9c3c38833110220543fa82d3035a0f0438787590e161a9c0748141115e22ac32488791106143c4ca48af821e21dc455864910f2143c57f853c91572a7c43d478786ce1e1a453ca490c3a165c423489f8a3e190448b48558b2e168c48247878f0e204440e88190fde20b41898383156203a40d687070e121c2c37e81eb0d4e050444f87c700f2215244fc07710ab060428788250c922a7c41347878f0e1fc43fc87ad0ffa2034169831307060ee4383870f12ae1bf44ce875914921f24404881b10722014405850f036a248c40785430a7a0d6429285210c7e11dc2db89c88f0f03a40d6878706260e0c55887070e16255c3538991149205044208a69108d1e1e0d680e905a6) (ReplayFast.packedGroup 6 0x192455887070e16267435386c904ba08a41a8810f16d628c45b4890296d723f45b4c0e915552d9e2d184e10c452d9643488630bb60e2431f8b6392fe2ac25b0cab107820e241b0833110d12d7e10d874296b70b843248879110606ec1c483bf0e0e2674518887d16b62d7628a887696b7165c323840d16b315f42c182c50bd52d5e2ce861e96ab168c30f4b538c7a261425f4b518a1a1c925a5c38916930ee45a0c97f146125962c58964966b2cd45a0861e968f041c19a4b418b46201a59dc5d9092d2cde314855e966b192c3fb864710160b8440783890c9220144eb8707133a28c44048a470a2a200a52cc1b50a85291e2708a398b2e188a518c5db0c7d275e1b383b88e83138454f46ad8b7e16422a5c46f0bf1069e2cb857e805700ac0d3854b0732245a2a5c8990a96245c40688eb0d5a244c45f884b12ba0de44338a530dce1bbc4ab86fd133a298c4b387590c821d0431f495d91b618e42e48886917f0dec52c46ad901a236447588b90d5a212c16b88bf10ce03b41b481f714a61e8437386ed12ba19dc13148bf91b60de445bc6391676221e00989d68d5b0dec46d86ac8fa3236c425837b0d5b1ab4443454b91d6152c40645918a4214944e4455180c206e40a3454b9132245c32789130ca2240446c87e711720c4c2a5850f035e0a3c351872f0ea629ac491853d0a861bdc29087a50c7e176429284771391152e4ab899d13222924012864111ee243c087851f09450c860a3814100c2291a0d3c02b034e152c2a8832081a3124c08980d0864322fc2c8832113611bfe16a807705290c8618988b70dfe20fc0fb83210dea2644524802511c21f4447343218dfe20fc1b4893306411bfe461837b0d5a1bfa45bc313116e266c37386ef12ae1bf44ce8a6312ce1d645248a2b0c8218fc11485d714721d0451888468e8328ac1178025022e0c4c524899106d20d641ad827f0bca1d04280874b14d614aa51cc313116e266c373899d0c82118c4ab8a2b0456009408b863f144a264437686770dde1d644b38a630dfa0a3c2ec8a3906c20d641ad8501166a14ac3a3874b0da21a3414082d500c207dc1314b35862629aa51cc31313361b9c4ce864108c6255c0128117021e29244c88a250dda1a7c377875912ce298c31c85bb14720da40fb82d7052a01dc59b8a6b8a6a06bc5a34a3990822cd4423499b969e294c1b0883d0c7221142e688bb802629aa45bc37b152e174c2e78777919e1ab400e873d80361d7a2c8c8bf111a03b4444888506261cf441a836903ee294c3d086e70dda255c4ae86771492225430f8591112e0b5c131473d81da0c4c3e48361169e1e84373810f0236255c45d888e8bf7124c24f454b8a9615461cc8aa31361152e39e83390aa21fec43483390ff6216c45f8313116e217c2a588650bf628022a5c3390ff620c416b899b132229243bb854b10c5276e42c86390b92227a45bc3390ff622fc18988b71322292401287770fa2218a45bc3390dee1e943208523154a1dda44fc01d0036004c3b845518e7a226c44f8891111a22fc1898551112e266c4c88a49111e2d0444a4551906a223416b899b1322292444788950a9713744ed85510a9622dc237851f0bf226dc320499b86721bdc3d286410a3e17ec2a5489f913622fc44683130672227c44b899b149222542fd883893371bdc3d286410a462a94447489f8626227a4b9c01d0036004c3b948bf8626192c4578647112e226c44fc89f0dee1e94459c6410c7e148c2eb85db111e225420685970af9227e4c88a49004a223c3e888948e7b227c14c873d0c9628e244fc85113de21641bd8a9710371ab42e9801d00361dc239ec2990c961cf4446429986fa18e43e483dd05321d0a3e4c6390ba6222c356801d0f211cf6325889b0c8e225c4578889110a06bc074873d0a1e22fc02c805f00c219c44ab86f713961e942cb863f0bb62252147c22f0bba0cfc4c5863e834f0ce43fb864b051e1fec0d38399101d069e3f9864b051e1fc41b483131002094c37386fd12ae1ff43d687f914921f2440480f3034e227c287881a913f1bbc1aa86e70dfa060403b886f128d069e325828f0fe20da418982530dce255c5248809034e206e40284f31035069e37389570dfa192c14787f10f9226743fe87ad0366069c346869d101e0c4c012864106b6148c363c16902450a3e3ff837b12e500ae14788eb101a0e0c01580ed16922bba015c28f07060c4c40688eb0056212c3c387070e16255c4ce86a71322292447b890f0d8e06b40748141081a043c44f84c880570a3c43388db133600aa147c28f06160d8c1c188b316962d445a7883f03ee0c86073832096a30e0c373893312ae1c244c88a490f0e0eec1dc8841108e06ec1708843168221225a5c3630fe22ce63c387091266094a459c36306160a2459c8b4b169e039c19081fb11652d3e076832496970e0c5a4c9330e122ac25a0c4dd10712ce61c183630616200407983250dce24cc4ab870914920eec1dc8809036a0b84402880b0c922ce2599c4e10c3929a6104833092e71ab45a747cd88e227223e3c40709911cce0878b32851f0a3c18983830f8e1fcc3fc87ad0ffe0df4015836700421ab43248647100a203c40582e10e661c1c4ab86fd133a009419f835b0c820644066822b0a4625ca3e3c28f0f9a1f1a4cdc37d04320cc23e6c2890f9a)))) (q (q (ReplayFast.packedGroup 6 0x1944480830d11b618a4443890915560c9c377835512ce1d641b581af0a1e22aa555c1ef0ef12a5e2a085f30c8528fe2488507093d14e62fb85390c8526e61ce8640916f236c2e68886856f0d8c1708aef12661c2415b83b880ff236c03f88b7122625743188887121226de1fa8b02916f01fc46d89b1110e22dc1b083790c6222641708b4b121e1a8448448b780fe0a1e46d88b680ff220446d828711320de41998331008201fc3148887020e00643c482230d430fd42c6855e8823176c4dc407f86f20ccc19880410fd2236c52e877f01a618a43c48351069e221c12683c9161e01fc0f44287901a23ac14389130c9a240448b8389136e212c20887070e121c2c387899d03d61a9c3ac881b06ca06ec074850f155615440bf81810a86059c0b4807b08f60494350872a936f06ec46d85cb110e0d9c074850f15621c2438781eb12761d64455c181094a150c03a83ed08de116a143c287121113764db85f4850f0a1c26e884a8e470b1c2f5469f80b2051a26ec8eb05c20d9426e858d147e243a26ec8db0c52157c1fa888688231e1c15bc389122d0a1e46d837d0436173c19b8565110e010c22982a5054e0adc455828685270a4c20840838026020a14cc3790531104640084110c3e168c47244118c961924323888d11c623b447481bb07120b841df8707133a206c51888e1148e239a149c4dd082104460fb89870dda1a7c37786ff052a0a4c03d807902211b361ee83d70a970e9417a44dd966a03b42a58af109ba1c8c551829f0dde259c31084f309c223c436688fa92e723f436688f28e47152c5aa4687870228c2088c0ed061a09f413d827f0e461c943318691092605a408886868eef222c4b944dd8a9613742d18b6b0eee18e226ec4dd152e2dae1bd8892952f12ec3e444dd81da173c31c8a9706c2157c30e830d07da2d3c3778967094a2a3c287848f1122137444746ad95de0e243564b1d903619ca578c1ad06e203b457789330e122dac1dd46cd891e1b32551c1f71089276e1c48ab0915f012c02481428a9703b432586490c8e152c48a889711fe1e461c48aef06c606ec356ca130775152e325854b1416192c35682d7106a1e4444946ad8c96282c3258893061a22bc551864b0d5a223c247852313b61e4441a836914a62bc437386ef00b21ce44b38759097e2a3c58e854092f325e436646ad861a2a8c457864b111222143e089db0f2220d41b48a5315e21b9c3768061133a1a5452388950bb628c42fa863d073616f43564b43968605023c8c5cf0c96222c2af8561008a0fd4105879093b706bc457454b8c9203b4170854a8fdb1c1c4ce86428d972674518465387220e4c335454b95de0d8c499870907720f041c486ca882310442a587ed10ca276c428865310c1276e4328b7513b621925bac59d10c1276e43089db06c217144d8855f0d920e2422485fd0c0a175c16589ae8fdb1fb430f829906f2225c2ce889285330a645ba47ed966a188430f8aa516f20d841be84f3035a16a447f884911ea0b4c24787ed07812de630f86390662156c2d489068a971044015854b0c3e2dde2d188608a97152c14c8b7506f2282c30f4b758c3e18e419883330ab6010411188ab8032041a3fdc2990ff5152e59a854b11552db62e686c8913f0e24320481b87121452364c859113d152e552854b06c20b843648707133a19cc30f862105c20e245a584f30b2e23cc28a88fc8d932dac1dc454b85c218e42dd89b107121b2442e881b10621e1c383870d133a1a5428a864110be147c2a5854c8d9318e417083310c3e0ccc0f7855b16da1c2c364825d04522dce1a6835103362dc6069813896db26c41c486390f0e21143bbc5d30eed28fe5a586729037216440d86389157213c5b6837d106628fc4554b6d8c722d942e6887a96cb21cc00e801300361df2208cb350c9619243238411112e245447f838916da2d9447a4b6d96ce241a5b4c50f0eb214f23f6c7ed0e1125261df894904b92d1e1a78351058629860f382508823192c0158b35082221ac4578aa313de298444a85db16d2223c291863d0f521a5c0be810f069e0d441618251003200440f38b4696d3192c5adcb67112529864578aa30c96291c447848f0a46298428a8381069e043c26087ed0e752986457848f0f461fb649d86cd81d218d6287849e88232cd4170864916b629845b684110d9a07bc19883350c6a03643f68b618b46158257cc34f06a20b0c12846cd85c22db432486cd16d110461708a6116da192420881ef06620cd431a80d90f3e1fb647d81bb16c21c1c385899d0d4e2aac087834f070223c428a890a8f3f162c2b0441185c229845b6864908221e7c366c38107120d3c1a68903021e08a40dd825d0d9a19dc531870d15560f0406c836106651e7e1708b6d0b2e2ac4383870b0e7226743648b71091e2be43f6879e95f318fc2eb825d04520d4457c858096e31f543cfc25d0452271c1a8800f0032034c19a833306fa088a208cb6b16da2ac438586a70c5a19242c586230f3e232c208479f8c96162c311833301b22aac087834f06a20b0c1d5809f082318a43cf84110abd2db6324885f10d221741c48b658a4626345584a6185c219245238b6516ce2db40f788fb06620cd40dd836101b22d84530870b0d4e2aac087834f058609445b7c0190022041a5b6cb6916d70e243394b6985c2) (q (ReplayFast.packedGroup 6 0x1e5c4a089d6801303a400445038036007a25ec3890f0d111e157863e88830f9c189886c8817141c29e435f809601240a2400994d600ac004867286bb10f421d84a4847b0b844b5411388be118c2a040b38166125a004c6150f2e25044ed80088167127c22084a0801318543cb867d001215441ae80898c2a1e5c33e8061028e02cc05881430aa202243c6893b050e1e2c4ce8b6b115e1e4c34a86cf0bf209842fb82630b62176c0ec81130c160c4c18d84a1047a00bc0b7c65f0d79044e0ec8287133a255c089816f0e7e197c01781f9094a111c2e1416f8d7a1d1c343823c822707642498113075208f42ac86bc801305bc004835d8316224432688968317194432788fe801318543c6893b050e1e2c4ce87970cfa2dac45787170f2a1d6437e8957147e06bc0a0814700be19c4004839b0c7e145415885e103160d7c30583190636127c3378b50831728fc14380cd024a1a6424b850d13c610ec2a14009850e267438b868906ba267438b866b0e361a3434e8739001204942478523097e0ea431e856b081505be30a878d12760a1c3c5899d0f2e19f45b588af0e2e255c58e8b7902de29940a3805f0ce2062a1aec3190636197a0c5c68d0d3a19e438a8009024a2b140c58a1880130a1c004425f821e079c1a8416f8c2a1e2c4ce87970cfa2dac38b88af163a1a3434e874b011e1b0c344878d12760a1c36786e112be05bc248835d0c12182c18983190636127c250865f0a2600bc02f849715fe097c0a185d9047a18f425e857286bb18543c5878d12761e5c33e88af050e267438b849111262dac37e89570d0e140c2ab865f00be050c092848f158a0ea4289817102f2125c2dc835c8a07124c5ba8179093d1246248816b0a1613f428145578c2a1e2c4ce87170f1a24ec2ab848f111e14ac31e85d70bb622542068a168aaf0a1c24f83a90a26155c24b4b75850e1bf42498169093e0ea41ae850b0a2616e424b416f850e19441bc816f0c160c6418d84a10cbe00bc02f833104c623ec16b821b108505be1bc8651133a255c3438b7502de0cc41b68b7b9086086c47d468787322644148c64109fa14aa0b7c99d163a0a1c19c8333066207bc0208107018e034c0b7865f00be097c114823d0d0e0d2a0b7c1ef0dfa23ec10d884305ae09f41ae816f05212de630a878b133a2c743c6893b050e1e5c33e8b6b0e2e02a60d780a8850f0f941f084a08153051c02f88af0cf21c544ab8671050e2b140548a1894d729ac3394aff915e19e434687150d3a0fc4001805f024a050a1c2c2cf070a0ee2535c02b15fe03a45354b7590d6194443c4a6b8c2a1e5c4a089db14d52dae0c489b9028129ae30a87970cfa1e2c3ca87590f1a24ec4be89570ff6213c428831307321944535885e95ff00ac30a87971282276c57f44fd892213f424f400980122cf259fc0ed15dd2bfe19c802b15fe2144328864f10ca03a459f4b698922141c2908502967f18543c5899d163a217c59d87b90e2e1e3449d87970cfa06bc2878ac5050d116622c8124937306444dc4b3d8cf21a2438a865f0926127c250818b88820fc20c4c1890316190238bc46508c618f21f3c3e507ce0ea2143c141028e154402f86890d1a1c5c34e828702492cee29289b8966b16f42df8496965317e42fa847116752c761cd8b038bba18fa57fc6150f2e25f4578c0ed0ff70c3457542878926127c25080a98a1a0fc2015c02b105a0a1c054882f102a0e0c18987ef167e2ac43838957133a00944c88641021e2bfc41142b7903e0ada054c821050e205405488170ff620bc1cc882106261fbc40980ed06d60c943d086e7021e046c4ce88230c82147c265811b167902a63f788190f62207432586490c8e205c412882f015220aa555c5d70afd248e31f8229165102a60dd838306260d9c074850f15621c1c384870f12ae1bf44ce81eb0eb20cfc1ac86410c7e06044918543056616dc0548590927b086419746ad81da0a661b186ac850f0a1c41586470c3e16744134287850e204c41087ef127a0a640d6828710260d9c30f8aab105d0a6614c8816927b192c40b8649104a20bc0dd836701d224f43118aab904e0e242c588290a961eac4a083bd05b62d7c408493d8c96205c1b38649104a20bc0dd8389104e186c32488250c96205c31686290662157c10d83ed10220b6c1de850f127925e65b388268fa3206c2918b690f510a1e41082870fdd1e462e2855e856f004c00e801b0e9d0a1e14382b7102d152e1c48a30856f03b415b862101da2bbc373899d09c213cc4118b1d10490ade1b18649104a2bc441742878f66207c325829310220a1c310861f061a03b42d184e109e62c2c41188250652123c4bc429386f61b32143c81f0f660d841b483d707ba152c408407f874a1982015c02b052601fc143891311b624242e289b7110d0a1e40688eb10ce03b414382b711310a1e48b8791101a23ac3e8890110ce0c34076828706c20c94373899d121222dc46d888708fa1a842a6890f0a3e22ae2ed863c8fa31e4445582d70fa122ae475880d10ce0c3407688d90fce22e4455836106f60c944258aab0ddd22ae1438791901a23ac43380ed1156244c327864d113224043c8891695e306ec3564aab835e143c531835512ce1d64491814102fe127c51f816702d2123c08881250b7a1e02455c8eb101a219c07682b71132) (ReplayFast.packedGroup 6 0x2ece37b87a50a292ec6270840e975f0eac1a74bab8b9e2eaa5d6c48f097d2eae108879e97530e4416883be974f03fc259803902bd1abe1fd86ae8f9b11dc3e64ba58236264430584c0974718142fe82bd0bd92e862d48b3297132e243834b9f92fe26025cec5990c3d2e6e2d7861e937713b44dd4b999276127a5cbc0f512892e56073832a9727148c208410d933a18f2084c109001e0432517c649145d2e461d486e6953b192454e4b8f8b46157a5c6c20d06612e2e0d781409713267428a4b878b8a07542af4b85866618dc31046df8b421b7a1c6c38d170706a41dd4b818d2a1c325bfc4d7098d2df623f845a8df3264437c8b2e96f303cc5bc42ef85fa0bba5bcc371071e1e825bac30b071e0d025b5c041020d2d0e531875916852da60ca8136885b121421640e580be03940a34aeb81ce2baa3a4cb0f069a0d3c1268748822b046408a8944862b0c5418b865e93ab148c4ea4b518d4e1d5a5a6c5230c7924962d189248df31a5c37c49d593aa14ea59ac167034605fa594c39916430c4c28a898b13212bfe2cb886295e30c4c1cc8a4915ab262c5184ac382d62da2537c6d70c2929b636b86408323061c0c8853c830b0e1c0c283ba86370c6c249868a830b06141ad439586260e52044c313022e02224edc2290699264e167839107711d9e10d876690330e6431f45e18bc218fa226c5d90c7d0b7622f84630a7500ae1f283e1093900160a384a500be0fc2001c02b0012000c41087ef0c321e5c4a0897d000a20ac4c98817117e204416e881306d2266a16ec3790c72172415b400590421fbc30c879712fa000c0028817105e0b74578881285bb1e2c4ce8b1d0f261a5440c87b1103a0de431c85bb056e10e422685d310222b0c320863f0a3e17642a688250a42164459d82dd0d0d001630c879712fa250459f8813000a18e44d882b70712174c5368810800b0d841be8811035a2b42001c8210fde18643cb89410006193c4c9881680071fbc41589db102e1944417882501d218643c986950f2a1d643cb867d000611dc0dc8541028e050428f8523015a043c41185f70bb6128c41440038c321e3449d878b133a2cec3cb867d12ae1ec440e81af163a19ac35f8147028225c4001800506260e6419f8a19946208ea4edc7ef0c321e5c4a0899393b620ba001c66b12e21a6c00180291432049203fc3dd00fe0f5a4a6c05f14dd07c60f8822b04b91c6e19f895506811026204857688f316dc140439786260d6a044c3970681017656a8478801300ac004880100ba200404483610c321e5c4a0897d0e36216c18680e706491c6e1b0837906fa22344c9883e81131c6c31c405d81120d844768aff11d20174327888d0c320e240dd894c95ff23b457f885b0c261e5c4a0897d14d6294c446837b107d2bfe476837906fa2234457c503107d0226457885b0c261e5c4be830d0112020c073832703de1de44724a6b87120b841b183b88113184c3cb897d14a6022441f48af91da1c6c45788e90c9e223450bc61912d71e5c4a089da915f020c47688c111421f3c457883f05ae25ac446865111c61864472878b0f2e26743678b1d16760fd42b2855f03de087c106825d04c6151c02f8061018e19ac2c68663045a239a4b5c50311d922be472821b06611c6e47285cd0105140e38884bc8113174c041c8c30105002601580090112203c28183610c261e5c4a0897d0e361fcc18687c981e60c9238dc37906fa1fdc25e87f08a0718e405485cd100d02a63ff8013142d0226004802b011202a433942d585aa098a054c6150f2e25f438d850306c2266c4328861015226dc364471b8c2a1e5c4a0850306f2276c44b871b112626dc3bb473d8b3e15820d5c0610356051a38dc6150f2e25044ed8a3c8a0718e4059c0b30b8a173427ec8d7003a004c28140b3920e233c2e4801d00261cf2054c8650b8a2182044c67301d218643c5899d0e2e2c743c986950f1a24ec3cb897d0cfa02244578b6b050e1a24348875109fa02a4059838107121c6c1b0899b10a20dec41882d70f911c6e31c85bb12d629ac16583d889fb18643c5899d0e2e1e5c33e8b6b115e2c7404486910ea21a243c6893b050e1e4c34a80a901660e041c484fd06f20df438d88350f93124459a8a6a89fb18e42dd8a6b05960f643e440b3850e1c5c320863f09fa14ac2ec848f01651f263e4871a94d722bc34482870bf217d41ae85d90922125a054c6190f16267458e87970cfa2dac38b80890f1a24ec14380a893370c345a7496b912621442e7830d13351c6e16b82e110690e861d0839f0d1115662928640836f01840db8146801300ac00485590e3625ac07987f2942f1ffc5a6496b81b226a43fb471b901e1fdc32888050c9e202c308878b133a2cec58e87930d2a1e3449d879712fa1ff43d687f9147e1c6c3f9830d14a60c9c3f881ef100e07cc0fd85cf0aca0fb425084a50926143432f866f0e4a1a242ec8b208e371fdc32888050c9e202c308878d127628fc3c5899d0f261a543ca87590f2e1b3c4f1850f07da1c6c16b87f1100e086c3a5c5cf0ac91c6e1bc8b3b163a1ff43d687f90d0e110c38d86410c7e17642f885910e7f06cc2a1471b87020e643fa834d066208a40f7825c8d0f17e459484770d11156640783890ab2202c32688050b7318543cb89410ae70d9c4d14559901e0e242abc2e10c26))) (q (q (ReplayFast.packedGroup 6 0x284467858b190a0cc45c68333043e055a642c433119e162c46988df15e221ca641c48f0a462e620abc25102ad320607e832e94c3165c5304c7f93021c1c4ab87391749235e27088d698fb31ac30f4c7b869e0e043204c7786f20f7263ac4bb18d7168c4674c5d85c22d2a5c0cb810bed162e2c58c5c93af31742c588ce91af11a423584c68867233c46b843308da119c059859d0c8e17f201cc423007201ca219c8db086602cc46b846708da17fc2fe864f11be222c16589d698cb1c441dc443391b610cc6328467016611b446b864d0c020b2c46f89d78c261e5c4a0838913ad319646d84330c221e2c4ab899d18ee31d44398c65119611a423588df0a2a231c635802498f331e446f4c758c221e5c4be89410f16267437e88cb11be31d442c8c79913a1f2c22e830d167612e4577836307120d6c01683b90776032c1da4c7591be232c234846b1036231c6128c750e8531de46d86110f2e235c219883d1282233c2d0881f097a237a639c38911bd31c61198344886702cc46b846708da222c219881f05f631c2219c8db086631b643988df15be08a411988d318a311a4236858695bf184c3c589570bcf0c4c62844339116235c2198adf119631b432787ff118e179c42c86170f2e25f405988d708ce11b430082f714a620f22f3c8df0a46185c3ca8759035e02cc46b853d0a0a193c2f34c6d911610cc3ff846908d630946368c7318de216263ac20904321d32639cc6d1186222c05988d701da31cc41e81f70c9e185c3cb897d01160cac28283610c7131ce44580b311ae119c23682f718e3193c3004c6d88d211ac26a84c695bf235c23380b308da195c30082f7107a10cc3ff846908d6185c3cb878d12fa24ec63685050a2e230c0748ac5118e3094637885903ee2b7a637c37906622dac1994c6d88ce11ac31c83cd0a9910ce46b86190f2e25f432788d708ce02cc236860105ee20f42198a5310b110ce05988d70866193c1bc86390662288419980410e9a04040f3851d06a205345924c6b821e1342634c2290db12c960e48b2498cf01043a64c65871e237a631c97d097127a6234809708ce13b421189e907f601ca630c1010669317e09784d098bb11a4236857c98b70c2c1c7833e95c706b4571415786a2034c3a6403582ae00d4039478f8f1e17d250eca13128527464e88a1c98b3255c4ce8b7518af2c04320477b8056038c32f45398e161dec29c83be94e3219417088128ba3082c2e88a7098ab209417088fe98a72194518886296bb2d7443c4c5187320cfa627c51b16c93136077879c989713b449045f18a4218f42f8853a98931b5c28a4b07960e1842623c1fd0f390ad632082b50c79311649d8ade98871a3434e81249883308c1a681ed057e0eaa61fc5a9144d30f60fd81f30cc52ff63d28640955708a45554bd98a1e03cc2478af4861301ac0ac40d181be0342181c303012a0c2259ec287167904461ba8110979701245e54bbb88ca2eea3e6c45f0f992f360268bcc822b012c08a452988c614a22c8c4630b2104c600a8130801309540044a41983e2902575c58f17f926de1868aea81a30c5c0684789801e1e22034c5a700d1171e2e389b6976317145ec48bf8c9e22fa45dc83d1175221e46d888688a7015c5d8403f88a600fa14dc0570535103e02b840e885b13d42164c3b86f22e1a5e5c06100be2f2a61cc0fd04260cd261bc11b171530d607780e103e60b7c4a2467f8cfe28aa52bca57028104ee09d816098670fe42594c318e160efa37cc5230df1303617c8c0c8833134420c84ca93cb091c4f24c2f88061592616c3810a2930ae0298057099930a64ce863e938f307c4e34135961e04d40514c278b4612ea612c13309a1308e1a8819b069930862f68602983f014c02a83508bc70e442f1863e80d301a410b8276973306d42878b98983b0814109875a98370e6428a4b4196820ef260cc36110360e244ec440588a210122c0c5d70b01305e32388e8982b191c47f4c138c96191c44b45598c9622321d0c3a10ab21a225cccb990a7930462878bc682632c3c09880a2868f0c4c1cc8346826304c41a74c0f85b61fc2606c06f04ed0ed60de83b506b2076c154894498170de41c48898981317140ea85649383134c4e04c0784960d42602c15d006a0582112c00f00320892601c26f017a09ca600c0f301ce20025cec599048e15fc1238b9d0c8e1c8c1a64bff848e16642bf4bfd842e081c1f5858297f716643114bf98c260e3c53645858b3610342c24bf786da0d6a5fac30b13e92fce0798ac49403139c50045098a12148429e4bf1845209b25f7c12706a12fb617c82ed161e028c1a9c12b06a52fae0938a0c97d304bc26c84cc93cb166c4f24be786e22f962878af297c704ac0b04be182c606540af4bdf82f628a25eec07104ed2f6e070832497b316242af4bd7842a1b7a055c0af015615025eac30b06452f4e165827497a3135c2584bcf92fe25a25e6c22f045625125e5c3150d112f260dd8515028a19f43d54bc78c82274c29e44dd89ba18fa12bc30b128225f437d825707712f162ed899d16992f0e2d2862284af0cfc12b83229783162c3114bbf83420562379c6f306550376344866b0cbe1e7406e8324977b16bc5134bbb8bba17644e44b9997321d525dcc4e106752ede0648120976b132c1a882c3033a0eaa2f9c5f30c7d) (ReplayFast.packedGroup 6 0x25044be8385193a20ba1c2c363193e1fac45e88dd0ae612e41c28aef158e0e1c61a4c9f836a027a64ec3890ae50b3e3358653059e0efa64bcc971041326e40d88409933206c4114c97918222843e7830d0712027c25c8aef06b60ee40fd8c5e992b06f429b81fb03e61dec3444c9386c60d944184c91835214f2647c3631025302e27c89011132245c3e8c1b513d61f4450447538ea614f24ecc36118160df442582d313b2206a646c0f701fa1dfa645c0f701fa053460387849913148c28a898502f91d4e3a9899d1035260e4c187a51035321e5358a13942612e21dac09f07722bbc25c80e301ea0ed2642c38918cf15cc4bf881a972f219c475848f18cd0616247830d06c6206c3d587a3128225f4381868b1326027c5778323030a077c0de80e3172d31f64a083b898f307dc25c8a13097931d60da80f3053131ce1b8832a98db0814109877e98d700dc022842691af006446b4ba7825e13645f48ba707d5319e0798b9898bf032c1da4c518a3602a2626c24706952276123889c85ff0bfc3024c3b8a621342604c1c5037e028a602c06d02c52fb610b82070efd2ebe0ae8163025a01ac051438b87160b441dc4b878026006c00e875e97030bbc4964b2f8496160a003c241000d074604a81d0965b01b4051476d80ca30140af876d008209b2592c1b50531160611484070b01161e1b1888e8aff07bc137c2cb04dd0a6e2c3829b0afd2c3e1b1888c949b146c4eb4a41940a17344f44a27848a028a4f4c013003600743b449d78036004c00e878492eb004c11043ff88060ffc4b7c4371237006c00e83e891bf006c00e80130ec9236e2e3888691af092c4e348d387f612ba467c3ff0969232e2e4847f0bf9231e029805506950ab615680dc8dbb146c3bb403980721b72461c0391875227601c8bec911700e46044131807204c209ac03902691b3601c86cc90e700e45c3474980721d22177c03905dd01fe01c807e852700e414940138072004a00dc03900350bd601c82f4803b00e400e485980722c3a3b6c0390ed9092601c8248907b00e45204661807219820eac03903a9207e01c89748fff00e44b740a38072028a3e5c3f70845166625680430961150628d8886898f0b2c13b446d8c962252234c517087b10f425643cb87960d3a233c4d51241117628c8886887b0fcc4434433921e23dc5268908814314f421e8540813f0e241b183ba807300e446d845d0c3100e6643803908d211b423380390b5e027c51388c2813f027c46f8c750712222a04fc43311be31d444584c713ae1ffc2cc8873091e148c050809f0ade1ea434b84c1021e2eba2ccc523071e2cbc4c2856e898f235c463449597020efa233c8d30b3215f222ec45d10b210cc3cb894108ce222c24a8873123a20f45288038892b1e2c4ce88df111610cc050809f0a960eac26388d288bb119c4458c7308ce222c1b184330f16267401c845d10e6125446f474d81e62bba22ec43308ce222c3cb894107720b44172897d0f16255c5ea845d12851cce1b7891a876b06a41da446788ce237a2abc4770e7d119e23383810f16267401c84330142027c1d684959462234c1238c5088d7009c4b844678aae21cc3c5895708d211ac1898467092a1ffc4c88733068112562ab887308ce1e2c4ab874d10b21e64087874d10b21e5c4be87cb1286036424a807100711f2e3a6836b10b112563a6885908ce1e5c4be878b133a05640af81c911960dac4a180f31186136424a474d80720de44ee8a210e9a1aee1098c808aaf1e5c4be878b133a10cc46f84c711a622ac46785570ffe00e44db89fb10b1155e46f8a93118e148c465865109ea2c92263cac9007107fe00586bb03fd00e601c881e88bb00b444e87cb08ba0eec3cc8a2b0192061c09cc1d9128900e601c88db027231b224ac8c70a2a237a233c39911bd04e62ab888b0072236c09c837906f6216441e817792da294a09cc4330072236c44e87cb11be04e426388c708ce232c29189e907020e6c1ce834f069a043c0938b2d10b2184c3c587950e7226743ac84c1169a12542ec87cd0a8214ec0bb8a82965b0cc419981e718cd119e233813893d300e446d871d94de1452263c46908d6317a09cc03911b610cc30c87970d9e155c445813911a6314411484c710b20cc40f7825d05ae20f43b388ce898f00e446d87ff083b18643cb897d136d04e601c88db0866237c30c879712fa1e2c4ce825508d2028404f846b0ad228c41c0834f069a094400c81e7119e04e419884c710b2294c41e85cf0ac210742b244678aae222c01c88db08ce11ac3288b25039213ac26f854d1186231c282848f0c221e3449d849f01b203cc19988588aaf31cc2ab458b989a0caa2abc03911b6155c2194157836a0efa01ccc8518fa31ac63e8b2d0072162c3ff846908d62dfc461815710b2237c0e9c1bb0d5900e646389d7190e09540e98039119d025e4ce88aa807314d421985ef08d2025c23385a300721c720e9c9d718fa095430d89e9190e275c29a8c790a0a31f412a809f012e192c0e98002990f31ac63e4c7982ae21644eb87ff18fa192432588cb1116237c0dd85230a7a1d4c3ae86fd133a25044be8c7898d719244654b2d8c96222a4ebc4f918d6188a2c5c46908d61394596415798fa10cc63a888b05c2055c1b089d711a6192446588df036a0e245a0415784aa)) (q (ReplayFast.packedGroup 6 0x118656389d31045033e0a98b8101762172055c1530156236445c87e7105a23ac0c280bb11ed02ae05580cf0c2502ae18e856902a60ce409e80bb191602ac38040bb825e057c0ae80bb10790f8e09783b1899a132c25984150a6206640ad40cf8f2e25f44a0878b0dfa2c3c64b40ab8c2a1e2c39c8bad08c2148c0be84c5096e0f8c3ca87590f2e1b3c4ce8c4907260e4439e80cf0a1a141c1d880ab172d0ec629182610ae218f2067c39305be0ec406786528e030e24596440b8a42102a347c68f0e010ad6509809e82a713e40a984e311f2240c48b84ef11da123c3b082b502a62efc43487d1024e307419a47d1856a01c43e84bbf82a632640a9889b12062f9c48b415389f2054a3e8c159069e07460cb81d10755054e15a81530fa22efc093814d18be0cd25dfc7d102a60ad45df80f701fa28ec3c24bbf82a60ad45df87d098bf08141098784977f0cd410a88fa8fa3054c448890110be18543cb897d09de1d3447143b581b22bba0a9c2b5076a054c3e88127029a0cd410282130ee51f460a98899056a138c44784ef111a123c3e8876181b2143c3b047d189de2234038852302b206842878385995e14f20a9c7d1076a054c27184ef070a239c47989d38a4617fe4e9881a870b0ad403884ef02a6138c2078bbf0a4623841c48385036a143c1b3861107121e2c3cb8795133a25043ac854b0c7e0ef42a188f50bae0b2c23782770bfe109c109821508092efe2778bbf0c21274e4e989a0977f1e2c3ca899d0eb2206c4d088e0898703f419a43b5876a130c29184e3111d130e1da8bbf021e04bc655888f098622625dfc3b5113218443c5899d18f50ed61da838714112e5e4e485df16991d4e3a984630a462174452c7d3114a2c1e1868363145227d430a8983805a0d8c18683890f161e5c37e894106b6027c62f83b8913f18543cb8941013d0ed65cb810f076a27ac291898302f90ed627183b489872c1c0be43b58c2a1e2c3cb86fd0e7225044be83e30986227c231852310ba0e2418683630769227e3c5899d113d2ede06c8bbe972f12645db89eb0a462e5a1c2c6110f1626742d683850a46152c47a4a27918e289c1a54bb789c6126464a834f07021c72574c63f0bc6177c2c84a6d836a2f1a3a9c389070b29b430a42b5856a330415a882f1136240c1c289170ea623b4080833306c20df45744753856a20bc48b889b120618643c6893b0f2e25041c2875311f2123c0da850f093e036465c475382a60ad444d8903070a04bc664834f06c2331a15ac753198a1d4c6558753112218443ca87590f1a24ec3c5899d0e721f044448339027a143c271888f0a46123c0be853d093e06445db81b305691d4e27c8753104a0e144808c9b8c321e5c4a08cbb01ee03f43c28b9994ba32b23a9cb990ea613e4416475397321d4c41084d919151d4e5cc81b50a1e138c41185230ea52e6627c8b98982306d46084b99870a2e6466684b7193623ac668c101036a27641994c9b999e3344199837d158f1864563878b05a6267464d4cd181ee03f4080854714ba332a667c361066603dc07e81010a8e29741b9883e999b0e1c47b84d911d5332e56382d3107d33260978351069e0b0c12881e706612e661c28387036a27ac291848f13b20ccc06c8b98998f0e04652c1b5129d0e166528385198b13e444c4385994a054c1c2885f1206240447e83631986191c5ab88fa97232e4425c4cc391fe31545a54cc189e22bb24bfc97f013d2b76499893b15b932fe47b84f111c10ece1d9853c819f1a6c06743e387c60f944528523097d326627788ec898b012c02784c4992b21745f388e09917208c5c0ca6f10352cb630a878d12761e5c4be89410f16267442e87d3118a238447984b91676027c57786410bc63252543c05116591cf63ca875905ba0e4c3c587390a462b140be853d176e06f434d86528e47171439e4153983e2a1c1238351069a308c097815317021c8c14d4c0b848e0d440978c23069a0eac163829a950f302c308878b133a1ce4645889111362a1c60f84e3111e148c616810f024e05340be8335111a14541c0834d0eee092c28d8435008a12d2616cc2d069d322e6058c99104a184c4818a87191632f63cb894119770ccc1be8cad897a210a64cca871816326441786150f2e25040da8cad029a32e6199836106fa32e44264c999816184c2718c99150d32de291817c99331e5c4a0878b133a32dc0a6833306c20df464d81b5193232e616983c0996f1e5c4a08cad869e0e042b94ca98a1e03cc58a4a87981632b4448889b19522a1c65ac735111d32b66058cad10be240c659c61519631e2c3cb86fd128225f41b5830d0712027c577816d06b532be50a8756995b302c6548cad10d22a1c42e87358c221e2c4ce8734995b302c654861515131e5c4a0836315111cd612387350a292a2612380710b3609d41658a889953302c652cca510a222446548be5195713bc44642b58d3a0ad43464ca9994a329e1b58850994b302c1c2885f1206232445487d7104a328e30a8797128225f41b18993186a327464f8a350776328616f8652993f06940d8866a993b30f42c54c358622038451440a18a7a0284283849697070e4c5c140cf976e04840678a28975b148c5d647eb933a145445244c38096013c26187d28b17162c191438598160e144348387871216e21c2c6150f2e) (ReplayFast.packedGroup 6 0x13c426c89bd15562ae61c78c6695570e3c2dc88f685fb13e417e495992b2179a544c8ff182a297e2ce887285fb0bf439e4993932623ea51bc2df03620efa4c9c58d146d0bf617e84f9019e21ac1cc88990c2a1e2c4ce899285fb033c17e881510420e3c28781b51512139452f8822951320541c785b910590bf627c82fc944b03cc4a142fd85fa0e3c51288eb0a1e06d427188f714bf148c5e34a41809601341a24a2585fa284e1c785b885fb033c4408875036a2f9c427887b142620cc1be82fd01ee03f45c6877c85fb033c17e883294270dcc55c4a0d911e21ac44c8a0b8c321e2c4ce8c1a8943083425049d387fe12d24dec881170221da4d6cbb31449264e2718515111d260e1b78b3892c72204462c7bd10da21c4583483d8bce2aac31f47358a462fe2304c5b70b2100ae3c6893b00561e2c4ab865f062a124c1a080c9093d17fe10f820d0e9d128610f877c85fb0df455e41d18c3224220a9c12f17d202ec51d81d0819f027c49f40a1813e23b4339809f82a6028404f82390676033a11cc07105fa1f62067c0cf11222264050809f02a608e45098cb48473028403881530142027c17e80cf112a22443e184a1081e223c291823907fa1822067c0a100e2027c050815305fa1f6406782fd12c623ec50982fd12c61f642ff873511e11f66080815f066a30e4029820507d212ca067c1530142027c17e83ab0942103c1fe8239019e23fc48088fd0edb18443c5899d0a95033e47885230eda243c47380cf0c291db6291860992121b5c483423987fa16b411c8a33042609da250c12f01762a2c51d89d2819f033c3ca43b58482310217ec0f7024e057a11cc2ef05fa04ac41e8be2813f028404f81530675027e050809f1202217c11c86131512224211cc09f10be23f448088910fb21f5c45488c9014209540a983390c261e2c3cb899d12fa08e447184a1081e0ed4093812b118a152c47f43b580e20ed40af44a1825e02ec51d80f9174d08e6309878d12761e5c4be878b133a257c1b88c3501e62bcc514832b0a26142c304860b061e178c250802f0cde002c39286c30bbe08e42ba46d78c221b5c45541d1941a03fc1f5409f8142054c04f88990f8607443b68cb483a321440508153112a0744207888f0a461f0c308878b0f1a267449d8ca9111a260c093812b118a22ac44b498380e228ec0af8a0d01fe1dca4b1c2470b1e2bac52f476d848e04bc5458a91189a28ec3b683ea918b01c42d682ef0cea2312380c5ad0e01231e07f877e918b19a452543fd80e2169c003842b08520ff4525812702c2030c41e41d182a601c4097816103a22a4a452c8cd0fb622b458343ab8132026c1d588c6883723dc46288a482af0c345c840a182ae02840a9841b0c45161e1be8a5d0e860ccc02080f70f09106e2d188fa830b2bdc2bc41578142054c0c286230506055c505428382022e1425841578142054c31086470c460e242cb828302ae148c28a87ab0f5225043ac81b506ce0ef44d0882105c2305a0abc15710450a0e311812f15160d3c20d81d102c1055e1c488f311ea152c1708156830b02840c2828288c32f04449428382a6282c3114185814206142308283137911860a980a1030a11844de85870ad22bfc0a980a1030a11842c38bc112c6191c1c4898311e1161e4b186470b0e29c43b0838902af1eac4a08156930714543d5894114d6241a45ac98d0775161e64289630c8e23cc47a858718b91c06244842a830b02840a981850506188a0c2c153014228e438088b50fbe22c4468886311ce061447948b58c42191c3118b7706c6317460b88f50fc622d446a81848e0318843238623025e02ec54580d908360e240b081a1053229c44d68c528143028441288911202326c05089010c26217c44888250fae22a44648700814302840a98983112a22644c98a13111e29044468a8382020482520c48f159e148c39c899d0982043c6164a13825e02ec2668c0713b303dc4e9c0fd07d5264e4c180a1112a21444c988990c2a1e5c4be830d06d60c8c493c1ef124e224a4c9c98311322144542888c930702840a98387121e20b404f898311ee33442ffc98311ee148c2ff88ea930704bc05d8c071919027e1c3815310ce06d41c4809f0e0e267440d864111ee147c58b47538f2e25f43a947d18b1a29023b0c81b10b91d4e577898309710286050873d919222a43eb88251122240439e8ca310be03dc07e87850c261e5c4a08b988e7b20943eb88a91192328c42f8cbd0c251c063cb863d928225f4055c37101560c6e64e831117b502ae4c98c9f077632841e040a18156226405080d90636223c31e86539506214231ec0d902022234262c50f15890c6e0a98460814302ac44c88851112054c19c80bb111e028444681219866224a050c523027a18443c5878d0f2a1ce44ce875916762eb40be8b4d0ad6043c2ef831b02ba04840d080a10d3102ae0a980ab071211841f1cc6711ed02ae055815307c603640808461036a2e0414c885c88c304bc5da834e882b12f442043e3815612640a983e30ea60ccc667837d158e322a055c38711d602ac4e988f6819f1d644d040ab81560e1c4758153025e13340678c8d06a20d3c0f381d102c2106c20a85631211033e63a88668157054c05580cf105a219c05d833311ee06d44ec40cf82a6033c05d833306c20df42308ccb1041))))) (q (q (q (ReplayFast.packedGroup 6 0xe341dc823705b219ac2b0869b0f3d09be1c786130f161e5c5fa8957128207bc62d83b9045209ba41bc9410b1e1ccc48647bd871e1e2c3cb8957128225f462d83b917aa08a41658b1e8f6b0dbc1c7830b0c26253c514878b0f2e06a40de80e312ae25045208b7518b61ccc091823711aa290a138c7e706de0e3c373893712ae1c2c5ba8c5b071a0ee4114823705960b6433582710d36085c3cfc2070246031c3bf46f1906a212c41d87b5106e2c1a357c6af0156033c27c86f088c3085c23046f1978621ea357c0cf110202ac37888330d5e1df6528884e8de3033c440886b01561bc4427838910f60dcc0da877d0e220ef23bec21505b61b7c43f4763840a084c3be473d836a1bde1b983ba8de32204357c8c510d51186103877c87630dbc3cb894117061e2c4ce83b907760b3416c866b0d120ec429b864087631e3449d879712fa1bc407a877b0f3a07d41914257871e1d8a055c257015623ea1c3c69b024502ae1c38257112220940678879071e02ac1d88bc10ec623f21d8c8ff182a270a1c3c2570e790c5e5808bf884af0c5c12b80ab076211841c38257019e21ac18b80ab0732223c40b886b0d5e048406c836b0a2a1eac4be892706551abe44788951252225c6098a1e88c3095c067886b0732095c40b80cf01560c5c1c3846110a221ac37b80d906d619fc373832b112607bc0fb88350b9e1aba37bc257062e0e1c36e8bd08d5f1e7c2b088950b3a1d8c44b467f92ae267462b8798870f0c5c12b80ab070e0ec65418850870f0c5c12b80ab1132033c435830b15a6048212bc0cf04ae20541c78317070e02ac1d88c67104510565c489a487630e3c23085df1025095e1d88387062e02ac0678257071219fc20a8c6710ba04041be8a55065e26d410c8768882b105463388f3178223c220ac3130466292437b89570a461c1c20a467f98ce21da12bc3b1070e02ac3578363071e095c3d5881b0c7e06d41f3867f11ea08cc41c88f28d5f0ec406783890d5d175622885d48d5f2694383899d16b90ec61c3831701560ec4230c1010c42267c5e843b18156033c1d8884f071e15cc26787068763033c0558317070e11841c781b506e20eec383870912ae24cc5ba8943021e03641d844798b462812230c38906e206d4230887d116a147c2068b7e88c321b41b887bd07761c24499831b0da61c1c37e88710c7a1eac320851f16321abc3be81d7061a31e41ac863f0bc611e2218c7cd0bca10c43ba84730d210e1e18b80ab08c20e1c43381010a8212c2495c36311ee14543d58941134511860678461102a20b43d4c38f099306d456344618992033c230838f06e2095c3cb81d08bbf0d8c0da83bb18b21c1a264c0ab062e033c230830b071e06d41b883bb0e1224cc192849d81b230ca230c8810f7a21b44388ca2862f033c2ef886b07320c5c2ef888d102e033c43580ab0f521274291888f0992118444a44c98a3e08cc2ed8ad514620d1c3d3810f0d26132420385788f53304c310449d96b6223c51c850f112a15bc3d487591126168c24e49298bb615bc3d587a70df61a4c49547ed97661e622c0c9570e7226742c045df862e033c3f688150bbe148c4bc88228bbf177c4104697977618fa29dc1a107791276247853b08de19043d187a912761a5c24e8b0d1759124e2478493024517ee07185fa8fdb0c5c05587ed125224f429186231306165c47949838c46165c5b3890492b329745758742927b0e3c11989590ae524a61c7898d0ae5207607e801e8fdb0c5c05580cf10ea1fb429085250a1e06d4310864710fe0b841b3838910da1ef41de87070e1e26743ac863f163a17643e68542892b176c17083bf092a1c1c23b8471133a2ba23f6c38918211f4e17085db0fda0efa3e3c0fd12791d8e2ed8a3115aa1d8c49546f78dee179a1f3c363071e0c2c4c18a6b190e0a3c2ec870703e607ec4ab86fd07ce2904012835b06b203343f2458194562eb42c086428f6326143214781935a1f4a3a5c5bd0f9915de2498af4894f191c52f43178156033c18b886b102e0e6444c80cf0c2a1e2c4ce895f12ae21ac320851f0a46223c2bb84a7112915de1198c711252043c3e38576862f033c0da8317103a1ec440a8821105a0e3c28786150f161e5c3ca899d12821d641df83bb1342150c1b986e58a4a111c2f9c0b5011e17cc37282e6862f2ce418b89088bbf143c1c78a6c862f2cb41c78b3911d615cc3878759062e142629189a0862f2ce40558b2d071e23ac28781b516ee15cc384893b027a0c5c425837d04362af406c874b09490c5e387875911d62684292851f036a143c2a1850911ee1c1c1c788b911b20b4c1b98317094e243a18bc70912761c1c4ab838f149231c43058317135e127409185df08761e025bbc8eb10ce28761b880f3143a0eea3a5c3ed0e952ce65098b2d819e0e1c4404b17837a0b641df4a339466011421446f78dee2ff2587c2330bcd2bde106821f0efd133e4ab899d18ae0092253c99d12ae1034267810f094d2bae10c8764955708643af4923841a087c3b244a792460d1217ec0af0a8502ae06782fd09e22aac46488a90fae21e44128891120218643cb894112fa02ac42f8101112222a446487d7120218643cb894112fa02ac42f838f0f0e210c47d89d30b9e086c253856495570bf426c84f1019e2aac5064ac786e2253a555c0cf05fa) (q (ReplayFast.packedGroup 6 0x18545fa878b0f2e255c4a0897d0f32316c1dc83bb064a03240ec82ab034a02c407787c4823f02ac100833b023d08d61b1854b0f5625f43e4420189f2047a0bec0f7066905c6510878482430b6c5a5411f8056238c44880cf10f20e3c05589010c2a1e2c3cb878d12ae1bf44ce894112760484247811f10be05f406c80f701fa127c3c289dd06c20eec0b8839682fb01c41c783130bce009431f868b0452043c2b6815911fa06842cd8bd3077d047e015811f112104860158891019e21e430a879712821e2c4ce86fd12ae0e3c3eb88c9027a0c4c2f380250c7e26e4159836707760d6c64f8169070d047e067887906160d8c53e402b805605f408f810109de04820bec11f10a200ac055817d023e033c506802b0156136419d80cf023e21ac44c830b15a6047c01584d90241047e01580ab02fa047a0d4c57318ce1c1c47986cb11e9047e08f802b015606a413780cf06ce08041c7823507c509be1378199163201c43ec4199833214c2137c101165508060808389036a080443b852314462f1a100c101096214140da8389178e147c58c876318c1047e067811f06ce213c11a88668353047c0158499019e13644de838f157232fc42e81b5199e253a08fc02b0156047c0bec4f10675047e08f817d071e06a43d4892a83530e3c2ef411f805612640be84d90f52047c65f417d819e258a08fc38f082900ae015833d0155021e5dc888e80571abc0be802b0d5e02ac08f8899010e214428783990352148c6448bc7021e068458841a984e20df441a8acf06260e641b089570dfa26745618bf706b209ec13f8caf02d22cec44783990a1e1f044428889027a06a41a381230d321a7424b868d08e61cfa0d4c63f0bae1f0c11480710b0a225451888970b5a09d413982ef065a2f82043c11f0d5e0e6444c86150f16267428a88990c2a1e2c4ab879914561e3449d879712fa26743e08885111204f40d4850f01e617ec2d989e3005e021a0d4c30b03b2080208fc6af023e0e3c055813d03520d841be826f11b222e43f3884b036a0c4c63385730e0e1c344ab86fd133a2b0c0128bf706b22cec0b4827b04fa09fc09186990d3a125c32f868d00f611cc00082d9016d09be05581a906c208d61c78ca4835304f41b786130f1a24ec137850f071e184c3c5899d12ae29043ca87590f1a24ec3cb89410e6a06a208fc6af0056047c433873506262174309878b12ae0e3c18b8340835302d41c681a8837b06f431f41a9867e08d41a0411f8d5e0e3c0d4811e871b149464841bd877e150c15785f281c7038c2bb41a98d5e06a435786130f160e3c015867e816b06f41df80b50a8500ae357802b02fb223450988ea805702ac015850f09c6226444780710a4605f430a427193ba288435d877282fb123c3c5878d0f2a1ce449d875902fa127c29e810f176d00ae01580ab04e20e34433837d06dd0e36357838f0c261e2c4ce80f512ae29043ca87590f2e25041388289015609540da850f13420efc372854286df277418fcc8d066509c6357838f09c609c44f5884b0a461cf44df89a084e30e3c309879712821cd439e884084df182c19980d90c6908de39e8830846b03d411b849f046a124a11bc0f50192048c11ac69d0d1a0acc31f402b805622343e788a111822c1c475402b805602365428898810f199c32f869d0246023404383a0840303cc193402b8d5e0c741c7811f00561abc0d4c735083500ae357838f063a00ac08fc1b516ed00ae25b86af023e02ac09e802b114903d623284630c8500ae309878b12ae316c5ba879712820e3c144830b04aa173c108823503b200ac514838d01ea038c09182010d721a72015c78b12ae29043ca87590f1a24ec1b0831f035214142fd8191094a048c017802b0d3108d63c5895718b62dd41c78a410f2a1d643c6893b0f2e25f44a0899d061609545ea832706c203d407181a90a0a0b740c881230d321a743bd82350d1a06f41df85f30a8506a62b086390b42196208fc6af023e2234475883f071e184c3cb89410e79047e35780ab0de2047c0d4888f1126226430a878b0e722eb42d383990a4626744ab8a2b0c8616042b8889483530e6444c86150f16255c1858799096e226430a879712fa1e2c4ce87c1110a04f41b48a29064603d407181f50cce1a7459d8122823f0c2c1c781a90f0201c411b861311b222e44f585230fda047c08e836f12ae1ce44ce827118b62eb4321859b04dd0dbe1b786e70e0e250c5ea83b901ea07d416c82cd128909c6291838f12ae1ce44ce858118b62eb4321826f8ae2243a11bc38f06161e041b7878b0f2e1ef43f589410b5a0ec439988d4835312dc09e823712120dbc1c7830b0c26253c514878b0f2e06a407a80e312ae25f45208b7517aa048c0fa8699115a197a11bc4b706de0e3c12a813d046e09bc45c87e712261ccc16d87070e12256c4ab899d12662dd44a18bd501ea038c0fa800b0cce1b0c34e8123011a2862137c36f071e184c3da8797106e09ba11bc4b706de0e3c09e85c50b4208dc137861311b21f9c3f4890f17621aa438f8afd07d207bc0638bd50dce24dc4ab870b16ea316c1c683b902460b641558a4284df0e3c3c5879712ae25044be8c5b07722f54114857e846f16841b7826f046e2f540f786de846f1f9c46c85a10b8a12dc1b7838f027a1b9c49b827112ae1c2c0328b7518b6) (ReplayFast.packedGroup 6 0x21943b08389146218fc6298aff13c10a0e32380e91742320c42e41fb800a022c043885f0a1e0a0c1c4808703f6217a141c4a710c107ee432825514e206ec42987b913021c1c387899d0eb2102c2a1847108ee0aa2002c08b010e217c43386150f2a1d643c6893b0f2e19f44a081bb10ae1ee4074850f035612941c68543059e10ec38c8004816b18ac004408b8056022c40580b50c8e0e244028c671742200a0e9c5c90c7102d6015808b1016021c402880d03a60e2428786150f2a1d643c6893b0f2e25043c5899d0169074e1c4802b100a074c0f2c3611949074e19987f2816b02d4077c80701b2190425283ed0f5a1fe45d8880915d20d7452c40dd86c20df41dc82d30fe1022e1c4808a811b095c404408b810e022c0158805011a1fbc6088523019f2ee4401408d810e022c01588050f5a1fe40da8c110a4612544018a471011022e2f7802b100a1fcc3d687f90cb2203430a878b0f2e26744a08389019e022c282850d0a0e18e405482a90ba62c5c3f8408b901a18543c986950f2a1d643c6893b0f2e1b3c4a0878b133a26643f987ad0ff202d4067808d147e127c252848f0c7e28c415488030bae2024221808b0fde166c598408d81b2201c40686150f2a1d643cb8941016a0e343c986950d9e1e2c4ce89990f5a1fe43f9808d05c2022c19b85390be2086c5dd85bf0fe102363f987ef042a0232067c36106fa303c1dc408d866e1fca045c38d05c2097429c83b90bf20acc2ec80cf0f99021e04580dd005603bc448888d0fee03b4046839b073a074c1b581af0a1e2b7404341d3861a22343fb80ed0f8222241b587fb035e25ec377896703a5021e40b87550a7a148c043408b81de2234448850f011506e630a879702af25f414f408b81de2244015888d0fee03b4045889906d6261c1c386ee81bb03bc0ab80dd011a225c0f78893147a16742b0408d81de023444641438a86051c057835d08f6018c341872a81bb00ac077889102ae1fdc446814306d6143c07687c1110a222456e86a50f460a0c39b897d169e250c187864110d618fc29282ab0bba205c0fd80dc828703bc015888d0fee226430a879712fa266c0778891111a00ac3fb8157113218540a185050f1626744ab85ef0cb20d8431c81b9102e1454518888f112a0c441148247145621aa0dcc1f71126173c41a414381da1e3449d8a3f0f2a1d643cb867d0f1626743e0888511122c5444786410c7e28c428f85250bba176444a84310a8606e41a08143021e128a0abc0ef00561fdc448888d02ae07944c386e70dde1bf44ce8347112e304c1cb8951102d0e5e53180ed0f8222142a883970a1a0c341ac86410c7e0ac4304439781da0e1e4b38b15111e06bc2708b42868f00ac3fb89870dce26744488157068e205c1c3830b055621aa1c3c347102e224401587f702ae261c373899d12ae1454155888f10d62c8c1884347912200ac3fb80ed02ae261c37786e7133a259c141850d147e298c3e088850aa20aa2188ca310c7e22542eb8584855718fc51885d717fe22520f2c36101de00ac3fb8891111a055c0f28897094e224a0f2c0ef03ca2232154c63f05561902141cb15111e190451884e10a3e2c6c44a41e580561fdc448815701da0c3419386e7133a22ca0abc0ed0f82221444c861501161e2c3cb878d133a25f433e893b064e16cc305830f0622190428a8a8f0a4a14dc57281410052116208ac05f028d03762a880dc81df03bc14188e281df03bc0158283100a0e1c1b0834711fe30540d68b3f07120c3437389370dfa1c2c1ac835b076e059c0b483970552201459f86ef14c603b43eb88a911920b7c3358c3d0b522ccc477814101ca123c08a81e502ad0d1e1b08389068d0e1e14180ef070e2a2447d439792a220921c3c3890bde00ac141880501de0d8c59f86e7126e26743858a3107721ccc47e8c5510862eac47d4347835a28741dd88790e0e1c244ce8933130e07bc51888fd173a20940fb884312ca23ea1a0c0270c7e17740e9897085cf1b8c173433d8a1a11c42a142dd877e1a5c2928a96855714945dd42838056300459241f3926631120e9c02701da01840f98b3c81df00ac077880d1202074c47540e38622038a077c02b01de201447186150f2e25f459f40ef805618543cb878d0cfa24ec077828306c60b7415588c10ea50c5e056802701b90aae28683170c2a1e3449d87970cfa25f40dd8ae505562d3a18bc61500561ff43a942dd805618543c6893b05061e5c33e80ef0f2a1d6416e87528557182c1878311151e00a432d871507e10a0e1f283e111422a3c3fc40ef80961f3c55687ac819f14841d98640816300b43cc80c9016100ae01580ef10d2033c33988ed04e313c4141426f843e0cba0afc9dd14423074640875a819f00ac44d8903122e033c441815f036a18543cb89411535057e1b3889a823f03dc07e875a81df00ac481811f01de13c40af8bc31215057e278815f122a191c4e1890a82bf226c0af884d1216173c23c415f905e0b8427881f7121606d424e8a5a82732744524411f819e00ac441889b122e0e0c264890281630ee41dd8a2b01620aac09c40ef95da00ae067802b10f202ac077885f0626224408f810106ce0e3c277807102c6057c0d0810f13890806388891c81df047c01580ab01de13c45e188fa81df00ac48080cf10f222441b1830b071e))) (q (q (ReplayFast.packedGroup 6 0xba027c46508610126024804e83530e240d4428f873e0a3a130c64d04c10b9626b833a8497193412542df80de1c0216ec1c506110b6628b8a4c859f0de44ee412190960484433417b8fde0a8c40686130f2e25043fe87ad07720eec16d82e505a206943f8866b02f629443f9417b8f5a1fe407986130f2e1e344be893b064a05ec017c58b005e0c92155c1ad158d02c63c5879712ae25044be8b750776250c0588bd4817700141d780ba830f061c2a542a9835a1ab2151c005051b13cc56b428b86ce2d2a143cb870507146453b4277835a0efa130c37d0b96037606e8638811b202c04687f4830f262c012418586b2078411d402f805e1e7202ec49f0c0e15d2027c06100b901360278049009a061413040b1830e02c211ac30d046909ce1708b48849b0e241b38b40849711744ae423f8c661aca031ca2100c503be03884f50b5a1214077864d085a103c11f8213080a2e8a11fc5ad00e213d4139827705720bbc40f812d02c108de035816283ff16843c840df88de109205dc0bb03fe091c1d5834d06a2308c093829b058e028c06f8c6d0b36300a0ffc90f09ee0cea0fdc237075608fc0fd823f03fe0cd41268bef15ed08fe27b8bc0846f249448741ff89ea207c0ae816302562a1a0fdc0f7191a2bdc1258c4083bf29bc51840bb89be04bc05d81df147627620eec373036207720f2c64d08ba15220efc4df1515077616c83bc82430df452e831e81df16b42e040eb841a087c00f40df89e62fea06ec5190151033e5ab880680f708542ff406380c6083c10282130e09018e408821904121d3a002c06300f60ebc24c808710be00ac40281ad000a033c412838906fa210c1b088a91192037438387090e16255c37e899d03d6266432080df10f2048430a890081bf03a4189808917ee26441ac816b0a5609fc14587470302144c24b40dd835a1bda067c3af0932021c031885f071201ec1b0837d10860b4c0678c651201033e03183af0056201424c808710be0e2403d837d108609540e780e90555022e4ab899d107901ee03183af0932021c06e885e80c70ebc24c808700560a8c03d87f30f72214c031886703ca0e2430a879712821e2c0dd80ef019e037c075808b03fe126c0ee81df0751018e1d7802b0932021c03d87f305460e240f28813156a21940dd885710a61ee4074850f05ba018a0f2c3af00561264043807b07121fcc074850f0ae60b7c11b40cf8c2a1e5c3c68941127603bc14380ce81df06ec4b4828d077d01ee17e807a819f06ec3ca875908161e5c4a083bf0cfa1e2c4ce8147047e022c28681fb0c821494141407b875e00ac1c4807b101a033c1d7802b0c2a1e5c4a087ad036a143c39e808a819f0ebc01582a303de01ec1c4880d03ca0cdc30a87950eb21e3449d879712821e2c4ce81b50a1e28dc11e80ef1015018e0dd8311046e2ea433c8681077e2f1c29080cf0eba1d5433e893b028e018c25240cf83760c4411b8ba9067a07ec3d5867d08d6051a03dc38900f60ebc01582fd0fde319c067407b85fa01ea06ecab3054501ee1d7802b0ff21eb41c482a303de126419883350e860d8406e80d90fe2073c3838709036a143c004899d158607ac403863703022d5c03b807b0552202a151c3af0932001213ec04b188506f64c28640822b03ac08a41b78266132a045cbc708c61e2c3cb8795133a25043ac81bc800b00ac0458005062a0d040e78389036e0a8c13e82db156a23fa13ec12110f22ad447f8373035a0eec383899d0dfa255c12a83130bce02241ac8ae30a962c741ad864104fa05ac11d82c18a561d1436142a394a2210a090ca51173a2ad442188fd11fe0dcc09041b7904a06b41c388790546210c1b982d3076e06b4074870b0d4e1c2449d8707133a255c3eb88a9119206dc072835d059e045c08d874705210a8e41280e9035a0df41a382cb18aa191c2e5863903d3147415184570dd20b040f4434786ba0d1c08d88ff182a2e84477438781d206b41c382ab85120e340d6882505a60dcc1db870903d61c1c4ce87d71152000c31f85050c6e0aac59a81810c3e05ac03b807b0b522eec47f438d86660cc402081070032088c2d1861f0c56000a1c3c82510860df43a18a5d0666010408380d3069e0d44161822904a22d1462a894886bb295c1df434784ae264c47e4341862a240450b808a862b022c17ec50f01d20e240dd8ab105fa08de387875903760b7411b42df8376154416f86a718610a0e07a828285fb1c2c38786a70eb20bf40a3431185ca11dc55b83be80c700a41708062846f150c20587070e121c2c4ce893b0d4e08da16ec525178d08de1af80f5094a0d741f08236859f0c5438d42ab86e60f042a9817e846f0aa411b4283888e0b9a0dec38d037908de23d87290e4e125c2f08678828718fc3d2899903a100161c4808710be022c002881302862ad443280e90a1e0a0c3ae8755128224ec11b84a507da21842d286648507143c07481bb081614241c68543067a217423b84e10b5e0a0c351869f13950a0e42987b9133a1a5a0a1c08710be022c0dd88670c261e543ac840b0f2e25043c5899d10a61ee40a18865067a0e240fdc3bf05ca0b720a1c08710be022c43386130f2a1d643c6893b0f2e19f400281bb0bde03a428789e3028e00a40a140058116021c42f81bb04aa00140fd8361050629c41e08707133a) (ReplayFast.packedGroup 6 0x145c08e816f11020e240eb85ef01721f9c45c884b123e07f416d87071696255c37e899d00c6009458e80b682eb028440680cf011a219c1d7802b09d6033428b811d03ae0d8c05c87e7117207dc1c4830d14d61c1c37e899d06b20d6c58e863f0b6e0a040b48c3d0da505be05c81ef075e0ed208ec17512ee1dfa05bc0b7023a05ba05cc0a1101a0ebc01580cf09d61fa428b897702f60614038877f0172244c3268a010382061a05cc08d0142219c0bd8255031a22041c7836309720ad4373899d163a02e20c6c0a1101a033c1d7802b0a2e13ac4bb817b030a01c43bf89090b4e001a0c3c5ad05de19a20c2c0ff11a505e628b84eb12ee05d40bc877e82f7028440680cf011a219c1d7802b0a2e13ac4bb80cd02ea1dfc4168c87122605e6125837f0ba2221a0bac40301fe12ba0b9c04507d1033e05088eb0016244c06680cf03de1c8a067c0a1019a23ac0058913011a219c1d7880d005619342e287e909721b9c4ce84f50b3e121430285fd057a175c40f898f0a9d0336050890881570ffc2b240a182ea0a8c4008c51100e0a8c6258800813f175c11481a6811b0c7406683af011a027c475810102f1027e0ba808d813e0c740668801101a02343f780a117f616ac055880505ca06a2055c9f1100d028627484d7100a3214401408d811a20242768172811b15a461f808c813f0c7406683af0156033c05088eb105a08e4275809e8143033c1d78271153a0282067c0ab063a0334400880d177a1fba055c31d019a033c05588eb02020ebc0bcc9a7005502ae0678255075e2a740554175875e048654e802a819f0c740668801101a033c4048b4510160b8409084d702e72f044034121945e201440188d702420ccc0da8c188243040c07d8782819f04844058647019d0486517880505c206d4126411981fa087c19a40f589260ea2047c0f10e0e07741dd83b9034a0b34348808f0ea21dd436180f50f561bec38180b681eb18fc32085e5085e16dc2da852b06b2123c34740f18626255c37e899d0bce0d6431f82b30b6e02dc2f286c50ee90336151880d10ce0e2409082a30016244c0668bd705462422066c2a3101a002c4898005105a1e1c383899d0c82147c24284f503c9002e06682a9001503360058a17007e0a8c43340bb831a033413e403f807e285c005403f81ea15a407884b701760a8c44080050a6a0e3c005803f06262ac41b3870712ae1bf44ce808906b62c74320816b058202da07ac0bb0546243c440838f00162d8c2a540f181760a8c440800b007e20b42f788f7023603c401289570e0e247c139890881e302ec1518881001623dc08d8187121d02ee00582a3007e20b41c48a5110960b6c0d680e906e60efc383899d14622b2c487403f80160e2401f81ad047900fe1518389007e02ec002800b15621c1c4ce840d09b61cc432040bb91721f9c47b800b05c206b4558836701d20d7438387090e1604644ce81eb12761a9c320863f0356149c11a8bbb094a11140c0403f85460b84145890e8017002c1b38711007d018e1898025163a02dc4dc86c30cda1b1c1ad403f807e0e241dd838b00c600fc0058389159e02e64ab86fd133a290407a8c9f0d7e152c05bc313030a179a031c03f0016001429a838905c2184c3c587970f1a255c4ce8291128224ec52080f5077228dc1df817502f206940bd403f8016018c1c486150f2e0d9c4a083b905c20b6c40a883303f61df2005c06307120a8c44087e7117223641898367001600fc383870912ae1bf44ce81eb0bce00941ac835b163a152c31f81e1019a16dc0b5823b0d7a1afc368865f092e327c14080790a2603c40c0403f80160d9c1518063110217bc1c4891f07720eec0f1886706fa02ea005c3670546018c440831311b222e43f3838905c20a3c1dc87070e121c344ab86fd133a1b6c2f3802506b20d6c31f822b137203342db816b007e03c40b9816d179a19bc00587250daa11d414080b70b7e096437f403f8546018c440838906ce0b841dc8707133a18fc05c83130dfa0d6c0b283590b6e09e44ab8025019a179c1478257101a0ebc1d3803f000902e615183e710cd00fe48482c910960df410d85cf0aca0a9415080b9007d0b26383899d0c7e175c320851f1372043c11487091276095446c88b90fd21f9c2f78289060610cc164881f033e028c0528bcd0a5208d41f784a48523267458142358a16144c34b41fb86e203cc031876d0c261e5c4be89431066205443e827310f5078e0d282d106e203cc0318389054622043f388d906162de44a18c9f0dce25f434d86bf12ae124c62d899d146208ec0f1860c82f71a443a88ac5052102ee416880d06de219a031c17b0546018c0fd87070e121c2c4ce8933133218542a580bb0e9a219a0fdc17b00c60d9c1c483b903f6184c3cb897d0e9a08d2139c58f13e508d6309878b133a0b6c2f7823514a218fc62985d7048e265c4304235875e152c605884683f70d9c1c483b905b6018c151884b14a2219c18680f3046a0c9448786e7048e267431f85d7132e2422031c17b06ce0e240fd8c6512da17bc17082db1022018c3a68a7080c70df4031874283f70e24151882d06ce0b841dc870912661d341b3838904e605ec00282a3075e219c0fd890882f70d9c151880d0712184c0bd879705c231f2184c2070769012622f804885fb193c461402f87c2)) (q (ReplayFast.packedGroup 6 0xd0c19f818f0245032e0d8802d06b20d6c31f85b703b6032c3f240c9836200b41cc80250bce0d6431f80c903b2229a0ffc14901a62da20fdc3fb07e6246a0f5c437003a004c00d83e9095907961cc84ce83c707dc12e41e18b3e21ca0eec7571329021e043889a813f027c40041d78fde0d841bd83790fe21fcc18681d583ee27d20e0c64f1115069e3bb86dd0b9a12d40d3856481eb03d45b941bd80c623b4017880e835313945e141a781b206a41b081a710a207bc0de832b126624620dec1c1037a224a0e0c1a903ae224a0dec4ed153d06c61cd8359056218fa0d4c1ef01b2069c42881b10352224c4ff88990b4a2a645e184ab166d06c60d38ca6835306a40d3885101b207bc1ff8777061a146c2e689210abe18e430d89f7113106a60d38041044a03640828653024222620d3c04101f61dcc1068892834b079c4e3417b820213ac0b14179838e3024015417586260e0c4c8416f8c2e25844c8416d861628a2037c06f084d03d60e0825081df0b84632402f805e19ca05fc0e9098902e6287817e805f0d9c03186150f2e25040d68389077500160178255013e018c00580cf000a0ebc05c80ef10ca184c3cb8941097a02fa077c06301bb0c3453e40b98b8a1934242859f10e618142fe8723052e0af418081c7047d00be04f800b019e001406e87e311aa20ac1c4802f109209cc077890d10ca03cc57782990dce24dc0d881a5133a1c2c05c83b8805f0e2403885a700c6002c30a802f0f2e21944a08215098e0ee2017c00b11aa1f8c0318615158e31943cb878d03620694166897d127600bc33540dd89ea0ebc2e2864d090a167c2fe860510e6158415e829706fe2f5c19687b30602207c602402f81e600bc5ef409f8016033c002880b013e0d842e2864d01b9027e005880b00c600141c480f50fde184c3cb8941013e0ee43f982d304c21fc207ac0cf0016202c002864d075e2f5c0ff85a103aa27cc1bf40cf811e2392058c06305b63192047c0cf10f60e24002808f108a002c48388cd115a1f6c07a886106e202c403140f58c9a0df4143408f800a0e2403180cf10f605b41b988cd0fb614d4047861306260dcc3c5879712ae26744a083b907760b340d28c9f0d3600942f3863f0ada03d20b6c50300c502c60588614811f002c189808e81df083c1be8a5d1442207419740cf80c6201c005838902da18543cb897d12821e2c4ce88cd115a1f6c077886101e60dc4067832507720eec0d881a50c7e0abc64f8c4705cd03be1d78005100e002c483838902da209c3ee8c0b01dd05b603186150f2e233445687db128218f43c38861023b21141be8a5d0e86288455540cf81e631ca05fc84906fa1d0c10c8a21017d027e3fe87f90f5a18f2046c015001a1e0a002c3af005600144004063811a00dc4808063013e150421e409f80c600dc26a8c8511ed023601b806309ce11a2031c03711d6002c48988db121200de01b8bbd03520a8c508817513f2239201bc0cf006e047414681a900c6291c04f8825105220ac0dd808d10260e244bf8a30811b13b43108333136a0234081874e813f033c01b809f0e8218ac233409f80c60a3401b811d071223ec48382e113021c1c4ce854b120902363158a67003900de046828d006e20944118063191e05e201bc0cf006e26ec2cb809f07f22cda04fc0cf187e241c1c481bd00c60b844c08707133a14544784037851a033c61f8063011a04f420780370712027c4128823105220ac2b787ab1282323c4b4409f91f6241c03182e113021c1c4ce8515146223ca046c0cf09da0a340d48063027a05b40bd81a710720e2404f816f011a23d43e881dc811b148c08d808c83bb0b84478852318fd05be031887710fe0b840b7409f80c604f40d480cf09da05b4146817b034e0e2441c88ef18aa21e413b811b0e0e255c614809f068905ee4128823102a148c0bd41a7819e30fc031813d019e103c01b81a909da05b414681ad11f60e240d381dd11ea243408d8bb318e1077612b8904834f21dc43f887d0a461f4a01bc4ed0b4600da0b6c3310666188c5b981c114c104763238ba0819f04745b380ce823b018c14681a902da05d408e82a311c22ca443a411d834e04f4198838906662dcc0e081e704a22d1408e82a305c205bc47041cf8b3212b41f9896e817f007c1048848806f0fe42148423017e01cc01b8a06811b2ecc1a2808d04b631fa0e0cb73013a0b0c5b8834e835306a40e085af0c5a2cca0e0c1c107120ebc1468063027a073c0d484e106c2188c3108637000612b42098b7f0a3e26344b441c1851a06a427083610c4616a42cb8cc311f906a60d484ed0382168c30e81d78c6e312a0e0c1bd00c60d840bc88f0837b0a3447d4175875e05d20d4c28d02da018c1b08179054623820d3c2a31041063618c886e82f30e240bc4187895624820bdc38f176606f45d24175854605d20bccbcf103505d6043885a82df2e7c40d416d8546238a08ec2a311d1033e15188e4819b039c37940b99462178c17340a1820603ec3c2408d871e046c5e44063875e0234050880d0056033c031891302f2242205bc0f9118d018e050880d011a219c1d7802b019e13ac066851706c604740ba882d02de0e24186888100c609cc487854b0f5625044be870307760d6c0b6894280c7028404680cf10ce03341b18175105a20341d7802b09d6) (ReplayFast.packedGroup 6 0x32448840ad920a00fc43180751052184c3cb86cf12fa1e2c4ce86fd009e016c40480ad0306063e5298846830700fc43188b10fc21f7c144837b12220c34191832503de032c06c8381031e06fc0c182f507a9063e1e982cb05ea04ac0ac8adb0695060e1bd85cf007e218c1e881c5054e27b40798c2f11cd01d648280ad00ea013c0568505007e218c473818315e6243a0c1c05b101214d408b8a9880b7016c31580ac82df01d4056405b815a016c03a88e680b700fc431804f015a141429a8af3121e2a9402d8910815b05bc487825702de243c0c188e709da02b20c1c13b007e218c1868bd902de243c05684e111e502b60b7890f0306202405688e7005e080c44a418382de243c29a8117154d05be0b78904815b02b4258415198120544522416f815a034447388cf11bd055601f88630c2a1e5c4be899a81a300fc5428862815b0344056890e82670c3453a410989c62c22068c03f01a204cc084413b807e218c1b0863911be174c1b4884682672a9c29a811701a2239c404802f08d9045e325802a81a302b412580ad121e13b410140ad807e2b64431408f891202542d68c20809f00fc1b58862804f0c94187832b037605040a383bb146a063c0568027055900fe0278895007e089203ac51b11bd00fe027889501a223f403a88e7005e00fc0478910807f034447e80751222013c44a88e7005e09c401f8361121a193409d4075809e225403a887d0a2e0e0c18981170202202430a878b12ae264447984d30455045e027889500ea21f41c18313138223cc4d3816f10110346027889500ea21f41c185b8817b255c1ca866b0cc605a406840b5822e068c0a0404f86f2013a057c9df11e5013e09985ef120a02f447380af016a0e0403a887d11621f7c0aa88fd035e143c0e084a70c9e086c487884713620db402741558266241432b813b8b8a035431c4133921a02bc48280bd11ce02d41c0807510fa04ec47e8331042a20a40aa890f16ce04ca05ecb8d136a248c05e413b920a02bc473813b1052055448786551541055607486170f2e19f4367833100ea21f40d588d1116207bc491821b018e211c16b81f1129a09741178bcd03460c8209dc9f9120904ce4798b21122103c614188de809f0c4c309878b009e255c1ca80f081ab146446f40bd84b60cba057c20f1011024e04980bd0275013e5e385250a421e2c3ca86fd133a1d641ac863f0a8609fc02740298a1e03a430a878b0f2e1e343ca899d0cfa24ec3ac81470282278c51f853d01aa02bc08b802908760fc438a87130cf21974297839f0bc10456081832e81ab143c4c440b580ea21f43f083310666010408a83d707a602d441489dd00721d9406a80d3033e147c48883990c821e9432589990d8102d619880b5136a04ca05ac331036e02d208ac11513f6241208ac1a502aa237c1e889b106620ccc02081150a320a0c31c85cd08a2254c08384e709590456414880900ea21f41cc80c103fe068418980d911a222c447e81cd033202740c181dd018e26d447386f911e613442658453121e18543c5879712ae19f42f381150aa22f320eec041046a041c182851b03a5055603a833307a207fc06c89ab0392055447388fd0332188428784cb121e2b1447941a586620f540998075136a239c0d2836d108e1d9c48241a5834221f418988b10fbe194447e850f0c9619cc327890f073224343098bc70f161e5429085250dfa26743ac81b106b218fc2a185b70f9901d612c837906620ccc0208075047a07744da81a50ec9077611e880904b20de4198833300821f84488807511ce08fc167876501a629140ee805b0ca209861ee83d7074a00e202dc8f311fa25cc0d7805a83bb23cc3f081a10ffe23f44b9805b8a1e016c0ee423f847a09641bc83330f1231bc12c423d84b20de4107c331036f2884099c923120901d612c89a904b214b413080d9047a243c107823f11ce09643f0832d00821d94390813315220e041d288590746094401c826904ce24c4423836d04e60f7403a80c58ca223f203ac90f12222024473850f035e2f1c28f81b7184a105c0628075030228543584273814a06841e581cb018623f4287836d1222234445887df0c221e2c3cb86fd133a1adc610818d0c7e251c2ee890c84c3083c5b7823f89aa08fa12dc1030ec908fe46f851b0455083e12c812f06a20de41998a21066203f44ac823f1246083a12cc89504b60984488825911fa22544048273019e13ac28b897684e7098440480f7141e0932138c00511cd0986488889504c2239c017808f000a248c4d94261912a08f448782610202202450b891084c308f448788951222096447e8261101213ac19a8239046a20a4281884684c3225412dc91112d608f43604259847a243c48888950a6a00ac50b8808849b00640938af8847b183c125864b04b2093419883330082187c310823d020e034c1a88269168d096612683310666010430789b502021d940f389c7139e095e488806308d9093630783790497089444a423f987208143b2423d86620ccc5108041029a1d944ee8b46846b0864104876484572484482422580c624420d6c8d111621f7c48881ad01ce184c1558a29146a1e5c1c98391061e25f433e832b062e051a066c1af0199083e0f3822282a701c426c8152825304a426641db8a8225720ecc35b06b2059c0b48ae08247)))) (q (q (q (ReplayFast.packedGroup 6 0x217c12c889106f20cc40558b7b10bd05c612c889111f602ac42f837914422e343c2817104dd00264eb80090b9a23ea004c8fb0156217c12c889106f2093441280a10c720cc40f7833300822e345bd81710f0a0b5c00480d307961b6443c82330305074e47f818b03a5028612c88910156217c1bc833304b22244055885f06f202845c688fa84b30a0c421828b04b10a3e0fd84b4851b0554094428b8156161c42f4283849a20942818902849b0a0c126802a82eb13540ba42878e222ac2141c24d112209664028a17120505c6055885f01fa05c2126c0ab10be0de44fc88fa832b0b640e740ab81560964126819507fe23ea0cac843032a2402140c06b02c109de112820e84e7091c0b0419585b212d41868369155d02ae12c824d12020654309879712fa02aa138c30d04e102ae18680ab04e30dac19140ab83de02ac47d41958ba6275a09bc137033606541ec426180fe0f541d18246835b06b4035822484b708941ed425991c60934542890083c70b5c0f1425787920d4c01c42538bb629bc40c42518256028a126c8fb13ae092e2e683f5171d03061eb82b9032a0304051400d801a098202dc00d00b50546006815082f300340bc41fb801a07ea0b9c00d02e5092600683fc838300340e04247801a3022121c00d175d00e60068038826b003409a423f801a1b320c7c00d031d01fe006807e847b00341494235801a0fa2117c00d149508ae0068434844b003442c420f801a09220ffc00d0cc1028e00680a283ef0ae412741d986da0762025c04b08b1062629281890a7903260738b8a818b013c2968772809f00341d7806f0f0600ac21a804f01e2151a037c00d086a01bc4438a170eb501be30780c4809f14d427582d903d5005e545812f09be30ea00ac5ad091201ba006c00d002e005402781ff0192192c0fb41ff83ee2d5400b800d002a1d7a0fbc04f0fd102b62b480ac811f15a404740f58ad20932045c56901e900fe045803e83bb301c01f41c1913a00fa0dbc8d7007d06b6564803e834b2cbc01f41a3853600fa0cfc9e5007d0676251803e83332d6401f418f8e9200fa0c1c6a1007d05ee2b4878882eb0ba401f416f8af600fa0adc243007d0556206803e827717a401f4117848e00fa084c595007d03562c7803e81a3166c01f409b8b1a00fa04cc593007d02462b48250811b160c01f40758afa00fa02bc569081d01562b485ec80a724b401f40518b1200fa027c04f00aa1eec30a879712fa005c006801500a2151c1b58a2480a3013c02a87bb0c2a1e5c4be8941061603440288017001a014c00a89b706d61ebc51484eb01b2056c0d081c915361dca02ac0d1009e026c04c809100a2014c02a8a0300ea18543cb894100ae1ebc275810102b606841c183670775015e02780750c2a1e2c4ab805702ea1f5203ac0570faa024404d809900aa280c068804f00a2005c3e186150f16255c03a808d0236194401289b080eb07240bd40578122026c04c8055140603442698c2a80ab01543ea86150f16267403a8057009d015606a805506f21f0a02ac0d5005e1ebc02786150f2e25041b0805500a2014c1be87b707062aa41dd8787059606843d9826d065a056206ac499002e003400a80d50ee601d4078c3670009035606a87af01a2072402783390136026432883ad07ad0356027861502361e2c4ab802500e9034604c861513321e940688017001a00543c2804f002e003400a8c1b0eb5015e4e6851f00ae014c26840d18faa015c0298c3a81931dcc062c0630eb501d600b800d002a1d6a027cc1f0f7d00160178004807f013c47e80c5112a194401f80750c42243a03ac07501a2239a03ac075009e23f401f80c5112a072428b872d01aa013c47e8517095a00fe03a804f11fa00fc43184df09ee13ac479890f11ce0324078813b0a0a2fca078c04f11fa03143288894819300fc03a804f11fa13ac47384f7121e037443140c5807e218c1b18075027a013c47e8911120a237c138851909d62482057c19d0a6502b616385ec80eb02b44878617101202bc473802f112a013c47e865100e902be0578829018a24cc3c68116818b013c47e851701922434326813b101200fc43180f1112a031442381f7172903c602788fd0a2e0324486864d027600fc43180ad121e06b440440c9807e218c08b8797128225f4064889514d62442064c03f10c6063c062c04f11fa19441bd80f0815f031444a80af007e218c02788fd11621f7c064864d022e2444486878b0f2e1bf44ce894112fa0c341b18aef09720e2439980ca8193032408b879712fa042208bc0ad0d81042601f8863097207bc36f8904819300fc43180ad121e243430a89110f161e5c37e899d128225f406483890e65032602788fd0a2e04ec01f886311621f7c1868aef097226c41c480ca818b02bc02788fd018a032428b813a81ab112446f40c9807e218c40480e7007e218c0568a7b121d02be404804f11fa239c01788950ca20324473407580ea02ba064c075101202b40aa890e818b013c06240af8f2e25f4404803f1336218a056c04f051a23f203ac04f11fa035409d405b80e204bc0848a451811013e03a890f00b6202401f88630a6a045c057830d009e05bc5ec88e680eb016c4048535005600fc43180751052184c3cb897d0f16267437e8957009e22c43ef80ad10fa0c2c4a182530646) (ReplayFast.packedGroup 6 0x18cc3168019001607bc451810510b620c40c583f50b8e219416b8af1109e00f400183c513b61b6201ec5db01d6079c048822107460ae401e8a9307b6116c42e81c908de143c4ea40eb81d6077a048c1e7012103ae1c08399069a213a06ac0eb01a900fe01f878a820b0d8402381ef1581035600580471146006c00e8887056e05cc2af80d50b4209a427e81df04a60e041a6846081d704140754113861a0da44fa41058b4e002c54040eb8032013402381ef102620b4410830d01e627da06fc04703de0aaa06ec1ab0225026e0e58224809b03741bc8047043608540f788a3009a2bdc416884b0136167c48982d701be041444040df86260e6409c404d86f2011c10a831d1146013404d859f055e20ac1298814809b0de402388a30b3e157410d820d043e0134510870507d603ac19982d701362bc425085db0c26077c3c983810d2a0d3c2fb814d0296037a026c21b041a087c10a81ef009a03ac04d8171020a21fa026c04d0f06026c57881050fe9013630c878b133a04cc220809b03be22ac0c9804915e220ca024c5db0c321e4c34a87970d9e0b5c36c8263009a17d42fb823100c216fc2de8591009104ce199809b03be05ec1c08705069a0b5c634410582f60cca06ec047041a002c06bc55f02e60fd400d400b8166228c023855b0b8a173400d8013003a0fac0cc85db0032020c00587730b9e22ec2dd80d716da01ec16b80dd09762bda06ec78f0c21035e02385cd0026007400c80830b9e22ec314831d06d2088454c80dd116d011e02380d70b9a006c00e8013046a168c2b140d796c2011e02388b70ef2221a027c9ef1532219a023c047009e1b245b68778809f0dac00c804f01ba020a062c0f310e9009637e8957004a0e642f3810f06b60d64114816504f207b406b822a808f011c027c5cd0ef1011e451801b003a004c062401982660ffc00c855f0ac60b042e685c50c5e0414106801b12420fac0cc84ed008e065200cc2c307fe1594082804f0032083400e851b0569041602080130a3612d2027c1950b46167c04d83ff0aca04cc24c80470a3608ac49084b5084203ec22d8221053a18e414d81050561011e451813300360adc27e8887008e0f7c02785db0ee60414364821b11760b5c30a878b0f26267434a88ab163a2cec2fa85f70a421d2a161c133114616ec2e680b30b9e18bc00d801d00260adc45d892105ae026c0ca84d517261da2099c5a702650ace3bb801b003a004c027413387fe157c2b1862f042a248425a8b6d01b213b409941d78702077a082c3ff063a0b042d183ff063a0b0c2b281ef020a12d41558540820b041406c801b0a3624841ff831d058615940f788a30136169c2cf819509aa0acc48988f706d6176c5a686b5065504161ff831d058615940208499020a04f404d85a703ad0b0e1ff85cd0c5e006c00982b5924212d4277810485670c7424c841d03ad04ce2e685cf116e04cc45d41d787fe0b042d182b5101a31440eb82b2856b0ad4277863312410b062af85630b9a173c15ec01d12e90ad61ff82b30a8213bc186836b155e12ca159c2b30b9a020c05484ef12410ace45186390c9606ac32782b31242119c27788031016203429186d6856723ac400882111d2184c2ed8af10f1621d44ce8a31169a0e0454988e08563228c1d786c910b6146c31c81ab0c9e27bc43285db08ce21745378b4c855f204c199817b00f505260a4807e855b221c155c30d06d627d2154c2150c4d05f610a817c854f07240ae4113846e18e2086c8cd022604342d188d88227043446c88dd00c6044a152c365000900a60d78028805716b4015428d89c60a320bcc09502f106162778184854714d427d41cd8a6a0732150c5350a390a6e29a8658853314d424640098a9e002214bc54d00110a4e2a48008838f071c00441cb839600220e1c1c3001107260e480088523137c004428b89ea0022141c545001109be245800884c3121c0044259890a0022126c483001108de28c800883ff11f400441f18cae00220f4c4eb0011074e3268008837713a400441ad8c9200220d5c6510011069e2738008832b00242738194831717340c1418782aa02320a7c4f30011009e25d861f0c92009a089c4bb1111043646e8a6f0e2d021e086878a80570bec57d40278056009c031893e8057021c0158892807f0e6401f402b87fe069a013c027010e1b7401380871126274c0c381a6804f002401581bb0c2a1e5c3ca894112fa19f43ac835f0226053c45e837101ce009a0a7c009005606ec44f402b801200ac3fc87ad0ffa2c1c40740bd86ee0cca05ac247048a053c5224053835a014a055c5ad17b902860e2823680a30b74112834e80130024028889100c6240a028c0091202309c47d4009816a09644488009031623fc05080ab10be0de412681ab017a21e4199807f00a205240bd8c6e829309840df81fe80a30de41988333008201444a9822318de05240ee41ab86f2172c17b81e8817b09344128903017a05c61198ade817b002447f80ab10be096444888fb00a3014417e40b584b2224400480ab10be0de40e989d68013028412c88910156217c0b88c6f0156217c126882504de0b5c0b888050142238c004850504b222441bc80e9158a23bc05a887906622a440f78c68816b03a43eb88a9119218443c587970cfa1b3c0d580b503e2253405e426f8156)) (q (ReplayFast.packedGroup 6 0x28b4606404380860ebc55f81ab00d205c4120824502f2091c049804301fe014c291852d0c9e192c43380b7122632a404b872e81ff192c47b404380d205c412282470126010c07f88f8812704bc140809281ff01a40b8824502f2091c0218b11029604ac01c834907a6028c0938053096e015c1208249015612dc02b815f0eb5010e0b8824502f601a40bc812702fa0904029818301fe010a0c1c4b700ae09243af404380d205c4122817902f6052c0958039048e0d241e980a3024e014c0be84b700ae09040c18547049202ac0214183821e18443c58739196e06aa0bdc06902e20914123817a82fb01a40b8824502f2091c120805300e205845f18127025e0d2401c80a300ae1da41e982df0492057e07f8043808610940af826082f705a40b04179848e0284128815c82e3095c136816980d609da034c07100d2095c136406982d228244f584f9051601c40a8824102e2049c095877f007201a448441718482123c0298159122e3234433810d821a32a20b4c1ab02d20be413b410d861a1cbc08683a882d313bc02d816902a20f4c5ee83810b4e14b4308878b0f1a267449d88f10a2a05960b2886882d3014c1e783c7152613bc1458bdd0156169c0afc3790c221e2c3c6893b02be21a447c8165995223b20afc8f10a46025c4748ca910c902de05b88ea822f016c1458ca911e1014e08b8a4f031e02540e080530bd6068a0adc26d016a01ac12d4009838e0984004413582b6061a057c24d015e0a5a099c2d9095d04660f482d912ed04561458b2a82270bb4123410d933a1ce42918607097e15ac5a640f580e213bc0b140f18016218206bc1f103920f6a058c0fb020608aa026c1ab001a01340e1803907a901f617d807d03e20f5203ec1f1009901b651087c714d21d6a003c007101e01f403683af005e23b44858a0f020603ec184806e80db226c0368aec812708945738134804707c4011407d800e203c33988ed00da226c441838306262ac43838957132223e41728287122d01b61bc89b513ba307408a875a800f242c036821517ba2f5c003406d82fa085403684c30eb501b62d289170b4224540af8361042a0cd41be8379109a226c16d86130f2e25045548883048201b40f6400782fa01f408c875b00e2001a03ec88302be0de444d837d109a245404981a900f9024e0af8379113624541be884d06c205f44f382b9060e05e404984f90516245c0da8ad080fb080448b405181ee049c028406d959a0a141368095013a0afc0a58a26809f16bc0a78624809b08940e5800c809305a40b58132808f0f541eb81c3007100f61b28389016100de0e181cb0145009e00588e4804709bc141825a803304bc0e4816100da08945494017804610fc03e400b9146011c002860f006e002c10a85a5004e013a005c047002e08340054017808e005c105800b800a002c02385a301ad005e02382bd0496001602380191146005c024803d041a081c1058005113220d44288177102d0016649800510b6208463c883e8093228c00b804703de006410e821f0092018c6498613000a1e5c631885a8093013444c403d802e002c45182b30306005c01e8899008e07bc024881704220854026c83502262142024c017007a226445182b30456011c0f7804905562142024c0171132228c159804703de086c41a8255110a184c3c58957133a2c3c43580f50fee171c44b81df11560e74024403d914600f400c804701e2043442d804d1025043610a821b10420a9440840f1821a011c10d88a300c6006407888ae821b228c00c80f110b500a60868028827304340ec4133821a24e2088c10d04f904160868bca81d704345e640df821a1a1a06ac10d0221033608689c8818b043424b40bb821a1c9205cc10d0d110246086895480bf0434335403d9146018c01e8046809b00141088c92807b07bc5464017808e07bc026803d002e035400c800b008e07bc45180dd020a024460081b9021a23ac45c880d061a0dac2878271035e03345ec81f30dde018402f86f50d4a1e8c1aa85c70ce2050405c8913163a02ea048c105114603ac06a8019008e07bc048830d01be184c3c5879712ae25f41938b0f0189037e4408b0f0dea24cc1384091820a002c00b80dd114603ac06a8255008e0064048810f025e037c47588f7091e148c260873b127632a206fc0df020b002c00b80dd114603ac06a825500320134023886710b618440b8878b109e1ce40828091021e04bc65b885c81230d441a783a301210416005801701ba0134433801910b618443ca87590f1a24ec3f9850f01d206bc1ab8b150a7a29941f6885d0a3e043c20c855e81d7002c0c1804d008e07bc01ec2ad0d91005e06a825500320134005804703de228c1b0837b057a00f44758867061a03cc19486e712ae005c4408b0f0305005e026804706f6035412a82bd0016060c00c804d007a219c186804703de0d8447580f306521bbc4b386e712be035412a837b057a18cc31688a301d6171c48985db020a08a40488579013a0e8c15c8407002e0f6c47b8ca9039104166118a4f069a23dc2998225078a32a4240829681d70064026803d10ce0c3402381ef06c223ac07983290dda19dc37386fd06f6212c06a8255057a2034086830d0fce22e42e3891305ae078c4a68263045208b4030834d0702076201ec047009a035412a837b057a) (ReplayFast.packedGroup 6 0x7240834077819a001443080cd00ee08dc002808b01ba0d8408c824d00fa2c2c560407d83a60bec3028601021202b406b807c80ef0adc36481d305f601dc03ec41d014101de0e4807d000e020c5b283dd0c260d8403b408b8bde02ca03ec2d903d207aa037c10d170d01a627c860f040602ea017c10d01b900ae3888aa8804f01a41a7400d805e2a9c050800d01f204bc017809f027a2a94013814b02420aa443d808b00f9009e006802f154a00ac0378027013e03640a3812111e2143c0a6402b805e26c2006c02b001900be017864b005602aa017c06f005e029c1d78558814f04f43078134805f04f43258133005d00ae307806300de00ac0de409f813e0cca037c0bd013e029c037810301fe0cba05ec64b010a188425480bc829b06bc4ca8b51186d052e07c83308177002c05d402f805e224a0a3c1ad0273053c3104135837a223202bc45108aa12b200fc01f00ad01ae144806a82672d7c02b40bd817a015a097ca6900ad04ae1448952824f294402b4125847e015a090c76700ad047e1448aa2823322fc02b411785d6015a08ac2f300ad044e144822281030a24040410d8ba6015a080c20900ad03fe10c805681f30ddc02b40f580c20b52068c31314fd027604e81bf0485016e146815500e2034402d8675045d007e080837d14aa007c19b40ef8016241a075c00b019f2b3c11989570bce242a066c5a90acd03060f2878a813f0df402b403d871200f42b9894b013d02a66598062813f184c031403d813e0b6400580a9007a172431885d30c52069c035403d80c6027c30883890f16267431f85d70c82147c3cb894101520b64060805706ca033401e880a819b074c1268601052e0b2c29d40c180c6027c3088cb10fe60b641be863906ce03040e9880a81830e24031861119621fcc0778a510fdd029e52e80568143002c4034017835e298c1aa8759028e06040bf853d0a86029c00b843f0a020282043c0870c2102ee4858063112502de291848f16a502d600e801300360faa017c02f100d02be186836b17b102ae09087f680df2a544da878300de1dca025c12500961a742aa822d0c8a1022050c6850175025e1eb83dd164e066c15d80a280330de40e4801881270dec02b408f86da2fdc0c68048810b13b40e7407d90aa187a03dc8e1141621d203cc0eb068500fe01f861480ef24d4512406d805e033a035c6390baa12b200cc1ab07ad00260e4828b00320f5c1d282250a660022034c0c107a9017628f852305b2069c0e982590525016e068813480af002c422405383d20a9a028c07900ee0c4c0864045835631da021c00b1211007e0f48119003d00ae426837d00d9008e36280ba803f05cc099401582d6059c066400d8016224a003c169000e293c02d801500860034034810f024e00ac00f804500821da4308878b0e72008a022c00d010900ae021800d0392058c0348127002a12640158205162500ae021800d0392058c0208069024e1d7c00380930072169c13a400d800e007c5f7800c803f001c0158043040e025a006c05b002a010c006801f042e18443c6893b022d007e3b48151000e016c00a86110f161ce44ce801f021e053408a8023996e1d6a00fc76900a60d2c1c0875b0a2a28c4011801e801b010c006877104aa01ec3af400d8086084c10b8860800f001c1a4804304ca091412383d30c5a0f6a003c245048e01f406c834f00ba0034022838100860104120805b00a6015c028800703be193c00f40578702016c029886903be015a02ec34f078e0914123823d00fa010c196804104ca09a4005822680af193c432401580ba028403580150a8e0144093885b00fa0364022c05b008607bc0dc401580ba286c0218053042e0114020807d025604bc0518057002a023a050c04303ce19a401c8093874a0d4a035c05302a6015c0358a1b048e13bc33a8be3045e00e4334405d80ba024a04bc05b00a629cc1c0890b03be241a02ec5a700ba016c2778239008607bc07a80d90c221e5c4be829f10c1024e2d388e4811f015c022804111ca13bc0c2808f014210942258298811f07240f4816280d7049c07c807c80d32914139405b80d2010c029807100b616bc5de89fd09f2015c5194069808601ac034408582f202841d1820e80fb2914123815880d7016c47b8071008607bc0288beb024e219c4758a45048e023c0ac80d91952055c39b406997da242202ec1c504ed008e11282f900862914123805d02b2010403e81f100462c1414e808480bb010c133806b044a0d2a021c04300d202bc02e88f7153223c202ec097012603fc0b080af0156056406c80b5048208a402984e505222a4c48b80b712260e0451885db0f461e9c287893b0d260172057c05b015e014c0558069012e23d437581de815f01a402d88f881570bec0554085810a115c057410d831a04e2034c093012e01a404740ff816a024c021806b04d6096a047c07105160582034c053012e010c049800d00d201c427f816109de023c1ed82fb122a23a4247852d021a2192047c381044a0f0c04789150e3a244a04bc0b5048a010c04b40b58086024c006815b00720f0c1a9409782560d2449780a280d3010c27f80930086014c05a815b07b60904112834900d601a416e816109de025a05ac0430126003417c83c3041d025e308878b0f1a24ec5e2811f02c9024e08980b480d3))) (q (q (ReplayFast.packedGroup 6 0x840fe80a50002020401883ed03fe116a004c00310c20dac001886101a224241cc830b115a1f6c5ec8a2511e21b9c37789df0dfa0d54403805100b500160018a2910c1000e00d889306f2000c00280dd170d00165c380110012209c00d8893000606ac1bc804706da24fc0068909000a241c026887b07020b3c45684391352019406c88e50c2a077c3c5878d12ae1bf44ce893b0bce063458e844d0922008c11d40118036224c0018379005e2e1a004c00910f6000c006890906da00aa004c0030036224c0d583790022002440340118036224c1bc80030356004412a813d032a004a008c125013600da001c003023a201c0d7800d1212006c44988ad024e209c00f801d020203fc30c875f0f161e54063895f0eb200444d480d901f6034c53288e50a1e02fc013819111e2147c025819c803f006c296889280231f6c456800d1212000c093811d100e00ec4728827007a1e5c33e81af01ca1e2c4ab80eb01120e5400880db003e0514087811b0155007e09f803e80231f6c456803b11ca06bc5328c37021e02aa001c00312761e3401e40038036224c00f8003001a242400888270052033c43d4029801a242400d88930c9e0de40a489a90a5a01fc40380d900820684089825f14c9004600d88930c9e000c1bc800d121222b43ed82fb18ee26a419883d5032e036401980f701f6034c40381cd11ca0254061850f162a00a443d835100aa004200fc01f007b00340e8401f801a2424483801b11260de445687db008600f4472801f100e03a458a88f1005221ec4d4852d0082004c083819f0e42075c49f401f920e0034484803d11ca006c4498379115a1f6c022882705ae013c06c8a3f003e24fa027c01b1352224a021c50f11ca00f63cb86cf0cfa1e2c4ce800d1212241c00d889306f222b44da833103de00cc41382d71356201c0d7801d04ba03d41148043135203640a0810f012221ec1a581dd070200f2021c113008226a201fc061020a01e201dc0bf005100de1ea83d7022e00da006c0cd120e006c449800d0c9600ec16b8b9b104d00ee00d88930c962e6c034801b11260de400680130036224c32589cf11e20334034803f0b76201c01d8907127e26a45948523170e21ec20881b7016100fe3258379001a18e44d480130952080a01dc01b1126192c0068379007601a40278012807b28c449f403b819a0b640dd806a806b01a44844033842608143af401b803624fa013c1af0709007e28786110f161e543c9899d0eb21a5459d8b1d0aae037c05c85bf0b7a031200ec67b01c9006e00d80a910c1006e1c48063003a1c4400d401d80c616e4031806d003e285c01e401b86e61cf41dc800505b603ba008c26904ca180a001c003127d003e1b480f08007193c04c800b0006232c5c34003800611fc0058b868007003c318800b170e193c04c800f0126007403e80ad004e18141e6813b01460de400280cd00360044019808116fa00d421584e3000500d620f8073025204b4085815c80670fdc22d8033084d0046008818f0262069415187cb0455006e0aa816f0035009e14781fb095a00d421380b508b600ec040401d8c66003a00dcc230021004e19889a902562daa008c0110026282c43a80af109d004e470887701a22172008c8eb11ee02bc078400f8132193c0088013001e007400d847f0b92232c03e8639015a04ec227842700e60524127808c803b004400980990c9e006c23f85c900fa009c2fe40118022193c0f080cd0132007423f85c900fa025c05686050bfa0bc42eb8027084e01cc12383d70702050a013c5d700a6193c04c8005019a101c0aa80268027014c3278099000a033402e804300b2004c23f85c900fa17f42eb808d080e009e013806700f602dc01f887680cf23ac47b88810a462eb41cc87b080b3016423f801280b30264002864f019a004c2e483f7015a18142fe81f702de05241518422808703340298099000a0554009847f07ee109c635805900ce14b402180a100ee06bc355861280bb014c11580050c9e022c150863880a7193c02e851b011e0264002862f016a006c009801d00fa023403a82c5010e313c1278a0b05f61da40ba8053026d021e3278027844a009a02ec08f013218e40fd85c9095a02d403a84d50bae27a402e8086815b042453c40258626009204bc639089e006c009801d046900561b6801480a30db4028406b801601aa02dc50f00b5023e06681da80cb02c43cd4027804e0d3202dc0e9035e0602029c4ef00b5011635d8045065e0814510875e808b1aec07b82cf0ebd006602983af0ede0b3c00c8045144200e43af819b00ca03f40ac405390c2014c1d7876f03560f741b4811480a721841d7876f000e21ec03481ab1212025c0b6861301b21e5c029897d144a2392015c02b11260de4047402b86ca0b4c01540ab82ea23c2047c1ab000a241c3ed88ad13622e1c1cc843901ba16ec08682d709ba1764309839906261e2c3cb86fd0dc2014404781f90529029e55d8a2901e6239204fc30d01920dac0d8811081070b5c06a407d89120bfa03bc0e901ce216a002c0cd000a01dc0ca893f112601b603688e480ef03340218077011601f406e836106f2020a00ac35917ee09ec00a4083819a08dc002811910c2047c560407d819a00145c340778116074c03b83790c72037416c801300360adc17d80450666) (ReplayFast.packedGroup 4 0xc9418d80cb0ed6017c23b81b305c617dc2fc85b10c76170c288853e801b000c430800702ee209a000c93f0022000c430800f001a1074403800710f603444728001141623c426c8057170d003e000863100220034001886100320134403887b0616003c0738a28802300345cd8908801b000c430800f001a2c2c5608827000621840088807001a2c2c00780010b7624240098621002a13b44724015819a241c0018861115a1f6c07689870dde259c51f8082802704e44844011904e00d4006800302ee2182007c003001e003603780008013250c0f7802d03ea0364070865f00e2027434c803917e2048a000cb870002239428d8009010a2422004c00310c20004472830d170e146c49f863901260d8420e8a290c2a201c06c89f5014e1e2c0f78b0b0802001c012887a800b000c54288608003000c43080f3061a0dac000893f0012001448440098c42053c06689070a1e000c430836b061a03cc5ec832501c62b7447886e70d4a1d543d189df0dfa155c0c4809f100d00065c3893f000621841b5830d0732000431c80dd0a0a03444848009019a241c001886101e622b45ec8a2511e21b9c37789df133a201c22680168003024c1cc800310c20dac18680f3087222b43ed8009046e28943d086e70dde1bf41ac8bf700a2063413f8049002a)) (q (ReplayFast.packedGroup 2 0x23c40ea882717ca239430984d90f161e5c4ab897d00120c8a002c0030002192c4848861083a00043258909035624fc403800f104e001c43d8a0b11e20014472861309b20302007c0010c962424001864f120e06ac49f8861115a1f6c309878b0f2e1e543c986fd133a25f43ac8695061a0dac59d8b1d04e2) (ReplayFast.packedGroup 1 0xb0002006c44940018006218445687db0002192c49f81ab121200141ba841d100e003443d830b1416))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h29 h44 h50 h52 h58 h59 h64 h92 h100 h125 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u93 := (R u29 Z1447 29)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z887 u50 50),Z1756,Z2909⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4047,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R Z1046 u5 5),(R u100 Z2050 100),Z3351⟩,⟨⟨Z482,Z4150,Z482,Z482⟩,Z1229,(R u37 Z2291 37),Z3593⟩,⟨(R u14 Z678 14),Z1553,(R Z2643 u113 113),Z3833⟩⟩,⟨⟨⟨Z35,Z3990,Z35,Z35⟩,Z911,(R u100 Z1861 100),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z332 71),Z4085,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1124,(R (R Z2141 u44 44) u58 58),Z3430⟩,⟨Z514,(R Z1309 u28 28),Z2385,Z3663⟩,⟨Z758,Z1572,Z2686,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u37 Z1910 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4114,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u59 59),Z3503⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1364 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3733⟩,⟨Z791,(R (R Z1632 u28 28) u64 64),(R (R Z2774 u50 50) u62 62),Z3909⟩⟩,⟨⟨⟨Z158,(R Z4028 u50 50),Z158,Z158⟩,(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),Z3320⟩,⟨⟨(R u14 Z446 14),Z4132,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1200,(R u100 Z2257 100),Z3534⟩,⟨(R Z597 u92 92),Z1500,(R (R Z2589 u113 113) u122 122),Z3784⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2821,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R u1 Z15 1),(R u1 Z15 1)⟩,Z895,(R Z1787 u36 36),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z305 7),Z4068,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,(R u100 Z2056 100),Z3384⟩,⟨⟨(R Z489 u78 78),(R Z4155 u50 50),(R Z489 u78 78),(R Z489 u78 78)⟩,Z1234,(R u14 Z2333 14),Z3615⟩,⟨(R u7 Z713 7),(R u29 Z1557 29),Z2674,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u100 Z1868 100),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R u7 Z338 7),Z4089,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1132 7),Z2156,Z3437⟩,⟨Z523,(R Z1313 u58 58),Z2401,Z3690⟩,⟨Z768,(R (R Z1602 u93 93) u127 127),(R u100 Z2690 100),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4013,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z954,(R u101 Z1932 101),(R u126 Z3302 126)⟩,⟨⟨(R u1 Z389 1),Z4118,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,(R Z2218 u105 105),Z3510⟩,⟨Z573,Z1384,Z2482,Z3753⟩,⟨Z803,Z1641,(R u126 Z2793 126),Z3914⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4033 u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),Z3324⟩,⟨⟨(R u14 Z453 14),Z4136,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1209,Z2261,Z3564⟩,⟨(R u29 (R u14 Z605 14) 29),(R u29 Z1505 29),Z2594,Z3811⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),Z2839,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R u100 Z1846 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4072,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1097,(R u57 Z2070 57),Z3390⟩,⟨⟨Z494,(R Z4161 u127 127),Z494,Z494⟩,(R u57 Z1245 57),(R u14 Z2344 14),Z3619⟩,⟨(R u7 Z723 7),Z1562,Z2678,Z3861⟩⟩,⟨⟨⟨Z61,Z3999,Z61,Z61⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R u7 Z342 7),Z4093,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),(R (R Z2166 u105 105) u122 122),Z3454⟩,⟨Z531,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2432 u109 109) u127 127),Z3708⟩,⟨(R u14 Z772 14),Z1608,(R u37 Z2703 37),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4019,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R u101 Z1937 101),(R u126 Z3306 126)⟩,⟨⟨Z410,Z4122,Z410,Z410⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3519⟩,⟨Z579,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2487,Z3757⟩,⟨(R Z808 u78 78),Z1652,Z2798,Z3922⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4039,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1019,Z2025,Z3328⟩,⟨⟨(R u14 Z458 14),(R Z4141 u50 50),(R u14 Z458 14),(R u14 Z458 14)⟩,Z1217,Z2265,Z3570⟩,⟨(R u14 Z656 14),(R u14 Z1512 14),Z2613,Z3822⟩,⟨Z865,(R (R Z1735 u36 36) u50 50),Z2862,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,(R u100 Z1852 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4076,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1115,Z2117,Z3424⟩,⟨Z500,(R u57 (R u29 Z1253 29) 57),(R u126 Z2369 126),Z3635⟩,⟨(R u71 Z740 71),(R u29 Z1566 29),Z2682,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,Z938,Z1905,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u71 Z363 71),Z4097,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),Z2183,Z3493⟩,⟨Z541,Z1341,Z2444,Z3716⟩,⟨Z776,(R (R Z1628 u28 28) u64 64),(R u37 Z2719 37),Z3903⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,Z973,(R u101 Z1941 101),(R Z3315 u127 127)⟩,⟨⟨Z440,Z4126,Z440,Z440⟩,Z1196,Z2253,Z3527⟩,⟨(R Z593 u92 92),(R (R u29 Z1469 29) u61 61),(R Z2511 u50 50),Z3762⟩,⟨(R u1 Z814 1),Z1656,Z2808,Z3926⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4043,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1023,(R Z2033 u36 36),Z3336⟩,⟨⟨Z470,(R Z4146 u127 127),Z470,Z470⟩,Z1225,(R u100 Z2269 100),Z3578⟩,⟨(R u14 Z668 14),(R u126 Z1539 126),(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨Z876,(R u100 Z1752 100),(R (R Z2885 u52 52) u64 64),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z891,Z1758,Z2910⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4049 u127 127),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1050,Z2051,Z3359⟩,⟨⟨Z486,(R Z4152 u127 127),Z486,Z486⟩,Z1230,(R Z2299 u61 61),Z3596⟩,⟨Z705,(R u29 Z1554 29),(R (R Z2644 u113 113) u123 123),Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3991,(R u1 Z36 1),(R u1 Z36 1)⟩,Z913,(R u100 Z1865 100),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1126,(R Z2142 u58 58),Z3432⟩,⟨Z515,(R (R Z1310 u28 28) u58 58),Z2388,Z3665⟩,⟨(R u14 Z759 14),Z1584,(R u100 Z2687 100),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u37 Z1911 37),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4115,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R (R Z2194 u44 44) u59 59),Z3505⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1365 u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3742⟩,⟨Z794,Z1634,(R (R Z2778 u50 50) u62 62),Z3910⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4029,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨⟨Z450,Z4133,Z450,Z450⟩,Z1201,(R u100 Z2258 100),Z3545⟩,⟨(R Z598 u92 92),(R u29 Z1501 29),(R (R Z2591 u113 113) u122 122),Z3787⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1672 1) 37),Z2824,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3956,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,(R Z1788 u36 36),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z306 7),Z4069,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1082,Z2057,Z3385⟩,⟨⟨(R Z491 u78 78),(R (R Z4157 u50 50) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,(R u57 Z1239 57),(R u14 Z2336 14),Z3616⟩,⟨(R u7 Z714 7),Z1558,Z2675,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R u1 Z42 1),(R u1 Z42 1)⟩,Z919,(R u100 Z1869 100),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨(R u7 Z339 7),Z4090,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2158,Z3439⟩,⟨Z525,(R (R Z1314 u28 28) u58 58),Z2404,Z3696⟩,⟨(R u14 Z769 14),(R (R Z1603 u93 93) u127 127),Z2691,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R u101 Z1933 101),(R u126 Z3303 126)⟩,⟨⟨(R u1 Z392 1),Z4119,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1182,(R (R Z2219 u105 105) u123 123),Z3512⟩,⟨Z574,(R (R Z1388 u89 89) u92 92),Z2484,Z3754⟩,⟨Z804,Z1642,(R u126 Z2794 126),Z3918⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,Z1002,(R u101 (R u71 Z1999 71) 101),Z3325⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,Z1210,Z2262,Z3566⟩,⟨(R u29 (R u14 Z609 14) 29),(R u29 (R u14 Z1506 14) 29),Z2606,Z3813⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R (R Z2856 u117 117) u127 127),(R Z3937 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R u100 Z1847 100),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4073 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1098,(R u57 Z2074 57),Z3395⟩,⟨⟨Z496,Z4162,Z496,Z496⟩,(R u57 (R u29 Z1248 29) 57),(R u14 Z2347 14),Z3620⟩,⟨(R u7 Z725 7),Z1563,(R u100 Z2679 100),Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,Z926,(R u101 Z1889 101),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),(R (R Z2167 u105 105) u122 122),Z3455⟩,⟨Z535,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2434 u109 109) u127 127),Z3710⟩,⟨(R u14 Z773 14),Z1609,(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4020,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u101 Z1938 101),Z3308⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1193,Z2250,Z3521⟩,⟨Z581,(R (R Z1392 u92 92) u123 123),(R u57 Z2499 57),Z3758⟩,⟨Z809,(R Z1653 u92 92),(R u126 Z2799 126),Z3923⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,(R Z1020 u92 92),Z2026,Z3331⟩,⟨⟨(R u14 Z459 14),Z4142,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1219,(R u100 Z2266 100),Z3572⟩,⟨(R u14 Z657 14),(R u14 Z1514 14),(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨Z866,(R u100 Z1749 100),Z2869,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,(R u100 Z1854 100),Z3095⟩,⟨⟨(R u71 Z328 71),(R Z4078 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1117,Z2124,Z3425⟩,⟨Z503,(R u57 (R u29 Z1254 29) 57),(R u126 Z2372 126),Z3645⟩,⟨(R u71 Z748 71),(R u29 Z1568 29),(R u100 Z2683 100),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R u65 Z66 65),(R u65 Z66 65)⟩,Z940,(R u37 Z1906 37),Z3231⟩,⟨⟨(R u71 Z365 71),Z4098,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2185,Z3495⟩,⟨Z545,Z1355,(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z777,(R (R Z1629 u28 28) u64 64),Z2753,Z3904⟩⟩,⟨⟨⟨Z152,Z4025,Z152,Z152⟩,Z976,Z1957,Z3317⟩,⟨⟨(R u14 Z441 14),Z4127,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1197,(R u100 Z2254 100),Z3528⟩,⟨Z594,(R (R u29 Z1470 29) u61 61),Z2580,Z3763⟩,⟨(R u1 Z817 1),(R Z1657 u92 92),Z2811,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4044 u50 50),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u29 Z1025 29),(R Z2034 u36 36),Z3337⟩,⟨⟨Z476,(R Z4147 u50 50),Z476,Z476⟩,Z1226,Z2272,Z3579⟩,⟨(R u14 Z673 14),(R u126 Z1541 126),Z2639,Z3828⟩,⟨Z878,(R u100 Z1753 100),Z2898,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z892,Z1763,Z2911⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4065,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R u100 Z2054 100),Z3380⟩,⟨⟨(R Z487 u78 78),(R Z4153 u50 50),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1231,Z2329,Z3613⟩,⟨(R u7 Z707 7),(R u29 Z1555 29),(R Z2645 u123 123),Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z914,(R u100 Z1866 100),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z334,Z4087,Z334,Z334⟩,Z1127,(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨Z519,(R (R Z1311 u28 28) u58 58),Z2392,Z3670⟩,⟨(R u14 Z761 14),Z1585,Z2688,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4011 u50 50),(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u37 Z1912 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),Z3506⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1366 u28 28) u59 59),Z2479,Z3750⟩,⟨Z801,Z1635,(R u126 Z2790 126),Z3912⟩⟩,⟨⟨⟨Z181,Z4030,Z181,Z181⟩,Z997,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨⟨(R u14 Z451 14),(R Z4134 u50 50),(R u14 Z451 14),(R u14 Z451 14)⟩,Z1202,Z2259,Z3550⟩,⟨Z599,(R u29 Z1502 29),(R (R Z2592 u113 113) u122 122),Z3789⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1677 1) 37),Z2829,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3957,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,(R u100 Z1799 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z314 7),Z4070,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1087,Z2061,Z3386⟩,⟨⟨(R Z492 u78 78),Z4158,(R Z492 u78 78),(R Z492 u78 78)⟩,(R u57 (R u29 Z1242 29) 57),Z2340,Z3617⟩,⟨(R u7 Z716 7),Z1559,(R u100 Z2676 100),Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,(R u100 Z1870 100),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨(R u7 Z340 7),(R Z4091 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),(R (R Z2164 u105 105) u122 122),Z3451⟩,⟨Z526,Z1331,Z2406,Z3699⟩,⟨(R u14 Z770 14),(R (R Z1605 u93 93) u127 127),(R u100 Z2692 100),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4016 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R u101 Z1934 101),(R u126 Z3304 126)⟩,⟨⟨(R u1 Z398 1),(R Z4120 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R (R Z2220 u105 105) u123 123),Z3514⟩,⟨Z576,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2485,Z3755⟩,⟨(R Z806 u78 78),Z1646,(R u126 Z2796 126),Z3920⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4036,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1017 u92 92),(R u101 (R u71 Z2000 71) 101),Z3326⟩,⟨⟨Z456,(R Z4139 u127 127),Z456,Z456⟩,Z1213,(R u100 Z2263 100),Z3568⟩,⟨(R u14 Z653 14),(R u29 (R u14 Z1508 14) 29),Z2607,Z3820⟩,⟨(R (R Z859 u89 89) u113 113),Z1712,(R (R Z2858 u117 117) u127 127),(R Z3938 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z905,(R u100 Z1848 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1102,(R u57 Z2076 57),Z3401⟩,⟨⟨Z497,(R Z4164 u127 127),Z497,Z497⟩,(R u57 Z1250 57),(R Z2350 u62 62),Z3632⟩,⟨(R u71 Z736 71),(R u29 Z1564 29),Z2680,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,Z928,(R u101 Z1890 101),(R u126 Z3199 126)⟩,⟨⟨(R u7 Z344 7),Z4095,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),(R (R Z2168 u105 105) u122 122),Z3456⟩,⟨Z538,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2435,Z3713⟩,⟨(R u14 Z774 14),Z1614,(R u37 Z2712 37),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4021,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R u101 Z1939 101),Z3309⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1194,(R u100 Z2251 100),Z3524⟩,⟨Z585,(R u29 Z1455 29),(R u57 Z2503 57),Z3759⟩,⟨(R Z810 u78 78),(R Z1654 u92 92),(R Z2802 u117 117),Z3924⟩⟩,⟨⟨⟨Z247,Z4041,Z247,Z247⟩,(R Z1021 u92 92),Z2027,Z3333⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,Z1222,(R u100 Z2267 100),Z3574⟩,⟨(R u14 Z664 14),(R u14 Z1517 14),(R (R Z2616 u52 52) u59 59),Z3825⟩,⟨Z869,(R u100 Z1750 100),(R (R Z2881 u52 52) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3988,(R u65 Z33 65),(R u65 Z33 65)⟩,Z909,(R u100 Z1858 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z330 71),Z4082,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1119,(R (R Z2138 u44 44) u58 58),Z3427⟩,⟨Z509,Z1288,(R (R Z2377 u78 78) u109 109),Z3647⟩,⟨(R u71 Z751 71),(R u29 Z1569 29),Z2684,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,(R u37 Z1907 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4101 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2188,Z3500⟩,⟨Z546,Z1358,(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨Z778,(R Z1630 u64 64),Z2757,Z3905⟩⟩,⟨⟨⟨Z153,Z4026,Z153,Z153⟩,(R (R Z992 u28 28) u52 52),Z1958,Z3318⟩,⟨⟨Z443,(R Z4130 u127 127),Z443,Z443⟩,Z1198,Z2255,Z3530⟩,⟨(R Z595 u92 92),(R (R u29 Z1472 29) u61 61),Z2583,Z3764⟩,⟨(R u1 Z819 1),(R Z1658 u92 92),Z2815,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4045,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u29 Z1028 29),(R u100 Z2048 100),Z3339⟩,⟨⟨Z480,Z4148,Z480,Z480⟩,Z1227,(R u37 Z2278 37),Z3589⟩,⟨(R u14 Z674 14),(R u126 Z1544 126),(R (R Z2641 u113 113) u123 123),Z3829⟩,⟨Z881,(R u100 Z1754 100),Z2906,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3954 u50 50),(R u1 Z7 1),(R u1 Z7 1)⟩,Z894,Z1765,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u100 Z2055 100),Z3382⟩,⟨⟨(R Z488 u78 78),(R Z4154 u50 50),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1232,Z2330,Z3614⟩,⟨(R u7 Z710 7),(R u29 Z1556 29),(R (R Z2646 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3993 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,(R u100 Z1867 100),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 Z335 7),Z4088,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1128,Z2154,Z3434⟩,⟨Z522,(R (R Z1312 u28 28) u58 58),Z2394,Z3689⟩,⟨(R u14 Z762 14),(R (R Z1601 u93 93) u127 127),(R u100 Z2689 100),Z3884⟩⟩,⟨⟨⟨Z88,Z4012,Z88,Z88⟩,Z952,(R u37 Z1913 37),(R u126 Z3301 126)⟩,⟨⟨Z387,Z4117,Z387,Z387⟩,(R u71 Z1175 71),(R (R Z2217 u105 105) u123 123),Z3508⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1367 u59 59),Z2481,Z3752⟩,⟨Z802,Z1636,Z2791,Z3913⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4031,(R u100 Z182 100),(R u100 Z182 100)⟩,Z999,(R u101 (R u71 Z1988 71) 101),Z3323⟩,⟨⟨(R u14 Z452 14),Z4135,(R u14 Z452 14),(R u14 Z452 14)⟩,Z1205,(R u100 Z2260 100),Z3563⟩,⟨(R u29 (R u14 Z602 14) 29),(R u29 (R u14 Z1503 14) 29),(R Z2593 u122 122),Z3810⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2830,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3959 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1817,Z3052⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1095,(R u57 Z2067 57),Z3388⟩,⟨⟨Z493,Z4159,Z493,Z493⟩,(R u57 Z1244 57),(R u14 Z2342 14),Z3618⟩,⟨(R u7 Z722 7),Z1560,Z2677,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u37 Z1885 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4092 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),(R Z2165 u105 105),Z3452⟩,⟨Z529,(R (R Z1335 u89 89) u92 92),Z2408,Z3707⟩,⟨(R u14 Z771 14),Z1606,(R u100 Z2693 100),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4017,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R u101 Z1936 101),(R u126 Z3305 126)⟩,⟨⟨(R u1 Z401 1),(R Z4121 u50 50),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1187,(R Z2221 u123 123),Z3515⟩,⟨Z577,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2486,Z3756⟩,⟨(R Z807 u78 78),Z1647,(R u126 Z2797 126),Z3921⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4037,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1018 u92 92),Z2011,Z3327⟩,⟨⟨(R u14 Z457 14),Z4140,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1215,(R u100 Z2264 100),Z3569⟩,⟨(R u14 Z654 14),Z1511,Z2610,Z3821⟩,⟨Z864,Z1730,Z2859,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R u100 Z1849 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z322 71),Z4075,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1113,Z2086,Z3408⟩,⟨⟨Z499,(R Z4166 u127 127),Z499,Z499⟩,(R u57 Z1251 57),(R u126 Z2367 126),Z3633⟩,⟨(R u71 Z739 71),(R u29 Z1565 29),(R u100 Z2681 100),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 Z3200 126)⟩,⟨⟨Z360,Z4096,Z360,Z360⟩,(R u71 Z1158 71),Z2170,Z3458⟩,⟨Z540,(R (R Z1339 u89 89) u122 122),Z2439,Z3715⟩,⟨Z775,(R Z1627 u28 28),(R u37 Z2716 37),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z971,(R u101 Z1940 101),Z3310⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4125,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1195,Z2252,Z3525⟩,⟨Z587,(R u29 Z1461 29),(R u57 Z2506 57),Z3760⟩,⟨Z811,(R Z1655 u92 92),Z2806,Z3925⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4042,(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1022 u92 92),Z2031,Z3335⟩,⟨⟨Z469,Z4144,Z469,Z469⟩,Z1223,Z2268,Z3575⟩,⟨(R u14 Z665 14),Z1537,(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨Z875,(R u100 Z1751 100),(R (R Z2884 u52 52) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3989,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z910,(R u100 Z1859 100),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1123,(R (R Z2140 u44 44) u58 58),Z3428⟩,⟨Z512,Z1305,Z2382,Z3661⟩,⟨Z754,Z1571,(R u100 Z2685 100),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u37 Z1909 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4102 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R (R Z2191 u44 44) u59 59),Z3501⟩,⟨Z548,(R (R Z1363 u28 28) u59 59),(R Z2459 u64 64),Z3722⟩,⟨Z790,(R (R Z1631 u28 28) u64 64),Z2769,Z3906⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,(R (R Z994 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),Z3319⟩,⟨⟨Z444,(R Z4131 u127 127),Z444,Z444⟩,Z1199,Z2256,Z3531⟩,⟨(R Z596 u92 92),(R (R u29 Z1473 29) u61 61),(R (R Z2588 u113 113) u122 122),Z3767⟩,⟨(R u1 Z821 1),Z1659,Z2817,Z3929⟩⟩,⟨⟨⟨Z289,Z4046,Z289,Z289⟩,(R u29 Z1032 29),(R u100 Z2049 100),Z3341⟩,⟨⟨Z481,Z4149,Z481,Z481⟩,Z1228,(R u37 Z2285 37),Z3591⟩,⟨(R u14 Z675 14),(R (R Z1547 u78 78) u93 93),(R (R Z2642 u113 113) u123 123),Z3830⟩,⟨Z885,Z1755,Z2908,Z3950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
