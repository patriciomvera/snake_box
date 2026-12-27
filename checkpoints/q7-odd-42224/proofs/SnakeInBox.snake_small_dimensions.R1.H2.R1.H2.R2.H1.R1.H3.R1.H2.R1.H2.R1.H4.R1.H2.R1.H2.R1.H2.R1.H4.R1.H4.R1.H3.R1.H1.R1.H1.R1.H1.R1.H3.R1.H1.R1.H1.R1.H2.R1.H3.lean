import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422420040) (lf 286739) (lf 286739)) (lf 1433647) (lf 9076798001593970114710) (lf 3449251)) (node (lf 82209907429036952849055752) (lf 12148056213) (lf 15772475619) (lf 3244381)) (node (lf 103914386186389) (lf 106115691405471) (lf 16846250155) (lf 15301640199)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 2056371) (lf 12080242740))) (node (node (node (lf 11074084997) (lf 15302516836) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 14967070931) (lf 3522841)) (node (lf 1220629) (lf 16711688361) (lf 1062977070777794724) (lf 3309933)) (node (lf 10671579287) (lf 12953575585) (lf 130307900350637) (lf 109961632350236)) (node (lf 127005875364007) (lf 14027432077) (lf 2056315) (lf 14228570196))) (node (node (node (lf 4899020805) (lf 16644751446) (lf 4899020805) (lf 4899020805)) (lf 11879686313) (lf 1826911) (lf 3457325)) (node (lf 810733704834072708) (lf 9224227824150619963546) (lf 57731273498665) (lf 3441021)) (node (lf 6509830161) (lf 55530505183301) (lf 16040943847) (lf 13087604776)) (node (lf 58827831877675) (lf 14027432137) (lf 1711436586065690716) (lf 125356808634426))) (node (node (lf 112710479126669) (lf 12148170899) (lf 53332690051153) (lf 3440961)) (node (lf 102815008792731) (lf 103915996946589) (lf 136904835899593) (lf 1490951)) (node (lf 11476967587) (lf 8412634141899923931268) (lf 974947) (lf 13087637548)) (node (lf 1351139264859291660) (lf 14430134419) (lf 141304224751809) (lf 13422362691)))) (node (node (node (node (lf 1335429) (lf 123158724870216) (lf 1335429) (lf 1335429)) (lf 7449468971) (lf 712777) (lf 3244301)) (node (lf 11879456905) (lf 12819292327) (lf 1876069) (lf 3318163)) (node (lf 846764701413228684) (lf 105015911309471) (lf 59930565189677) (lf 2031623)) (node (lf 8412526040113757855906) (lf 1794255) (lf 1126035161941164210) (lf 123157382692916))) (node (node (node (lf 13221601413) (lf 2031823) (lf 13221601413) (lf 13221601413)) (lf 26941189365801) (lf 1126021967331868826) (lf 3490077)) (node (lf 5704491029) (lf 136352328220840) (lf 108203214755541699262988326) (lf 3309935)) (node (lf 14966841503) (lf 106115557105825) (lf 15906676909) (lf 117658213859356)) (node (lf 26940786663433) (lf 1062963875027648652) (lf 8389615675) (lf 15436529766))) (node (node (node (lf 4899282953) (lf 16644833376) (lf 4899282953) (lf 4899282953)) (lf 12953460905) (lf 6376087639) (lf 3309873)) (node (lf 118209782145171) (lf 106115557187741) (lf 136904835916005) (lf 3359103)) (node (lf 123705863954589) (lf 55531042021381) (lf 17248936173) (lf 116559507521576)) (node (lf 102815948431523) (lf 14027399313) (lf 1153060609606910140) (lf 12885450816))) (node (node (lf 918820095555379332) (lf 12550824099) (lf 123709957996704) (lf 3178821)) (node (lf 120409073901723) (lf 7084401006900703232156) (lf 16712016041) (lf 12885426183)) (node (lf 15235113123) (lf 127008023060679) (lf 1007699) (lf 116559775957036)) (node (lf 130304007577771) (lf 117112149942421) (lf 17249018081) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 138551887888456) (lf 1335443) (lf 1335443)) (lf 91277957943850287122169894) (lf 794697) (lf 3260687)) (node (lf 7674638256168252833928) (lf 12953510069) (lf 1603340847750594628) (lf 3391845)) (node (lf 2080595991) (lf 1581121) (lf 59930162339885) (lf 92369446043676)) (node (lf 56627600613411) (lf 1925339) (lf 16712130791) (lf 138550545711156))) (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (lf 26941055115281) (lf 68725718605853) (lf 3309863)) (node (lf 46732801187861) (lf 11585104749883086422042) (lf 131407143297191) (lf 3539315)) (node (lf 4362346527) (lf 581699) (lf 139104127590605) (lf 16644276252)) (node (lf 11342766217) (lf 778319) (lf 16980598971) (lf 12482797626))) (node (node (node (lf 756683911430455428) (lf 138553766936676) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466419) (lf 123710025195679) (lf 3473717)) (node (lf 270357) (lf 139100906021045) (lf 15638257865) (lf 10469212167)) (node (lf 123708011454621) (lf 112713432342661) (lf 17248886961) (lf 126455112319016)) (node (lf 129205167055019) (lf 5839167571) (lf 7449862207) (lf 13893107776))) (node (node (lf 1433745) (lf 20669964338) (lf 1859683) (lf 3195211)) (node (lf 981886983952621714) (lf 35738356244511) (lf 7449976939) (lf 13422878792)) (node (lf 99517413499043) (lf 1646665) (lf 679987) (lf 126455380754476)) (node (lf 130304812916909) (lf 117112082825364) (lf 3162371) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 14362992726) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 6241869907) (lf 3277079)) (node (lf 10403094675) (lf 16711688375) (lf 1062977070778040516) (lf 3359079)) (node (lf 10805829787) (lf 175926223028256) (lf 15906726117) (lf 102265050841116)) (node (lf 127004935774371) (lf 5167947789) (lf 16577781943) (lf 1597622))) (node (node (node (lf 1237127) (lf 138552693194836) (lf 1237127) (lf 1237127)) (lf 11215908654132681342992) (lf 68725718556749) (lf 3522857)) (node (lf 99516339626117) (lf 138001260044443) (lf 9076843046387410583718) (lf 3219847)) (node (lf 6509830173) (lf 1630403) (lf 1957999) (lf 12215189544)) (node (lf 8560081976655523119240) (lf 1827023) (lf 2072701) (lf 13893058618))) (node (node (lf 24740957888517) (lf 3959840803) (lf 1008928926440472734) (lf 3391803)) (node (lf 32437539397651) (lf 139101174472885) (lf 128108608430249) (lf 11543085063)) (node (lf 1335331) (lf 125908377247941) (lf 1153052362329948336) (lf 12215222316)) (node (lf 1053944579064422562) (lf 14430150867) (lf 1720442135247568958) (lf 125357211287616))) (node (node (lf 1695919) (lf 20669964308) (lf 6913024035) (lf 3342667)) (node (lf 10478164982626875768844) (lf 4228341807) (lf 15906726059) (lf 14228185172)) (node (lf 125905692598437) (lf 1044945627757707400) (lf 2023635) (lf 102266661453876)) (node (lf 8707655931444491223180) (lf 999917328870719638) (lf 3285391) (lf 2031683))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893173320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 6510272597) (lf 3482023)) (node (lf 10805715085) (lf 846776247694688404) (lf 15504007331) (lf 3277149)) (node (lf 88521223348365) (lf 106115691372719) (lf 9224444023324234498218) (lf 15301927012)) (node (lf 125905692565637) (lf 1695949) (lf 1859795) (lf 13893009460))) (node (node (node (lf 13221568645) (lf 15435874383) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 16846151899) (lf 3277083)) (node (lf 3556941843) (lf 105565331554472) (lf 1892455) (lf 3342701)) (node (lf 12819095707) (lf 17248559295) (lf 139104127639725) (lf 10469629980)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 1024123) (lf 14362787926))) (node (node (node (lf 2751602697) (lf 138552827412566) (lf 2751602697) (lf 2751602697)) (lf 106114751766673) (lf 6510338139) (lf 3522861)) (node (lf 954862087049461892) (lf 9224218816401005428890) (lf 57731273269289) (lf 3473789)) (node (lf 6510092321) (lf 55531042054213) (lf 16040943791) (lf 109962437656616)) (node (lf 10994736874783114616866) (lf 15101206733) (lf 208915598770268) (lf 126456320278586))) (node (node (lf 95118293049477) (lf 12550856883) (lf 12986944728738600452128) (lf 3473729)) (node (lf 120407194837147) (lf 139100905971885) (lf 136904835899561) (lf 1491079)) (node (lf 12013838499) (lf 8412670172895966150788) (lf 974931) (lf 109962706092076)) (node (lf 1351139265060642828) (lf 14698569875) (lf 17249050849) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 6510256201) (lf 3162383)) (node (lf 14026940553) (lf 12819292311) (lf 59930162520133) (lf 3342687)) (node (lf 846763051944411276) (lf 864796144299262110) (lf 68726792478765) (lf 2031751)) (node (lf 8412526037914533249156) (lf 1925327) (lf 2023543) (lf 125356405981236))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 35737416622125) (lf 68725987057755) (lf 3522845)) (node (lf 3556941829) (lf 11585104751532957909034) (lf 128108608643271) (lf 3482023)) (node (lf 1318945) (lf 17248559265) (lf 16980484301) (lf 123155772080156)) (node (lf 1333122667527872550) (lf 1695823) (lf 1007675) (lf 2031798))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 11879653521) (lf 6376054815) (lf 3375413)) (node (lf 118209782210711) (lf 139101174472891) (lf 128108608659657) (lf 3383707)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 16040960209) (lf 117659019165736)) (node (lf 129204227498147) (lf 15101206673) (lf 140754468946108) (lf 13087801408))) (node (node (lf 918828891648401540) (lf 12550824083) (lf 140752589668512) (lf 3227973)) (node (lf 120409073868947) (lf 9298010295745849426076) (lf 15638012073) (lf 12886007872)) (node (lf 8338730055520019054755) (lf 7896134315035445444742) (lf 1007667) (lf 117659287601196)) (node (lf 130303739125925) (lf 14295908548) (lf 17249018049) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 14227767375) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 1549291054145634376) (lf 3293455)) (node (lf 1812127763) (lf 12282405033) (lf 1603340847951945796) (lf 3424613)) (node (lf 4228112411) (lf 35738356162593) (lf 68726792233005) (lf 94568469331996)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 16712130775) (lf 12483739706))) (node (node (node (lf 319495) (lf 125358553464916) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 68725987057749) (lf 3408169)) (node (lf 99516339626131) (lf 105015911276699) (lf 9076870068535266394310) (lf 3252619)) (node (lf 53330676293663) (lf 680003) (lf 130307497500845) (lf 138548935098396)) (node (lf 11879653541) (lf 909391) (lf 16846250171) (lf 13087752250))) (node (node (node (lf 900812293645844612) (lf 16644882534) (lf 900812293645844612) (lf 900812293645844612)) (lf 3959857203) (lf 123710025162911) (lf 3506485)) (node (lf 1261025489326342152) (lf 103916399599773) (lf 15638257833) (lf 10470088732)) (node (lf 123708011454609) (lf 125908377215173) (lf 1153052362330144976) (lf 16644374568)) (node (lf 129205167022243) (lf 6107603027) (lf 1720442135784570974) (lf 116561118134336))) (node (node (lf 1695889) (lf 169328347856916) (lf 6913040483) (lf 3244363)) (node (lf 1286173) (lf 4362592315) (lf 7315742819) (lf 1695751)) (node (lf 125905692565667) (lf 1044949476249747652) (lf 13651140118577370775602) (lf 16644407340)) (node (lf 130303739076749) (lf 14295793812) (lf 3195139) (lf 15302418532)))) (node (node (node (node (lf 1409392645) (lf 15033172047) (lf 1409392645) (lf 1409392645)) (lf 12819226795) (lf 6241869851) (lf 3408153)) (node (lf 12013707411) (lf 16711606441) (lf 1062977070778040484) (lf 3457383)) (node (lf 10805829783) (lf 1441187619047604256) (lf 16980484331) (lf 105563585773596)) (node (lf 127005875314855) (lf 7315628109) (lf 16577650871) (lf 13423263816))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 106114751783085) (lf 68725718556701) (lf 3195179)) (node (lf 117108525670533) (lf 7010609527555859234970) (lf 9076870068535266164902) (lf 3375485)) (node (lf 35736342732817) (lf 1728707) (lf 7449960551) (lf 102265856147496)) (node (lf 1400875) (lf 1958095) (lf 1711436586065690716) (lf 116560715481146))) (node (node (lf 9887797121271134789636) (lf 3959840787) (lf 1004422578034032798) (lf 3350935)) (node (lf 50031738724379) (lf 106115557073053) (lf 16712016101) (lf 11543830572)) (node (lf 2886000675) (lf 117111747289221) (lf 1153052362061512880) (lf 102266124582956)) (node (lf 1417261) (lf 14698586323) (lf 1720439936224313406) (lf 126456722931776))) (node (node (lf 927837191354318982) (lf 99517816152213) (lf 15504023779) (lf 3342673)) (node (lf 88521223397525) (lf 4228341791) (lf 16040943843) (lf 14362001415)) (node (lf 125906229469349) (lf 1044949476249747592) (lf 2023603) (lf 105565196386356)) (node (lf 8707709976289488486540) (lf 1108007568553951382) (lf 3293443) (lf 2031811))))) (node (node (node (node (node (lf 1106053) (lf 116561655005256) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 712789) (lf 3514795)) (node (lf 14026940557) (lf 12282388647) (lf 15772442787) (lf 3211615)) (node (lf 103914654638229) (lf 106115691372703) (lf 1941613) (lf 15435874311)) (node (lf 125906229436549) (lf 1794253) (lf 1859763) (lf 116560312827956))) (node (node (node (lf 10000375941) (lf 15436734566) (lf 10000375941) (lf 10000375941)) (lf 8781505959783715651750) (lf 14967070875) (lf 3326235)) (node (lf 1946329093) (lf 136351657132200) (lf 108203214782563847118798918) (lf 3211631)) (node (lf 14966579355) (lf 12953559217) (lf 16980484325) (lf 13892812828)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 8389615723) (lf 15033876576))) (node (node (node (lf 4899086345) (lf 125359358771296) (lf 4899086345) (lf 4899086345)) (lf 12953460909) (lf 6510338135) (lf 3359023)) (node (lf 1237015) (lf 9224227823600260169882) (lf 57731139051561) (lf 3506557)) (node (lf 53330676293649) (lf 55530236715013) (lf 16040911023) (lf 11274936360)) (node (lf 10994736881380318601250) (lf 14027432081) (lf 139105067180221) (lf 16644522042))) (node (node (lf 112710479093893) (lf 12282388643) (lf 141302345490641) (lf 3522881)) (node (lf 102814874558611) (lf 139100905971869) (lf 128108474212521) (lf 12482723847)) (node (lf 15235063971) (lf 1630279) (lf 974899) (lf 11543371820)) (node (lf 103915728511147) (lf 1744981) (lf 17249050817) (lf 1695811)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 794709) (lf 3211535)) (node (lf 11879587985) (lf 12282290327) (lf 1603340847951945826) (lf 3490145)) (node (lf 846764701413179532) (lf 864796144030826654) (lf 68726792429645) (lf 16912449543)) (node (lf 8412526040113757855876) (lf 1794243) (lf 974951) (lf 126455917625396))) (node (node (node (lf 13221666949) (lf 16913129596) (lf 13221666949) (lf 13221666949)) (lf 35737416622121) (lf 53332555816989) (lf 3359011)) (node (lf 5704687637) (lf 11585104751532957909018) (lf 131407277777095) (lf 3359091)) (node (lf 2214846493) (lf 9445602264933595480224) (lf 16980484269) (lf 125354795368476)) (node (lf 1333122667058085896) (lf 663631) (lf 16980599019) (lf 16912924796))) (node (node (node (lf 110510650499205) (lf 126459138850916) (lf 110510650499205) (lf 110510650499205)) (lf 12953460881) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 819742003734659206) (lf 103916399665325) (lf 128108608659625) (lf 3408255)) (node (lf 106113677893777) (lf 117111747322053) (lf 15906709713) (lf 123156577386536)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 139105000063164) (lf 109964048269376))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 1153045214564843680) (lf 3227975)) (node (lf 837756402579759250) (lf 9298023808193998979228) (lf 136904835670185) (lf 1597575)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 811091) (lf 123156845821996)) (node (lf 103915728511141) (lf 14295908500) (lf 141303956119745) (lf 15033172035)))) (node (node (node (node (lf 1597603) (lf 14228774996) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 1794139) (lf 3326223)) (node (lf 5570256915) (lf 16711606453) (lf 128108474179749) (lf 3457381)) (node (lf 6375596059) (lf 1441187619047604256) (lf 13429720636300764741676) (lf 98966515908636)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 16712130743) (lf 12886392896))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 68725987057741) (lf 3424553)) (node (lf 117108525670547) (lf 105015911211163) (lf 9076870068535266394278) (lf 3449251)) (node (lf 2214830097) (lf 811075) (lf 139104127393965) (lf 94569274638376)) (node (lf 11342749833) (lf 1712335) (lf 16846119099) (lf 109963645616186))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 3557187619) (lf 122610245099679) (lf 3522869)) (node (lf 1269787) (lf 139100906021037) (lf 136904835915977) (lf 11274616839)) (node (lf 864779649745649808) (lf 117111478853765) (lf 1153052362330144944) (lf 138549740404776)) (node (lf 1053937981860438178) (lf 5704933395) (lf 1720442135784570942) (lf 117660629778496))) (node (node (lf 1433759) (lf 169328347856916) (lf 7181475939) (lf 3260747)) (node (lf 10477894764999764770828) (lf 4362592303) (lf 7315742763) (lf 1695879)) (node (lf 125906229436579) (lf 936859236700815496) (lf 2056439) (lf 138550008840236)) (node (lf 6936768500368374268044) (lf 1761367) (lf 3227907) (lf 15435874371)))) (node (node (node (node (lf 4630683653) (lf 15034081376) (lf 4630683653) (lf 4630683653)) (lf 16040452267) (lf 6376087579) (lf 3424537)) (node (lf 10403111059) (lf 16711688373) (lf 1044961022799544484) (lf 3539303)) (node (lf 12819112095) (lf 175926222913568) (lf 15906726061) (lf 10469531676)) (node (lf 100617059360931) (lf 14027432133) (lf 17249018089) (lf 1491023))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 68725718491165) (lf 3244331)) (node (lf 117110136348821) (lf 9224227824150620029098) (lf 1908841) (lf 3391869)) (node (lf 53330676293661) (lf 1859779) (lf 7449927727) (lf 105564391079976)) (node (lf 32438747504683) (lf 12396576851988690042896) (lf 208915598884972) (lf 117660227125306))) (node (node (lf 95117487743109) (lf 12282405043) (lf 1843297) (lf 3375425)) (node (lf 10404368998033204142098) (lf 139101174472877) (lf 15638241481) (lf 12080021511)) (node (lf 10699552943005631823907) (lf 125908377182341) (lf 1153051262549885104) (lf 105564659515436)) (node (lf 59926672416811) (lf 14295916691) (lf 17249050873) (lf 16644571200))) (node (node (lf 1187857) (lf 12685058213) (lf 15772459235) (lf 3277139)) (node (lf 88521223397517) (lf 106115691405495) (lf 16040943787) (lf 15033171975)) (node (lf 125905424130181) (lf 1044949476249731208) (lf 2056419) (lf 13087703092)) (node (lf 8707709974640019669132) (lf 1108003719927611542) (lf 3326211) (lf 16912449603))))) (node (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 794711) (lf 3547567)) (node (lf 10805715081) (lf 12282388631) (lf 8634112179769926238370) (lf 3277151)) (node (lf 846764701413228692) (lf 105015911309487) (lf 68726792478821) (lf 15436144742)) (node (lf 6641602578041397330052) (lf 1925325) (lf 1728691) (lf 117659824472116))) (node (node (node (lf 11074117765) (lf 2031695) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 16846119067) (lf 3391773)) (node (lf 3557007381) (lf 136352328237224) (lf 108203214782563847118798886) (lf 3285391)) (node (lf 14966579351) (lf 12953559201) (lf 15906676941) (lf 116558702215196)) (node (lf 1384489) (lf 15906480269) (lf 8389615707) (lf 15302312036))) (node (node (node (lf 40134926016521) (lf 126458870415456) (lf 40134926016521) (lf 40134926016521)) (lf 11879686289) (lf 6510338079) (lf 3178801)) (node (lf 10256777031044682629126) (lf 106115557187757) (lf 15638257893) (lf 3539325)) (node (lf 106113677910173) (lf 55531042086981) (lf 1076488969238724782) (lf 13892911144)) (node (lf 102816082665643) (lf 15101206729) (lf 140754468946156) (lf 138550948364346))) (node (node (lf 112711552966797) (lf 12282388627) (lf 140752589668560) (lf 3547567)) (node (lf 120409073885339) (lf 139100905906333) (lf 16712016073) (lf 12483354682)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 1007715) (lf 13892943916)) (node (lf 97318390292621) (lf 5704933445) (lf 141304224555201) (lf 14227767363)))) (node (node (node (node (lf 1335431) (lf 16644636744) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 696393) (lf 3244303)) (node (lf 14027071633) (lf 9076653868811560468630) (lf 1603338648727339076) (lf 3514795)) (node (lf 1302559) (lf 860289795624386718) (lf 68726792429613) (lf 16912539772)) (node (lf 1368103) (lf 1925315) (lf 974935) (lf 16644472884))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 35737416605737) (lf 68725718605909) (lf 3227943)) (node (lf 29139004465157) (lf 11585104751532957843482) (lf 135805726941383) (lf 3391859)) (node (lf 35736342749213) (lf 565315) (lf 15906480301) (lf 126454307012636)) (node (lf 1333122667527872520) (lf 647239) (lf 16980599003) (lf 105565599039546))) (node (node (node (lf 110512261177481) (lf 16644866148) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 123710025195735) (lf 3424565)) (node (lf 963857191810515078) (lf 103916399665309) (lf 16712016103) (lf 3539327)) (node (lf 123705863938193) (lf 125907840344261) (lf 17248919761) (lf 125355600674856)) (node (lf 102816082649251) (lf 1728595) (lf 140754468831420) (lf 12885549120))) (node (node (lf 1302673) (lf 169328347856916) (lf 140752589553824) (lf 3342663)) (node (lf 981871590655615122) (lf 1564735) (lf 1925227) (lf 13422362631)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 811059) (lf 125355869110316)) (node (lf 103915728511117) (lf 117112082825364) (lf 17248821441) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 6376104027) (lf 3457297)) (node (lf 10134659219) (lf 12953510057) (lf 130307497435301) (lf 3539301)) (node (lf 6375596055) (lf 175926223028272) (lf 13429788191944845393964) (lf 12215091228)) (node (lf 100616656707747) (lf 7315497029) (lf 16577781975) (lf 1491011))) (node (node (node (lf 1122439) (lf 16644735060) (lf 1122439) (lf 1122439)) (lf 11215841098488869093392) (lf 68725987057693) (lf 3457321)) (node (lf 117110136283283) (lf 138001528610971) (lf 8781695141208057757862) (lf 3187075)) (node (lf 4362346525) (lf 1614019) (lf 9298226494919463764140) (lf 98967321215016)) (node (lf 15637749925) (lf 1695943) (lf 1135045110511911098) (lf 12482895930))) (node (node (node (lf 24740957921293) (lf 16913465468) (lf 24740957921293) (lf 24740957921293)) (lf 3557187603) (lf 1008928926708908190) (lf 3359035)) (node (lf 32437673631771) (lf 139100906021021) (lf 136904835915945) (lf 11275395112)) (node (lf 1008911880453079184) (lf 125907571875973) (lf 1071986469257216176) (lf 98967589650476)) (node (lf 1053944578930204834) (lf 102157552558725185994768402) (lf 1720442135784439870) (lf 123158187999296))) (node (node (lf 1695903) (lf 169328347856916) (lf 6778806307) (lf 3293515)) (node (lf 10478164982626875818004) (lf 4362592287) (lf 16040960235) (lf 14227767303)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 2023651) (lf 12215287860)) (node (lf 8707709976289488486564) (lf 1108007568553951430) (lf 3252619) (lf 15436636262)))) (node (node (node (node (lf 10000343173) (lf 15301640271) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 6107586587) (lf 3490073)) (node (lf 7748434236364146507923) (lf 16711590057) (lf 1062975421309026468) (lf 3195245)) (node (lf 14966595743) (lf 12953575601) (lf 139104127639781) (lf 13087506460)) (node (lf 127005875298467) (lf 15906513101) (lf 140754200477928) (lf 1695926))) (node (node (node (lf 2751537157) (lf 126458199326806) (lf 2751537157) (lf 2751537157)) (lf 12953460911) (lf 105180088500219139439820828) (lf 3309867)) (node (lf 117110136283269) (lf 9224227824150620029082) (lf 57731273498697) (lf 3416479)) (node (lf 4362346513) (lf 1613893) (lf 13503516619794991923246) (lf 11274838056)) (node (lf 32438613270563) (lf 123709085556937) (lf 208915598884956) (lf 123157785346106))) (node (node (lf 95118293082253) (lf 12550840499) (lf 6510338141) (lf 3408193)) (node (lf 87421711769747) (lf 139101174472861) (lf 15638241449) (lf 12080701492)) (node (lf 11208532131) (lf 7822338331541218279556) (lf 1007735) (lf 11543273516)) (node (lf 1351139265060642858) (lf 14698602707) (lf 141304224751841) (lf 138551351017536))) (node (node (lf 3288473613) (lf 12685058197) (lf 15369789603) (lf 3227993)) (node (lf 86322065875085) (lf 106115691405487) (lf 15772442795) (lf 15033491552)) (node (lf 99517413499013) (lf 876621) (lf 2056403) (lf 109963242962996)) (node (lf 8707709976289488437388) (lf 1108007568553853078) (lf 3350935) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17f632d85fc8c4b196c31243818d120e02036c68900d9000e34480028ccf1acc33f462f8d6618ba32cc6b30cd9191635c88f48be71ae42f946438d721a7a31cc6670c7118b633386428c1f1afc30746178d7e1962040c6ab0101184e355869a84231b2c108415d8d9605722b9c6b10ae5183e3578572877b19f41de43818cee0e02108c64504210576316815c8103185c040406d8c2601b22fdc60f00d9000e2fd80028bfb17f400148eb84c623fa338c3b30ce118a619b88ea8a7f0bf44aa43d787b610a20cac2630c5100ce0198194877b0ccc1eb43ad875a0ef2226c3b30a7d0d9e1d8844c86970cbc1a54035806a0d9a063c031018d23261dd894e86bf0ce44644051866e0d7a01bc03700a10f361da83cc819f00e406740cd807203320d2c03b0349068e01d81a288af0ee422b4361866e0d82243c33d090d116e1dc845a88b30ee422c436f86720dba1b5c33906d5151e1dd854686db0ce41b64053806e014a27ec21d09f9251601b89448bb70ee42ed48878072221a4b8c59706d212ca160c2c100d90ffe21d83fe8be717cc001496f8cb21afc366496d90be124a4b5c2ad04e2192c32bc6cb0cad22f604688bc92d316d415f46ad8d961ab211ec247047a01ea4b3c1c905791a962d982bc8ce30e0429f86710d721a924b2c5bf12c721c413c4019803217d24b0c5830afe140a4aec26305a625724afc26312bb16cc0e682bc9217112c224889e861f01c4037830e87ff02c448543f987f215e41ff46a78b4616fa308c59706d20ffa160c6a70c210aee160858105750d8e19b836292b70da41fb464f8b46193a4acc5390ba90c16182830300f5255e1dd83b50ab5255613182c9057d254e23d84b292a3137424c490b84e6193e327890b0b7d253e23d847d0a8d13f627e81d4929b05b40e481f4929707240b546b78b46175a2f8c6b70be2000a335c6b30cd525262ba89478a56171a4a2c087003e01424a1c665063119e633c8380928309cc30dc61b01a5230e12f82cd05051ad60ea82c48d2b18842464243832212a211dc243047601ea305c60b00d9188646186948c3b1ad430e46078c0e1882306c60d00d924fe2bf846f073a0faa092c12501e124f626a859e8c6f019c0fe46038c0618da49dc863035d18d635a86349273131c24d431b8636218e43186348ce719cc1c04937826e0c6249ac4e10b3d24ce16e85e10b9d24c62be84e509351a0e1ac849e8ceb1a0c2fcc3810bf219d2497c06703fd1a3e2bf89148c3f1a3c30f492d8afa171a495c47b0b2e0da426584b89213164426a890891cf239c2de4929897a124a2b3c48d0ace16f2449c143112616f20c6c0ad04f106260c480090319249e1ac83ea924b0b642e5492388f60d4c265849c924305f41ae849c923f113c1ef83f6923b04ac18c491b90e2243a48cc3db07d51b2636486cb0c95245e28c847d093124561a683ea9227093411f807a9223094c138490f8b4616f2486c25304ee21c42de490b8d6a1b02475c5cf0b96146c29588ea92130da446885830971176e092842508ad17662ed855f0bb1241e2d582aa920b15942b585d69207159c2b5848f1203218413848ff8c5201ec47ec0e106120afa314c1c70c5123ee1a9849891f30da420048f788fe126a47ac671070118a618382bc8c0b181431448e383920b0a180c3d907d90bfe17f83008c4f11142eb411d857e0b0c08e88e282030af408082c481eb189c07a48f389ce167a478c35307e523be2c183ec91db0efc23748eb8b5e0e4a474c2df0b95239e2eb888b0d7523960e481f691c7086c03d48e1891e1a5430188df8ca209e246ec47b0931236e18e88d9915e09e246bc52509352356233846f023e0552469c3a30b8d189e313831c91a30da42cb83fc919f168c466c50f0b79232e2d485be919316442c9836e918f15dc24d48c58aea0afa45cc1e3117216f2461c6ab0d8523061a9849c917f09d4430848e86030c0403d48bd842a047403d48bb82de1272315c6070c5522e636186418d561902348c6bf0d2122de29685c8916b0f6c1f648b388761702458c31504df09bc457c6470cbd18ee35c863a915b1144214486b8b061272313c86b0c4d1fa63f4801691570f1c1bd48a98df2205403d48a7878e11ba349c6b50d251ece3d986e7002d22962c884c90b3d228e23f849c914312142c4489f80da0e0430686b90ce1227614a879a9137199418e489989b6167a44bc3a30b9d22562d885ca9127219c18e468d8d1e1a32448c65f0639223e1ec83fc911b138c24d488b8d961b22444c5b10b11221e090809d019922161ed85888cab181c32a464d87b20fda30dc64d0d7e186a441c5050b7922061ee83ec90ff10ec2df46ad8d5a15ca43ec0bd050521ee02f81fe8c2b19bc2ffc06d0bfe185243cc14b02a601ea43ac4db10e921de2948181093521d6294849a90e7094c2e0827310e31804360486f84a609ca434c14310d121b6433831890d71afc32f4869863216fc433c65f0d7b1afc35e4865879611b234cc6cb0d31218e35a866080b303e407b805901b2035c2fbc00300da17cc35c860c8beb000c2fb85f490c3194442fc6ab0d291996303866490bb000c1c085f50d6619ca300c6010c9d216e2d485bc84970f2c125855a8c8f1afc326460b8c161adc323414f85a60ad40fd4149829e052403d438f871e005a42cc35307d5) (ReplayFast.packedGroup 6 0x14e42a949e9903627a24fdc80906d220ea4fcc22f112527ce23d88768c1f279c4f9425b88821ada106c25b07aa183a0d5c20d040e06aa4fbc2070ce100ce01981ac8da31b4438e889e93eb11f424f49f393e2227c09882f7063127c611682f5062d27be31d860c93db13444f5c5990906067c25a4649846a227a11cc64904711a8628a83810d4127a637e87ed113d279e11a813f063919d633a843e93cb11dc24649e38eca1b643af889e91f3165c47c49e1827e17ea1a3c3470a2d277e03383a88d5f20b400a800b00261aba4eec4410bad276e0a183188da7205436949d98a4a171a4bcc52512f108c611881ae92f320842958015001625e24ebc6f50ce5275609e8318854f0a0c12e82a693a70cec19e858893a300fc0d742f182620bc418c46858d0a0d9a4e0c0ad10dd045e2d581171381273e1d983b10ba50cce19983350d59111e2d58447138125463f4875512a21d4a4e5c7471395254639c873b12a20a5439b49518b2a1d2405682990e7a254447989cd881e1d0a4e5c00b002a004c32d499d8b561ab24a8c5df133a1d323f4c7e90f5a20e43e3885712a2272614a879092a30a643ef8951138f103c4084951815a25444e388a71095271e056899c92a317a44ce884a8c5f18bc01947e98fd225424e2c4750919270617d85d692a320dc4e089c4869f0d3c4a849c5881e203c20688a71091270641b85e3135f103442447f78b1e21023f4c7e90f420a542ee87f705321f4a3fbc7bb0f0a094c48687f70ed226ae179887a8da7002c36947f7902a1fdc17387270fe70bcc49b47e98fd217743f989ab135e27024e1c2990f2526be273840f135d26e614c87a6935726ac14c840f1372103445387a49383139c20787cc8f87123426a84730f8526fe14c87a8937b191c13c49bb818a0a3a4dcc7cd135f0a643cd49758fa225d24d5c9ab0f291fce2ee87f3135e26e411784e7081e1d8a4dcc18d0c8e197c3288603097a06bc18b804905e6139c3da49af815a26bc4d989b789ce26da4d7c1370a5a173c17384e7081e1c823f9c5dd0fe6089c11789af13561d624d7c9af136a1ee429685c70aba16b42d787b3078226de20787b4936b02b44d9c86f0c8e197c4d8c2f3063126be09b852d0b9e171c17385ad0b5e2664392855d078619de00586768fe717743f989ad8f2626ae2ca859e8fe702b43f949a9880a201a4cec2f310de050c4578318932326441fe46138b1a196437a803504ea12943098650930b0bd417b85fa8fe7261443747e98bba1fa43bc8777133a16543f949a78d22123a4d2c65d1116266a4d1c473098212323f9c59f097a139c3bf80490fe61d5c29685c70b5a16bc20586890f12260e1e1846e8fe708bc49d89828fd31fcc14a879313420b8c17287590e2e08bc09b831d0cba222c207879b11e6164c3f487a29343173c4cfc5cb0a3614ac2d78996933b0a643bd47f3852a1fcc3bb499b8b560bcc31346898f061a224ccc143026e1caa4cbc79f002a002c009869e927b164c49e49958f26264e14a87789323032c22b83f6931f11ec264849a931b15f42bf84b9051a0ff24c5c2950efd262614a8788930f189c3d149858c8e197c4c1c2f3062d260632f86471221189e2c7862692ff14a426d85548f67002c3d9497d9052173c28d852b08f225ee2d785ca918b048c09484288fff0b743f7c52d0b9d11e600587ee837f20a446287fe82bb06fc23c815c8fef23143fb43d78ece14ac00583d692f3004c33649778f06173c2e5851b0a5616bc344c0150026002c3444975802a004c005869a92e70c441534955817202cc35547fb8f721fea4a7c87b121b197c323827091ff0c4413682a291eb1aa422647fb918a1fea475c63f038523162e585cf0b5a16bc29a800a915b164449e43d7802600541eb487b845e0c5a3ffc5cb0b9e16b42d785350fdd1fee2e585cf0b5a16bc29a87b3802a004c3d94677802a004c33b47f78b96173c2d685af0a6a1b4e00a86d28fe70a743ca47ef802a004c35547e985e623cc2c585ab0bae1104222846b0f491f8e264847b093a126c1d180508f9716442ee8799899e167a0fac2d300be07d23bec57f07d91d86169887a8e83072435280148e3f16d421440eb8b6a03ac227842887f30fe41fd859706611c3e23e85888e0f09ac134838c8df30d341df83a88a7f039c2da853e8deb095412b85f48daf16d436b82be8097012c04840e987b616d407488ac8ddb15ec46246db85fe01ec07082ba897709a416144b7896e15dc25d46d781d60e32369c0130cfd1b2e19b83f080d300a403446bf83f607d428e8529002a002c0c546b98fa2073400587d103920734009869a8d670b4c47546b18b52243200bc6ff002d1abe38786b08d571c2c357469f8dc61aaa34dc6eb0d3d1a2636f869a8cff1be43f4467d8e0e1a2233bc6d30cfd19b6381867c8cb71b5c33b43d78db619b21d7c6f10cb50e4e2d783d686df1bd41c94339807a0ce21afc3b706bd0db61db836e86d70edc1b54331876e0db201ac3af066200d21c9c6ed0725005600a83928017002c1c9401380260e4a00bc7ef002d1ac63ff80168d5f1fec00b46ab8f32005a34fc7cb002d1a6e3be80168d131fdc00b467f8e3e005a33ec7f3002d19de3a080168cdb1d8400b465b8fc6005a1c6c38d002d0ce619c801686770cec00b4337866e005a19ec33d002d)) (q (ReplayFast.packedGroup 6 0x1c7a558c5830931285e50b8498842f149c10b4a2786be289a557c03b007a12da54ac3b7077612da197c32f1529242e1d8890a953f160c54f45f1865e17c2368c7230da126462cd8990931b166c4c646db85921b6a3a0c2690e811c96266872494d714bc5354a5d89ce2972513c03d144d1b5e38386d682bb09640ae497f848a25fa49cc47b12712ab62f488f2869f149c1a740eb87c203aa1ebc52d07ad2a062ca8a809537166c54d4a878bd22a1a538c4d114e11ffe2f287fe88f320a423c421f8b66087a034c3a500d10d7e01e835e86db00f41b64331807a0cc2555c5dd116d2aa62bb84e1118115ee0e682c2820315d42bd8100954f0d142474aa5906e0f6442041eb88e612fc246405d80ba00bc0f583a89547099c3554aa181761aaa51ac4e50931226e2668a3483f316541ec83011322226c1f5417d82fa0d7425041d983b207e21b5c03d06d52a7e1f583ed005a025c19e4a9d85be173a54dc3e10192100254cc2d301ca042a54bc7b10f692a561a0834510b90e7e2d185d2811f15542ad839f011e0f3227bc55d09ee156a549c35d124202ec50b4a7f813a29fa29ec58d05ea14f42ea4a918bba212a547c5dd10712a362f585dd0fbd2a2e1f683eb016e0cda544c6c1119d0e561ca8490950f17ac3eb44f789ee151a542ca851062101c4174a85881a2a0e202883a8f8b0b4416c87c505e61f72540c59b088a210253fc121019d0d8e011836294fb099419c4a7b800e00440c5472588f605f40b78339097119de3928676943b0f6450e453184a616a44b5451f9052147c298847894f320a4295851b08f1087e2d885b50d5d086e10d821f02d529de1f18099085129d6009800b0181294e170887c8f7b095c52946958d2a233a334c4310f7917c62f88669069523861f683eb01420cfc4704a7384e215bc24749f3898e27ca534c14d14d129c62a0848112e129be2a08481096929b60db87c494d709044974a69828e01ea533c5a50a1616f2532c1430639298e445825a819b049c0664a61867e0faa4bfc5eb12fd297e2f4859e94bb0f1c1b9837b004600dc0438a0294b70f642c9892992520fb252cc5e9140d26de217889e9327028406941b7836e1e4a3dfc6bd0c651ef62d385be8f6b16fc2de839b085619ca39dc5910f311b9e11a8145063906de4c9873b036e16543cc86e68e3314e450746e7836e165447987b50dce10443df46e78b2a06dc4db87bb11e61ed4373833100920a643d7859f09b61c6420487bc8e330f6444780c50e321edc30dc61b04f11c66095813713061c641f683eb01760d8252bc27904e2295605586f494a7028c13949b7836e16544db859e94a31a4c481c6c1121d1b0e24989030d85293e32f86470319293636386550319292e0508278947b0bd417b889e8e770a6c39d49bd91161ada3e3c65504e11f061ec87b781420fb23d8c507121d1de61c28387090616dc2c446e586c20faa0dbc1b70f8e0a643d782950ef20a6c39d859d0dca1ec43db85a3137a1f0406885bd0b7e141451e85e90f7d28f62068411147a1eec47d87b49493261418c49bd8dca1ec43db89bd01a31b1c332865504f209c405580d10dea291e18c89e7130926f60db87c70b461b943d887b70b7a16fc283850d0bd21efc203840d08561ef43dd860f07b20fb432f80a1137928fe05e83ec947b11fc2c186e7086e10cc38c87bb07da28ec05a833c942b10dc35348a389b6228a4e1c2650b32067c14749ad8982168c4cac473142125b605083ee92530ff41fb8127012e0332137c26f13b506de2ee81b6913700b41c283608ff70f641f541b7836e1efc3c985950b3e139c20887b4842f136c24c839d0aba154c10b85468f87139c50347b38caa09e23adc7fb0eb515360538278836f270c4d681b70a4a15343dd87c1036e14143d986970caa06344ca47b3897a24a41a187c30f69153651f85df036e1ecc2e58a150a991ece3dc857f0b5e16b41f583a30f65153639d87c10ef212f40db85050f72153429a852305ce1ecc38c83db014e0fac13c833f12da19422a6c7c1097a06dc3d785df0eb60ba4117889b0a9a11ba44dc1b70a0a1ebc095810507e60cfc249889b0d2d06de2ef87b9147a173c52387bb0b8e15fc2ba85af0b5a1df41f5859f0f6609fc1ad83a5073a24fc08288d501820ba4038808d002207640fc81b70315291e4db89ac948b119c521c11f08b526b62ef89ac94831ab43254a3f85361e4a51ec5df09b626b251dc35d0056128251cc47f02ea2302314c5df140d172629285c90c5215f424c4a378bbe172a51ac47b097124ee49d831c9467161c1f64a318b5a162246bc4df11ad28be3c985a90f5904ce0998318945b164c3264a29843228a24b3c26912cd28ae13580e5057d28a60b381d4944f17a42cf84cf09ce0cc2512c29b0f59288e095846a94431e4450fc2950f59185625384a50326185401a4a1d87d60fb44e2c02d06c1142628489c494370994133833694330d4c24e8a178b060fba50ac2950f25284e12282db06592846504850f0d87217c36185bc941f163c22285d2941b16f4505c87104e12826287848c8443164425c84b30442068a503c5930b3d281623f8876940717a4453462585560ab427a80dd0c4a19e2500c5ef114d02e638b80b90d3d27fe06483e111a104b606b812d01ed21a6219886884c30f8c130858893fb) (ReplayFast.packedGroup 6 0x29a402980610576073c27e832b0e761ea415080850f4e1eec3d685a30b4d021626d85270aa9018601286e30f3e29a40a3891300a6039c042832b0b9e1eb42d187ab054202e42aa84db099e018205cc5a30a8608742a289970f52169c3d382170afa161415e409189ba2ac2042c02501ce03ec0a887a5010a265c1d1840d07e61e82042c50509f2146c128825f0f5a1ddc505890e80a7071c15d80e701fa02140fd402580a602440128053048a1b8c3cf82ff00be04240a780e7010b14bc28e8996804b009408380530f261ffc4de8777145e0214048cac11425021606a825305de25aa035c60104e100963d580530ffe1eb43c98a2f137a1ddc12980a110de01ac1228ac1065a192c32b82ef05560ab403380250c021b0444581db010a1e94501879b01e61e743cb85bd0d4e0e6c27a841b081e19d2042c79d0f2e189c2de86a70f460e6c27a84330856164c35087a111e612241ec86e480d71804360864b0cae091408480d5056206ec44181fa80cb060452940618f52169c3d3405380ca014c0868061020e093403587ad0bca2b2c196899701ce0c3a035c06500a60434042806b0bde11ba035c5a300ca014c0868061020e09343ac879d0dc21e5c3d287ab0bd60cb4177830f056a0adc159829d01ce1ddc4cb84ef00d61b3c36680910caa1af405582710dea1ed2035c5a30c4e038c3d186c7060219540c687a080a726f4560806b0f5a1ddc3ac80a100ca093419682ef061e02e4084809901ce0ad415b82b300a60f141e589970f4a02444b180e38b46189c3d188cf0b7a1a9c3d38505086611f428187a10a720f642ea858b0b1102463d986ce80a71ddc050824d012227d400f87a701861a7c07182a500a623cc2bc885881c711fc0b781b102d502e63bb8065049a0cb4187806b0f5a1d64050807101fe02144fa87a70172141434740b98ab2157426d84c709be151c05c81d30975037e3008a8880d717944d04065952e05843c980df0b560c7c177806515820284129886f0c96195c15680d5021200940358387074e0e842ac855d0646151c26787aa81bf1d6403281610f262b0405086e30f3e0cb4113824912261ce406f800901c61eb44de877703aa09e43d386510c0608fc45382a50f36012445281af09861ea211fc75900ca05843c98ac1065a037c3cf86e31226002407187ad137a1ddc0ea87a708fe1e9405082790c021b0435387ab0d6210cc26d85050f4223ec56141d58142143c35840e38b9e2b2c295899700d6038c08440df84921e7c3718913044e1d6403281610f262b0405080b9053a1ddc0ea82790f4e194432080df0d3e02ec01287a10212103c071879b14061e9411f87ad0b9e2b2c2958996847f10cc55e40df80ca1d6400380990212015403581e3074e143c06f87ac83ab136c0ea869f030e0264084806b074a0e9c25041d5805600b401284a10212146429380e3132d02e607981d501720a920eac0b30549058603287590dc61e7c17f87bb0f5a2b343d38531122608fc07086db021200940358387074a0e9c0ea847f02c2127a566c0a1152e27d6287868f923609e2213c50f1171019608386e30f3e019417f80e1122614c2032c427021a0e9c06f80650f59037e2f28a9c80cb1e4c086842707420e9c03283a500aa041c3ac868f01be048c34f8ac1065a089c3d5829d0eee2444328864103c6143c3d384db08fe1262347c6e30f3e244c03d83230a632b0419643238646088c2ac4427820e035408686e30f3e01ac00389f512262b0419682ef05fe1e4c07885ab084e1a3c3d687ab053a14c43bb468f8d1e1ddc129896a93eb04340148027020e015407080e30246265c56087930eb20cb41138acb0f5a1eac14e877704a609c4328864103c6141428789f50f4d2b2e28d85ce9593175c10785d2958f094c50588ca83a30bfc0e882ba958b139c561c4110f350f362ac855509ce0f32560c5eb0f552afe4b186a6957b143c43944bb8b6612ea55dc519093521ce2d488728d4b16d407382be89f313e43524a978eee26f614e87aa8f7716c42f285ca8d1f1794492461985e61e4c2d985b5132e1044206879b0d1e1e82063c2c10c32031a2d3c4730e721d642608a108b4b276c4de865c8ad7098c2cd83d9111e28b44c880390bb616d444282c502d22a7a089ca8f11e501763f388130dee017452a865f05ea0bdc4f385fb14c21b1c087c65514ad017624481a702861f9c40986f70ad616842d485a50b4e09c43dd86530c02181433086c114ca279c113822d045e1da402e889f0a1a10d42e1405d84da0bbc08781130f42098c54b872705a6257415e82bf01ce1b4c02e852f125d01760e48a7b00ba19fa54bc437014e03da02ec1c71152073436983c500b929862d187b1121e16fc286842b113d05960b2819f09720da4208880494ab191c35e827904e2295454b438f8aca09c21c6c9d3071e0e342db46af8a4e1464357494b84d2120c0b6894a925313140d748df91be2882477c3d91251237e3d68299140e13a426d885104da133c42a84e7102212f455d85930546103c143883907b223bc53088df01421df2530c47314c123be428840f10720f6442a84730b1223bc46f8a6190be298424748ef814223ba55dc59311e6164c4088abb111e103c41c4abb8b261e641984ab98a5e14743574ab781ce042a55ac1cd0a3a15042814ab381ce))) (q (q (ReplayFast.packedGroup 6 0x50c22e8311034e163c13685650b16132423d82a304e20c3c300822f0cc21b044d889db121e1a9c53682ef0a0a10dc4c78499005e059406188fb07d21d8c4038721023a15ac05a8338818720bc06189ff1009059615b8301100a05944ff867e864720fc180883486432a3c45b8768861f1594486831c856f20bc40388f110790a2642b87730b62093e29685cc847b120c2c188d100f300e454f406180c209e2039c175030a0f7419d401b90520c3c1cf87d1105201e42f4881d0286006c1da83bb0b3a155c11385dd105a168c03988210fca1bcc1d58a55112101e6414801b076a0eec2a984e7100601e4204881880f320a42738803076e0ee4516840f102901ce039801b076a0eec41484db0aae01e42a985eb047a093c0ed85dd105a168c3e885e9103a089c190882509121f941db83ab0772299420688930cba197c40a888b0d7a28b42df8819085610d4507853b0d4107c60118036813b0b5c2e740778302230a00dc829064614141c4838b00ee20844bc85290d5e1e7c26d8321104a1d9c0d3807900e6168c14c87d1049e255c2f4881d052a08bc3f286f307561e0c48788b90d761b1c44586650caa14f418b831d04e209e417b814504aa095c00d85f680ef0c8c15b850507160e0c24481f10ece14dc14484cf0f3e0a542ca8825034e1e0c4d186970cca19544888a6d00ee0bbc17e887b0fa101de13185b1071201e403b82bd058a0b5c077809d00220694147428989120e2c1c185370bba069c03c8073076a0eec2ad832b049d07c619181a7056e14141db838900f20eec2968ab903e20e9c41284cf0b2212cc54a857d0b0a120c0d182950f060a2448782bd0d8e1ee432a8910874f141415941f187122ae428281f1076a0eec1d3881d0bd2156c26782b310490e9e3f286f307560e241c58383121e1b1c36086650caa1a4c1d389570bd61f441e68783122229b41698677027a02121e6c38907160e0c17082cd0cee1ee409e89b0874f133c4d188248743166c3264323847a1d1a190c3b7077616444a942b787120e2c0dd83210a5a0f5c4bc823d056e0e7c03c8073076a0eec127855b0bba20a215bc7470a0a0adc412882913461a5c191832b0fa10c8e31683a0847b08f44144321905a0c8c414839f03760c82187c30f0f050c863b387d10a0a243c363862d06420e8611781de873f20a4195c2990f3d0c8e1918529104220b42828829121e1b04349879f13460a6c3a34323905a209419188210a0a0edc1dd8829099e164454a84b308e20cac0cd879e8657168c1db83b50e8e16f43608693091a1244262833f06e6200a191c38b0a52131c5148a94864308f43a3431f93462184488430f852a1e7a186c90113450ade2678828856b0a6c1508794836311fc0d8423d87120e2c1c1829b132d06c60b7888c82db0c5c43388ce820708f40b6405383920b4c007805302060aec070823c80a7014c16981c9036205b629781fa8207014c16981c90362040c29781fc8207003c45e82d3036205c40b682b70211014e169800f0012014c0e481b1002a12ec0708103001e0024029851d00290ace52889a2849b1944300885f0d82159a10ec011043908fe207879a843b033c4e141f38b1e1e1a0eac6c10ade1a4c24641b1801e002402982d300ce07543a041998332252a0b6c26903920b4c15e82c302460754007800900a608f40b6416184d205840e4800f0012014c16981f30e820aec03380e1047a25340d841f582e614cc34141f3801e07540f988bd03ea048c11e421b8b46189a0fac2d3021107ce0ea826902c20724007800900a60b4c0b6c16d036107560e4800f0012014c169826900ce017c00a82ff090a12ec2d981230d660c3410d822303e6140a0b6c1c9001e002402982d304d205b44a681f500ce005424284bb0436048c03d41d3888a16920e8c5350a4600520d8c1fb0a5e1afa0b0c17114a5053e44589870f4904760e4800f0012014c16987410576019c07083eb0746040e11e81fa81f70d5405cc0bb07dd02be264847b05360a54057803b033e02e407d849911f600bc19b89ff150903ee24b85290a9e038e0c3802106f902e6057819f0076132423d88c1093a20c41ab833713fe2a0a057c4c90b2211ec25a8549099211ec49588fb1509023e053813711b5021618e831904f209c411a898500c302bc37a405385a6039c2da870711c500960128321004a0544371879f14d2051c4898053065601843ac87930ffe28bc4de877704a61eb413886010d82192c44587a5081a16f43d085050f56021429c821d141e07ec3d18103060102163d28ac50aa9018601281510dc61e7c53481471226014c03087ab03b60cac3c987a50f3e0a7415087770312094c26d80850b9215543d685390a8a09c43d4864b0c02163444586c11196117c1cf4061804a0cac0298793137a1ddc12980610eb21eac04285cf0f5a28bc13886010d8223343d384db118e167a042c79304a60cac282899f0f5a28bc506406180a61e4c4de877704a61eac012832b02a21e7c37181471226053453482a10e7201843d382710ca2217c042850513461ea42c884cf0a8a23cc047408583ee24bc10e83cc80c325fc294821d03ed014e3d580250dc61e7c534814700c20aec0e7814d03a205443d28053132e16d436b811d0b0e2acc22c840d0f4202ec1804053804a1e7c37181471226) (ReplayFast.packedGroup 6 0xa3c1748453061614b411182150aa90e2e355838b09061c940b5451594da13f64c089b089f700ec2c5858d0b1e16e441b838309af104442444bb85ae2252232c3eb005a0fb2219c2630b62162423d83ff87d60fb446989c487f30b542e540c385361d2a01dc06b0b1e163401d87a90f461ce426b8a59018600ec3d08087881a1e9201dc06b0b1a0eec14d83f90b16163c035808701861d2401d89cc87f301ac061829b0e9210343a640c380d6163c2c6808701861ea439c84d714b21e9452d83691585030e035858d0776162c2c6806b0b1e021c061829b099e2964208874c81870eec061829b051a1d0a1ddc29b0ea1030e26b84d50e85021e3a5829b0f4501ae061806b109e162c043858d10a6163c42087ab07ca2a941fc83bb101d0fe653889ff06d22344326803907da0fac016834d14361aac23c8483077f108c2c443bb898a15842b283eb07760fb21c1c85707ca2a943d5884110a6203c0b2838307d501ae061808700d616341df89bf0b1617ac3cc43bf8b1e16342c587db0f2a1f543ec84cf051a1f3426283be87d3193c13843cd890216cc55a43bf87b215842b2830107d60eee050833f117d0a3611e836905190e9e3d482990fb5030e00d858f010e0f941d38aa50f5621042c6885300d61f7413685650b1621644078049077621243fd83ed06ba02842f780c3025605440a9894101820314006826710f20c140d0828e87770e9c043858f07ca2a9442c83b98822203a1dbc5ad0b5e11e21d3c08700d6163c2c6858b074e1f6c3ca87d508f613241468369074e01ac3e680870b1e1f542c5858d0fb61e5423d84c9051a289c1d5c4110fad0a36447828d09710e9e14c858d0f5217ac452438f85321e82191c2990f490c3e1ef8ab2810f021c035858f0b1a0c8c3ed87d50fa6069c20787cd061e10343eb4323810e16344df858d0b1e021c1918299071d0e7e1d38806871f1eb43d187a1015a133c52c87a508662afa191c323137d0cae20887a486470c8c14c879b081e1e82191c5e1127a0a643d14087906e021c4d741138e620b7c057c5e512f9021e057885700d61f742f3858f1082163442981a70b16103c043880e8187006c263846b08de114c22783c308f214642a08aaf12261552043c36909a229c41e3891f065611e41bd835111da021c01b40af80d61f742b2840d1092157c1ff873102a2103c500880e80d7069c13683110552006c08980c30b1e16342b2858b015e0dc4024839f07ca01ac4118705107e1ea4423833107b2247c44780c5007203241d58489071e0c8c3fd8273128200b41ac83370c0204fc0988a1b08fe005433086c10b1213bc2d989f1121e1a9c53685ff073626ac35185148757163c2c6883f07b215841d5884c80d7133c2c58a5f073e02bc061858f0ac220ec1ec806b108a0eae26288e080d71594035801b08f6044c1cf858b0b1e030c41d83d90f4a206c3f686fd015e0dc433086c1121e1a9c282839b131e1264180802b06b20eac30784ef0a161db40b98017001a099c06480130b12108c1fc43ab80360f642c584150cd22644395803d016a0cdc0cf8a6f00290e7e05780c3073e103c418439f815e163c1cf83a7881e20ba1cfc39f015e16342078834867b136c52c40af818616340578847101a162c55640af8186163c2c583ab015e0cf41d343b591f618042828902867b030c1d580af0622069c136858b054600ec40585e9114900ee26a8a0713fe0cf426a803a867b006c1b4891f09aa12dc48484b909f600e4241833d00160a161a883bf06e500ee00d8369131a27fc01d819f050a068414689d30c22114c232807b009a0dea057c7a51012211405788a48757044c061858f0aca09c430086610d82243c35387b10a1a0eac41d86fd0fda206c3d289fb0c1e1054217899107b220c21d5c58f0b160e7c1d3caad100d0e7e2f48389899e281a187c36914b9044e061858f0226215c4258275861e210a089c0c30b1e16341c487cb107e211c2ef8a070226136c42641138b1a163c3e5838f0186211c41f85df140e12f42b085650b1609d4328885f091e0cfc3fd8835081e044a1c7c0a1015a0c8a1c5c301143a00b41d188d3127e030408285ce87130c440d3826d05510e0e180802d13fe0da41a686ab123e11e4132848314610cae26883c706e50c3e2f488de856f103c40741138f962ab440640c38b1e16342c5845d082210340618165056e044c40242b78b1616342c7845d08221034061816502860c3c15b880d0f962042187c58b0b1a163c22e8411081a030c0b283d9065620fa15bc58f0b1a21641f583ed067e0d3405089b314da087c15b830f06571f2c421430f91a20da452d828b0ad50ade2b0856510aa213413a865110be124428285dd0b8d059642988410f562a9441b880f11a20da411e80390c9a2644211858907d603461f6802d1435030e20684110b1e157c06188270ff21c245528837101e03443538435085621644278a550f62197c30740c380361034208814308ba163c2c680c302ca10d42158437071e180433086c113620c744f389f113b629b411782ef05ee0adc3d8805d13c61b44029830f0fd61bec40b860e861f0c0405a80bb0d3e0ce42b542b78f4e213441e883310160da42b541658abe159450585be81871034208858f0b1a030c41f8835101a04761ec88588187006c244840d0822)) (q (ReplayFast.packedGroup 6 0x2304486805c807300e40b3405d906220e422187a1122620e42d188130fce1bdc43c805d00b6192c300888b0cc21b0448786a7028a13c422f85d280b7168c0a18a5704f218244c280ab13ce08d4021865d0cbe198c449888b0d7a1a9c3da843514ce13c402d85d308c20202221c5a310261f9c37b89db0b4a197432f84431116191c35e85d5121e1a9c278839b14ae19ca486c8c112121034425890d0f4a0634300866112a6279c30549538c021b04353842f121e0e6c325888b05ea0bdc2d186fd103617fc4f4868b09e2174c2028366921b243437e87ed103625364a5818c90db10ec43647618446091c3b0494b8b46192c300888b0cc21b042ea831913e2279c48786a7026218341cd84f1085e1912460c9090b721f0c4188143151e2304418814309761c9c053894d05aa252a4a6c4bb0e4e029c2d881431556252e3b48767127b1d24495c29b0f41244e14d874891b308bc46c831487ab0f4c1ea80dc8f87103448485b91522103c40487c3150924363a6829b0f49182e14d874c846f182c11b49058cba222c48249099092240e206883691db105c2eb48e5834e0aa2039c353124601cc1f748e392de241a06fc0df04e1161e03085fa8767176c16242c387660ec42ec416182c20b4c2c3857f07b60f7419d82bd00d6073400540ef857a03bc161414f829e19723f7c4730982238209ec13d086e21b2250c3570941048e17387ee81df048c07748df8bba2262463c8c70bba25da466c7cb0f19231e17282e70ead08861b582208af709ac072857b0025230627e81b6917b0394083435b8bba0d6a45cc17111c90d6e26d835a90db21b4353402980520d822c8c22f02d908862c884c904411f8e261880e844311ec11084b90012057c3f143498692123a3c9c2f30f2506160c281750d5522de2d48820914b0d4c2728378912313ac448482184a62082450c851103e1c043f880850e59226e16a8756834b069418c489187920dea433c6650caa219a411c8d910f51c1642a87051045223629c85d890f320e43fa88238d8e28523fac6550cca204c37b87e710cd1c1632a86650e0a1fd4411886780c204be4f8812f148d218e23984c1141121861a984dd06e520b63be82229053258c50a4085827a285436386650109209623984c1091d051609989f10b461a9c2de843508561a8444f81451029021632a808482cf098c0b346cb91b20c6235fc33b0d95099e13386be8ad30f3c2b489dd080120865208910903b0b9c2ee87ee808f011c49d4819845e0c5c0d2c65d0cbe222c323890504e1059e0b381a48433149426e849a82cf0a3c0b382bc834b0a3c15e821903492056117831c900727bc0e147e5846a2612097c12f027617ea099c2f70265018603082708fa319c44f8886303551f1e56486710ba51eee36786cd0caa1a4453947b985e626944ea47b784a6266c3e386ce8f3f13143ccca110a1e15bc2b547838ee61d9e11788da8ea30b4c5364747922222bc4d5474184a60bcc4b5472594f21732383c91114d91afe1f080c9013e176c54d41b984ce0f8406481b9013d0dde24186be8043008401783768de702f418046e5816e02fc4e941f3807607ca0c1c35d0306127a36dc7730a5e147423c46d78a4e146423c466d8016004c00a866c8da3228423c46bf833e12e2359c58d0f511a3e2c787a28d07195c483467f816a2a82327ca2b0d3d1336266847b124216240cd864f1135020e083810b0236020c0ab42bf85ae0afa33bc3d91229193e1338a7c8c4f0d643fd40d187b2162406887fa8c23004c0058015002d183e00a818686b30d741ac85f786de004c00a83368b9311fc2c445a7869e11e22cec06b0d5515ae12682708acb025c06043af802a0eba2b0c2651545157e29583c10aa514de01c803d07f914ce40888b70ec514c60af81a286470c8c3eb4501901a102441f44fb89b21d0c25f875089b31314260880c89030314447443387b6272a066c0cd07ed0e2e1a98ab110b1014e280816a8037006c02941038036040a0e8c01b03a1058600d81608707006c53a435b80361722005c01b0015004e00d80128477006c11d401580360052182c01b06090bfe00d89128447006c359421580360bfa03dc01b00f5052600d81488373176c1fd406b81760d6c1f9402382ee06e4011801f803e0fca01dc03b0b1601ac3a9858d10a6163c42087ab04460a14407840f0076085442b806b0ea61eac14b87dd0b161634429858f1082088c14287090ff2209c2af8565106e2a943db82730c9618041c186570cc21b0453689b105e21a9c48782f3027e0e6c15582ad062e13d420d8203113d0e0e3d5826310ae1634429819b0b1e21042c5864b0c02222c360890f0a0a0fac232830b109e0d84467839d09a61dcc0cc82410d56155c064853907f60a3c22082ef0bb1088e01d88490f56163c420858d10a601ac3a9858b081a088c41b430b88f60d642c485b30b6a11e2111c8490822203c26c828c842b085401d858b00d61d4c2c688530b1e21043d58223056e0a160cd84d913fe0da448f84b90902120c23c82850d55088e10a803b135d085601d858f108220dc27d87c10b1616342dc838306e22a943d5885300d61d4c136855f0aca0a5c3ee85e3086609cc536864b05e6195c15581bb042a16044ec83fe842b178c4be843309a611941f5830103360e2c06480b507f6) (q (ReplayFast.packedGroup 6 0x223c5168287019211041cf871502061fec35b833f134e1b321cfc3d901e60c0423280c08713168c31086a7067e1b1c1f7860713250d16204878680670e2401d8051107200cc49e42018a1a102a019c03b00a21e8401d831100ba014441985e9100a131402487e710261bdc2ca8201106a133c0018033008e1f42019c3410b461e7c3b487e7102600ec188805d08ba00cc27783cd0cea29b420d8740806700ec188805d08ba204c3f384c50682102c2d1879f0ed200cc36187bb0a0a141c33a8415082e1b4c4c385d280671c9c3f388130dee117419f834500660e7c20a86d2873f19d421f84750be61a02019c3c30a5e277a001c4c507d22594353825504ae0d1436380030cca18e431889f10065080601d8051100a20cc1a0831100ba17a426280490b461f9c40986f708ba128c23983310566141c2b88409073e1064205820088331f9c40986f70fea123420c80470d9e03142b142018cea105c1008a570be6194442f8aa68403204c37b803b0622017437a812b121211bc23582010796114c45446f592761f940d245f38076295c37a8a408ae313142d183e912ca1a9c12a8257068a1aec36385f30bea222c332853d13ce08b45244419809204dc053848d0ae22502205c5710ad60fa428384190ce90d0626283410a1a1b0a1c4c38913521e143bf840b0f1126a64ca8295010d268628789f88d2b143c34a43898bd226842c689a503e60e243c649a58bd20a5435983890d1d2686028899f8f0a265614a87a0931f11f455d498d8bc627622dfc5e307fe171c1ed8a7889e315e447040618b4600ec43386c70d9e243c2df86690baa0e6c278867300c21804330887b0d410c2e18583308c9300bc19b4047898a0bd417b8867086210f436387b10c9219a4023889e930f0f0c4fe497f88f225e62d685c692d716ac41048f18bbe23c24abc57f0b6616d447fc35907d523f62da801491e315cc2ba89d8900708bc11a880291b320841e788e08fa3168c01d88670d8e1b3c48786690baa14343d887d091a716cc16248998bd21cea09dca4b11e1011e09d8046871714141c545738bd2226201cc2d30afe00e40b0448d898a168c01d88670d2e1b1c2b9848d154e19a43d8850d13ad22e61ec88e08efb22d42f18a790efa171a299c5950a6518961cd86248c431304239848f0c4216fa45bc4c113291666448817e822316640cd828e818f044404980c68f071e3c3c187528fd304ac3f448b1801600544e948ab82fe230a44dc2d705aa1c4a146c599051915a601d88b681a3166c06844a785ae129a2b1c5630ad1208601d882086430c8441c44cd8b321332142c5990509224616988bc8d5f178c4be46a384c623f2027c04f112116ee16688b88af70b4c2bd42bf8b620afa1c5c4e1071507d623f81f487c3166c1f043778b320dda1d2c5250d5d00a61d280288a6b0b4444d45338b32214a21cc65500c10fe603186aa87c7279c4db86a687ab10e428685ba836706cc2ae43af89d2177c1e388ab155a0dcc2ba88d306c50d1e14f844280a3014427481b914b2014414d890c847f0a7c3bb422d82620f8a028c0510372254c4e641b78b620fe2028c1b912a606e447f83e5047e09b4028840f037223fc11f85df0a6606dc1168721068e1d8c17383ae868f202c0c6864b0cae16ac179825305560ab43778801015a23640de8131027e0b0431183d5104211cc3e5880c845b23fc11f840f1016063432586570a6606dc2d582f304a60aac156865110be1bbc40080ad0b7204dc06b8535116208b411a85ff0d461f2c40684fb08e60c7c24784f5068d14ce20781b911fe177c2dc85b109761c8409b85350a660b543b14535847e02b43b343af8b7214cc3b185ad0b5e14d4009800b075d225644e877e8a6b14d42e7435b8a6a265a110c8950f25085e095893a80a3177c1ad84db0a4a0cf4496836b093612640178051070e0f0c10b89490aba08840f68377030d23fe0dc8953138e06e44ab896b11fe165455689cc92ef0e1c10b496f8cca1b7a4b5c95712d606e4136831105461654556496b92ae06e420788010fc21bbc464880b067a26a2464c18d0c02252c33086c105ea0bdc46489e70f6210e44db444b8d761b1c44586650d6e279c4f8844b0bf525962d183e90b7e15bc3608693091d255e0dc823f12a7289c52e4913898211cc4d3865e8dbf0c640958a02820717a417782f3036e0b4c3528102847f1b7c11f490d880a1e8a36fc295081e1dfa081c6df12ba0b4c34483c300ce119c23784530292071c08149098262278247bc78b052a1e9a46bc0ad085e2592464c5a3149a16fa2bdc57b0b66004a436c13710d923062f188c082ff05fc0b886aa915713ac45548c18a4a24b446b46178b46185c35e890703ba16f21f1c13f0c19027e0ba88f6810703940418a99013e019c2bf83e30af5224e14d873690f30a4c3a948318ee620c439840c78062031a0dcc31107ca06e20fbc1810a5221dc2ab81f7038e23221f0c3e101920fea418c01b12a9077e0dd81de837310340dc89af052a1e923adc2950e711c9626084928cc72aac3ac46098b9616c43ad41bf837e1dca253c5b1061e1c92230c22f1251110e14d8776837301740abc40d0f11009e2cd81b88043009c010810b021a0f2408c815680bb01743eb840d0fa5082e10584a6828b0a6c39e40818fba0a6c3ca405d9212) (ReplayFast.packedGroup 6 0xcc4264847b0546097c2c485b30b6a0d641f782810939092e2ca8263039e0f6412584c908f60a542c485b30b6a0d6446e83ef093a149c294802b0c1d092e2ca83d90a6e098c1988301111e264404b85b50ff611942c4847f066d073e1438809050e101c40341b18b6a1622080c65d0cbe222c32386bd0baa295c29d87b481d3226407440f584d609a419c40e98006040c195829b066a03a45368793068e094c14d803b0f3a1e5c05185e90ae60c6418b8577025603d423587590882185c36686b681d30a6c02b86cb0e2e0a6c01d86e30bd215cc2bb857912ee08fc0d885050a32243c4cb86bb14c62aca02bc4e305360bbc37185e90ae615dc2bc80f500ae08fc1f683eb0362040428c81cf06b2151c074824b00f5015e38b8137014e015a07ac17910e9015e38b86e10f2e1e74177826d06221d6417686ed01aa0ea4119805701e90ea617a82f7130a10e4363890f14ce19a4289889e868f04dc05389b28147094c179803b0b46197432f86571116191c35e82ad0d6e21bc48788cb022a1074051862480c30184151433d87b2247c3878626866b0d1c195c1030006093418882a31132136c2b985770af221dc51f87390eb208bc3cd87a90e2e0124261813712750936030800282070c44081824d04eb00ec02e424d8206085e4cf8087081a2622081c10300050806204882e83ff00ec0b0c051125504ce52b8908821f199432a89e714ae2612081c061067a030e34780510f4101862ca8572808f1e140f980508007000c40880470822212a023c40904e900ce23988d8805f0bbc179816114d9000e00187a70752000c405802f08222112017c1030066030c001881f0fe21c042c983d90a6e00bc030872d047e0fb43fd846501420d84411876f003629b44d985e90256260a017c2f314da226417a82ef1016012440f87f10e02164c1ec8537109a0cc4261888f145a07fc0628441045e0c4c37a876f14ae0584329872d0c3e029c06940038066030c0018a5b06561e6a001c0330186040c00180470066040c0618003005d011e14d860b08221d0a018c8cf04661b1c08785fa805f12341ec820108e612fc47040038b46000c017803110021f843778217101100c6001802f03f20cc4365859107b2168c01d84110e5600c42678a6d12220c0432580b9111625644f540318eda1cac00d80b907d900be1ec802f11321364361880c805f0f642d1803b098a00bc4e787bb067e1fea017c4c5049a0d0422e86cb0b4600ec1f28133081629b4129896b07d215ac23a848b0cea1eec47640038b260f6429b85a300760bcc17b82f514da00c40fc83310946000c40087e10dde202452a80850cbe016c4f3845a8007000c208881a80070f64262824d00920bbc01784110dfa011c001402f80921044017403185e629b401888990ae100c617785a300761e7c262824d0062273c3b286cf02c219542a68722849b0cd44704031898a01241a08133026e029c13c8653049a187c28380d300621402099c4c50b461e7c44c87410d861cba061c13301861e9c1d4c29b0e9d030e09981030066030c1d482870f350ae63f582b887531e6c39c88990bd213a43d4859f08e612fc27842b98b461bec41d821794aa197c4ed40c38266123420480c2840322641dd41d585ea0bdc2d1803b130a01b452b86a90c96180444586c1121e1ec4286844d1216174a022c90f03aa15aa020c4bf08e61a5417a82f70b4601040228237130a023c52b85f304020932099c133073d074e01d81d2826704cc4058409107907fe49d81af121218cc3238a5682c3058431c41338206168c01d8419050e20043f086ef100e202452a8445010a197c2d289e713e204cc36940b9816a02ec00b402f84c613142d1879f034e09b437f876d0e562574169801b0d4a1844033852f03fe062c01780b9075215fc1e2822283ff14bc03382d30ec207fc31b82b9044e085c08440b9831600bc05c46f185ea0bdc01d88170fd61bec369c05b08b721c45304419820616542d1803307ca117422d86f110021f8444c85e909b220343cc847305661d8c28685710d961c84205856911c229b42bf83db05a610622b8c80d0566141c28685a309b21e643b186ef0fc220040d382ef05e629b4280872100721d02280c08f10ce08d436386691479116e01981030a02226420486cb098a168c3cf834108ba0f9440b87eb0df61dac394883f0ae2102c2f48473056615a4470850714da15fc1ed867505a61a8c20b845b14460692365c137014e1b2a280c59505e629b444c82ef098a168c3cf81a70a021024369474187da238423280b508e619f400d87708da71dac394883f00721b0e23988e08a03140420488170fd61bec02385708207040c3d6810313911a06117893a8207040c47b4639803608fa318c465151518861d1856382e207240fe44ef803616541ec8537047d106635181950446116c0a48864847f0fb41f58465016a0cda081c419020608fc39c448d85361d0a20cc103052a224a081c895020600cc20c848d14b60cae513832a891b1ea444c82868833040c20c443f87b214dc1f687fb08ca02d419b83611436006c3bc4419852a1e3444c83cd88221e22081c03309460cc40818a5b073f1e6c1a2c4090f45040e01984a30662040c0fc898b050f1044204883a8207165425183310b1a13042d188b708e60a543bf8757068a))))) (q (q (q (ReplayFast.packedGroup 6 0x8e188816b004605bc3bf803b00a206ec402416f82d6008c0b78311037717742d883d902e6164c2cf82a304c607e444484ab066105ce2ef83fe82df16c4188816f0076017402885df097618a43a48727097a012409b868103761da20b7c5b102de05ca0cdc5c707fe14ac28d843282d716c4179816b033606ec3b1419b8822066a0ddc2d51555066e204876b10760b542ef860882e71d5c29a8aaa82d70e7c0ed802305de16540b587430efe08bc0b9808f0e4105be0b78143032d05ae011840902d5065e39b878b098a0124340417384c616c416b82bf0b9a0af453f84f914520a3a0b7c7370f161e2426280490bbe1a0425d81370e2905ae41e874b0f0e1314024822f011e1a0439481430976177c41d4023852a0b442ee82208007000c01187aa80cb168c4348319062e04c409f822b058217fc343830906ce239a011c0030046203c385806503360cac1fa81730f1e05bc3b98179081e20dc55283410e6209345368253047e0fb40cb826508fe02840b5827303761a0c325416f8006215c0b9878f00460cac2cd83f50336019440784df081e20dc55283410e622a4c2b0816f061629b20b7c4df00760fd438588270e12028c12982f113b60c6418b813f0456185c16086cd047e1a1c35b816f06ce263c20a86268683000c42b81730f1e008c195859b03360d1c09e8a6d1092098c0744313817e02dc355422d8a7a08da0cdc0230006203c1798a6d04c60cac2cd840f061620da0b9c29300cb008c00188570b461c2c41387090ff21d4c1268a6d05e6066c195859b07b20c4c3b983410e6201943c7803b0146094c4d889f1045a2424294823f0c76295c0ac81730c9624e432b888b10a6241c2ea853b03850d06001885705e6203c0248827126e1984051861d0f1e04dc1ec802307da028406980c5111e27cc198431383360cac0018857049a29b43a98313104e26ac051878f0de61cc2189c00310ae093453688270ea626ac051878f0cc2187432f86bd03360cac2cd880f009204dc1ec80230006215c385890f0a0a0fb431880a102ea034c49c80c50662223a032c25d00c9095e00d82d3021a22441fc40ab90f6253c40c88230cbe095412b844901561af42fe8309121d0c2e07484d68613144c2858678849b066c001880f09ae000c01182630656166c07441f58b661c3a074c3d90ff60c2c074407780ee0b3405f80b712be1aac0fa88fd12cd066e0018199901e05de207883682db0a9c45e81848097012c1e240238006203c01184d68097006c033806b0751008e00187ab00061fe4384882710ae213c0118a6d0096069c0b682930f1d05b617985a30076028c129803113620bc418b813f046e081c10188e30ba9012e0118a6d08ba000c42b880f0ea605b402587aa82db213c26282f30b46209c38487f90f1e028c129840f06820d1c488840b05e227c418b856b0c962084283865708ee200c155404b8006008c53682f3109e215c2c88773101e0124385825d009620dc0b683190cc21874081859b07b21fec23283ed0c620d840508385070e034c2db80c50b12223c241833082db04ac09b873105c2294c05e817f021a0f74126404b80060ada011c0030f560c4c001884f10ae203c41387090ff20a4c3c7832b0b36008c36587310096214c2078837006210fc3b94031919e05b4363822b00621994098831880971b2c39883f50e1611cc25f86950ee6006c2078837154a08fa020c91d0095008e001884f06260cac149878f04c6215c40788270e121fe4177833d0ee60104429819b0222066406486ab02ee008c39882d30611008e3fc8709104e0cf43b9840f106e023c11384d30045010600187f90e12209c42b884f06260a4c3c7833d0ee60bbc195859b07ea069c22e880f09460cc42078837154a0ff406280c900821cc400d859d0789010605381370082186a184ca6b0789012e00d82d304821c2c1dd83c506120c1c03d83cb00be012c1d88108878b0b4c131895d0d4a11e21ddc01b05a6019c535810902ee0ec607286aa87531aac05a8a98867b0bd417b88cf0d8e00c4332865502660c72189c00312e60cac1fa80030ea6213c42b880f0e160c4c2c88773067a1e3c20786cb106e2a9431c8730867b000c3a9884f10ae0c4c2c8877304c60cac1fa880f0e16103c41b8aa504960b3418c865f0d7a243c28287fb0c6200a42b1431380060c44154826306560fd4001880f0ea6012442784c510ae1c2c2078837154a0c4c3408773059a1fec3188465005218841b040f581ea25743b9433593e204ca199c1490b310c4e02483130496233c3df892881eb1dcc398883101e90cae00182ed8206203a126c02907e1092e3b9812b026e1cc4418859914a5040e204884081eb0b4c35284791186019c54c817e8007000c07a884b0822204207ac003049a1eb2074c9570679000e001810301d2092c07a8a6d05e60a6c14f87a513b61ddc3ce80a281eb138c14d81cf07b2164c52d833108f624844ab80f50b110a1e2938498849703a40818003049629b41438ac30f490a1e1798595039e0f6429b8287066211ec14a832b00760d1c17689db0b4a0ec405142ed8e9a1d1c176432b879a1dfa051c34704a600ec2d1865d0666028a176c72b0eda21d40b9823e850f16541ec8537111e28b44c880c908461fec232833714361722125c3110496073c1ec859314b6) (ReplayFast.packedGroup 6 0x1d3441d86fd0fda206c42280eb01561b2c3b6872b05a629b4129891101460fa4325860113ce27c417886570d820ab448787b1083614344f440eb90361fb437e82f3067a043c536876d0d8e0b4c48787b101d61caa014ca210622055c0e7878b0e6e0a8c0198789080e1e1c36e87810006139c146878d0b1a00a40ecc9db0b4a197c35e845f0d4d00a626084730b1a168c4d084070286000c1b882f305ee0bd45368029142a10dc35d86c70d821b1434c86650d261a344f386150bfe174433d8463075a14341ca41cf80660a540e7815707b209fc1f641cf8e721e943d381cf14da056c3d141cf859a06ce2d189a10eb1055e019831104ea00cc10b40e982ae1e12019c0030066177c07484e1078e254c29281b3118103a600180330bbe22b40b084ed0c52167c1b6857901d20fb40e781051405073e0018311009f0f1c02788d481d3177c45684ed0c520db41d740578d2e029c3d94033806628940b040338066000c0b48161053603a40b786c70cca1b7c3c9889900ad00ce0b0829b0f5a000c0b0829b01d200ec2d1803314da1e4c0e089cf12de1b3a0e0c00301461b7a019c1c101d2000c0b0829b0f4e00cc467896f0d8d07060018161053603a418887a70f3a1b843cb833d078e17a45138759009e0b4c46a40338eb20b4c019419b8e2e0b4c3ac417d94ae112a0b7c38b121d05ae48787b101d505a6074803b00a224ac0b0c953000503ae286850081d3008c001844312a5008e011800281a30d2c247402980521c54169875680530b3c166871280470a7c4a94003804603443c7802914da0bcc00188491302276a001c023000603a43574029800603a401185b10052093c3b94029804603443c781db000600a4074816101d621240a187ab029e0bbc0d286cb0882129c398414f87b2098c2cd88890b620af40b484ff145201e414740eb8b620f6418085cd07d611941d18a1d0a3e113c075830f018103a6011880f09ae000c0748161032e2632074c02301a21e3c0748a6d0076053c42740e98006008c068878f05ae1cc4365802301d205bc0b5800305aa16c4014816107b20bbc3d5859b04c61334444870f066211fc26f8525033603240be86aa8337098c2cd828f080228a41d940e982de008c00182d7005205841ec80d106021194060826b01d205ce2cd87aa82df008c00185b102c2203c2df84d682d7008c068878f00060b5c39880a7026e0b543c140d18046203c26b800300461abc011800300520fd4385816b02de20dc5528631032e11fc06887aa82df008c15b416b8046000c17287310f8a00a418889370cba222c0b083d9143a0fac1ce83a30bc6260c46a8467011a1104446855882c3008c0cc415b85e609920a7c2530b560bcc011880f104e1c2400183470e620b9c3b984fd122204c409f864b0ca2180432b888b10be198415585d5062e07040de81dd00da07ac47a402985da008e001802902b6008c14d816f14b500ce3658716804700a40118003006605ac0b0814e82d700cc4788002806700cc0148023000605ac0b9814f94da0a6c2d587a5029e276a0b9c5dd053612ec3bb87a30f4a09bc38b416b82b600a400185df09d2167c2bc857502e5056e014816b00670a7c014c0290066164c46f8002805300cc001831102b600a40cd87370076076402e419b82b61d6a014c3110bbe1d6c39b803b00a200a43a4415b8066000c188815b0336073c0ecc7cb05460cc40fc41cf8336056c18881cf081e06ee3c2803b0655066e001803303361f2c14a81ba83372274207899482b7000c2ee8033062218a43e584bd033607fc028815b00530884014415b8046000c0e7804903b229b42d588330f0a1bdc40988351222094c239831f12d6192c32886570c06217c48382ad035a123c27a8095083e056c19741ff8076163446641d9809216e42d884bb03b200ec02888330e4e04dc115876905aa0c820ecc40f0f09073e3bf8805007601420cdc003006617744d2819b040100a61ec8301143a0ffc23283eb070e24fc1d18029073a173c08280c111aa0ba40088a7b00e202340ec419b87b20c0450e83eb04fe225a019c003006623c40e741978afe16b42d788fe8067008c00181ff14da16ac12681f300a2065c3bf880b100e20143db88091132203427d8032832f09340f98051032e1d2c3a482bf0bba066c2d685af0616272a0cbc24d0582065c0a189990f1220743a3876c832f13f43c387890f72065c18d432b80ba1e12185c3c3148a24fa160c24d03e601442d581ff05822264204830a8637231c38a430b907a1e1c41f84c500650b062dc87850fd213f2126c24d11390afe3a682658286266c4a186ce849b0a541a2422b845e0c6c494420180a226520ffc2010bba12ec12681ff040208842ee84bb133216c41158265033509be22280a713aa241413742658bba12ec2d885cb00920c6433086cb0c6a1cb4230889a845716c411585ca849b1dfc36587208457065c29a42218b62177c25d85c702e60f741ed852b0a360dbc1c1800b002a1afa100c5b105a228dc14a87a70e721e6c3d284c50092050c340866283ff07fc0f98051040220120ffc295018506ee1988a5a8047000c1798a6d004605862d885dd13b1008e011829f02c2164c0b5829b11de05be3e5833082d707fc2214161804605842ee81cf0b6205cc2bc84e90b3d058614f81f302c1)) (q (ReplayFast.packedGroup 6 0x5c01788a506a613b40da886b10b100be04280ab06da1e9c01780b900061eb437187770f3a1b843cb86cb00622ab438b87590af2070411f801b14d900be05c8003002e0c443d686e30eee1e743708797067a17a43ac802f009d02e614f80168157030c042c29b002d014623f86e4802f005c01480478006177402d85750b9500e62bf85ad0b5e008e23283eb069a17da00bc0230006005c01c87910076014441c83110546040442a83d90eaa1fbc08e88508073287c011c003002e0c440b0802300720a8c08083110046000c00b816100720a8c1ec8029008e19dc07d811d010a1d1436a873f0e9a1cdc3a7803b0156276c01885a501461cd42208a6d00360f8432d40ab8e7e1b543a282ef05e60cf4536873504c6257c35289ca810b0f642d180850156276c32e865f1116191c34886bd05860c043fd80a1067e02e438087f10f16213452b803b0f6a14ec2ea40b984f220943c640ab8f12211c3f78844810b0f6400180fb0cee164c29b85a300520bbc1798a6d04c61a9405580850cda16cc5158589090a274a042c2630d4a0f644d08085098211cc47084ef0ead02ae17786fd0fda206c3c488450c220cf44af876c808f008c0b080ab008e1d340ec873680ff01fc07c40ab82c2008c0018017023a00e2023c16113320c44011801700720a8c1ec80c5008e07fc38a404780720f642c98029015604f417782f314da098c02383650171031642288a10f1502e60558a15086e1aec36386990cca299405c87050f1902e62c684c108e612a40c781a9051e03141c440ab8f121fbc423404784c60f6451689910bb625a201cc3110376014401d80e88047000c00b82950046296c0238038810b1dc400d857b0cf901ce3ac801b0af61a7a023c353060202fc05b828111460ce201cc003002e058414a802314b60da41ec85930052011c01c8738808f005c379802280731c5c3d38039027a1e9201cc2ef0f261e9412f81b30c32259c2c482bd039a121a011c1611351005e0b080170156212a00bc3110006008c0b08047002e13841a9801f06be0db449a892311ba0a8c2a485290a9e27b4071401780460c441518161007205840118047002e128c0f98051025201cc4228407107901ce04280b90d961bf43f6881b00e6243c3d886a70a1a19d420b86b7034a1b3c332865506690216179808514da101c04286fd0fda206c37f81d5067a01f411a813f0eda236c04780a1105a1caa00bc161002e00e60e7874c802f1654011800302c2011c0f980510052139c0948017108a20f438181431142056c0e98a6d05de033c1f6823f0142006c3b3876e802f00e42c886cb002e02e60e988170571005e1b6800306221fb440d86ff108e1db439582b3098211cc282850d081615a44708a6d0afe0f7400d87610172008400b403985e629b404284070071033e2bf83dd02ce1a8c067403985de1bf43f6881b108e01cc19e82b3098211cc3d8876d0a1a140447080390e5502162d188170fd61bec41d808514aa077437841298f0e101c3c4408b89c2007e1a9837906e6022c00f80368047008c14a803c80bb160c241863080670b5c060801104d6026404b858907f6121c1c884ff08ae04a41624029800600cc2c98028806700cc01e80030b2a00a6014805b89ce17742cf4047862207cc02e8046805300a451280030052055c02d811d00660a6c14f87a502861ddc3d3879d027629b405189b082771e5c370879d02761b2c018819a82771e5c370879d067a1d6416980eb0e2d016e014829b006600f63d284070f4500a60198003005200f4425805b023a000c1a984e11086056c53687ad0b2a098c49a81f906da11ec46e834f074a087c442405b806620e4028803b00b61eb201ec0030052055c08e81570052000c01e816f0d8e195409d40738076168c35d888b139e1b1c32a874d10761bf43f6810f02f900f600181570052138410b8777044207e401e836d04fe01ca110c8f304fa2aa210bc35309c2165414a893503f20db423d88dd069e1464344820187b621620fcc35310c20de41e4854f006e28ec50b40878622021c4ca81ba810f0144043803b00b70a5407440298066000c1b88157005200ec02d882b0ffa1c3442588510eaa050c27384fd0f5a29b405583f507b20a3442a8473098207e43ba82d30e661b2c433808f05ee0bd434b869d046a18344d1848f0c2a190c1cb853b0a2d07e63b3881501420fbc19f89128157101c421405b805209b4001803302ae0c4402d80ab0546040626a828c815700cc0ab802900b60f9405581010e8a1b5439f874f03f2276c365803101461c443a8873483f31cfc36a874505e60cf4536873505a6076607587108203050c1ec85a30076076438087f1103e228442681f90202276a0fcc2f314da0b4c3b787c10ecd07660a185a30076268427e8a6d01d608040fc81d884031d94169872283f30bd417b85a3134203ac0fc81ff05a61b6452a810f0cbe1b1c4f38a6083ff1fbc39740eb942a029c4b140ab8b461d343f6881b108a211c07584730566130445b86cb0a1a1db4395840b05a615a4536405b8156016c0e7c4070e95016e05581430076073c38087f1103e20f4450808502b6074c53682d30ede016c4578814839f050c2d189a109fa29b420381ce83f31c74169875e83bb197c37341cf902e1fac37d876b010a0b4c39440ab8b46) (q (ReplayFast.packedGroup 6 0x127450c85770afa0142004c0170f5600bc00b87f90e12209c427885700121e3c00c87730076000c01486cb0e620f1c0188a6d122213f4325812b1116096c23440318e16012c00d83070cfe052412b402f802e1fe43848827109e215c004878f00321dcc01482ef05e60bdc17a8a6d00961cc4017808f002e1d4c3fc8709104e00643b987310482000c27583c7014e29b4131803b0b460c4411b807d0f661b1c367890f0a0a155c29c85d3088211a40aa811b023201d40888547039a234a017c0170f1e213c41387090ff2043c363816a80330cf40184009802e1eac00b884f10f2097400b803d0ee600a401780090e6228fc43e83dd02fd002600b8857005200f43b98065001229b4001845d07ca168c41387090ff20dc43f9865d0cbe195c44586bd00d21a9c33487b1087a19cc33380190b1a14f404286b7046a242c20940198ff2209c33985390e161c24429867113da082431882af05560f7419d80d904b20062017c01710ae00a401e877300ca0024536800307ca168c41387090ff20dc41708731026e1fcc32e865f0cc2222c34886bd0c3a1a9c33487b1087a19cc33c866b00d200bc10389f7046a163423984c10bfe034408b803f014a034a017c003002e215c2d1802907ca00f43b98065001229b417087310fe6197444580690a72197c35e890f0a0a0f1c385802f0aae07940f786f9010a214c02e89ed0c6215fc1ed850308f1021600b88570fe6197c35e86a7087a1fe441387b10cd219cc33586610c6a1a4401483e500060dc423984c113a20342034c5d50bb2162c2c6858f0fee11044298aa512b500be00b88570fe6197c35e86a7087a1fe441387b10cd219cc33586610c6a1a4401483e500060dc425e84d113a2214c23980d0801300a400b803d0ee6019412e885700060c44166802f04960a4c07983190cbe1af448783c70a0a016c2dd800902e2072412381fd006e2354034855106f9019612e8003002e0bbc1798a6d059a257c02d89670afe16d41f5834d08f1016e38586310af215fc1ee86e51155015616689670b7616d42978478807b005c3d58035802e215c01a859110f100d600b8857119e1b1c33280290b460bcc5368879045e109c18e8055025604dc39880bd059e0432014c017106e26bc00b8857005220dc3d58035002e209c38487f9010a29b402d878f007602b403289b5014621bc1298131027e0c5c325894b0079016e00b803510da1cc400184dd04ba016c3b98a0503020b844aa828280b7005c43c8035002e000c26e887b0cba197c44586bd121e141402d808713fe0f8442984410b1a1ada043c09f030a12843554085802e00d443687310e16000c042878f010e1d4c032877302f214a4498876080cb293c00b87f90e12209c2d184050076235c03240878076005c41387090ff22532042c017006a21b4398800309ba168c3858311010a00bc14982cf060e1d4c0a4887b0cbe1af44878505013e25540b64035802e168c00182ef05e629b43d580850f1e021c3a980ab0e6202e43b98179048214a401a82d3125d02e605680b9027e08cc46d40b985ea0bdc2d18017104e1c243fc85ff11ae0634184891a8157168c526887e810f005c00185a305de0bcc53687ab010a0c44472408584c60f1c43c84dd0622069c0208731026e21fc3638665063a089c1178773059a07da020c2cf0d4a01044aa82a7030a28ac2be85b30b4d010626e847f02ea0d3c4c784788053005c41b89af002e213c41b885700521e3c3d58017080a21043fc88270e1200ec4648753015a27d400183c70b460a14429808510da1cc45278319062e0104098813f14da08b4364886e8083005c3b980410ea5021600b87f9104e1c2401d88c90ea602b44fa87730482000c27585a305de0bcc17b82f514da0214398803505a62574033852f03f6155c0e38546810b02b409b887f08761b1c33286550c560c7403f8586807b08dc32b8203120d00d600b82ef05e60f145364029802e20dc42b805b0f5600a400183f5002e20dc1e3884f00e6214c43c858d10da11cc22e80170b46209c38487f900060dc42c884c1005e29b401e865d0cbe1a6434886bd041a0d241ea86a70f6210bc33986590bea00d4121403d898211cc4f389f1062e0bc404286bb0f6200f2042c00306e2005c38488270bfe19bc01a868b0b1a168c32b86991116185425486b70a7606441b38803083a0aba014c00307ea005c41b83c7109e0bbc17982f514da1eac039885310f211cc2c680170f56168c413870900060dc426088b7005204dc43f80a908761aec36386990cca181c31589e7063a04bc07b8659018e00d406981a9095101ce1b489ff09a20ddc1b9837b0d560d441b1405b802e011e2028840807b168c00b88270e121fe41ea83e2805f1cc43b982e104ba1c2c0148831060e0ccc14140298e62097407a4017800600bc2c9805b005e00f41ec800300520d4c1f780a1002e0a6c14f87ad0eee258c0b740298006005c017803d0536011c52d83690d660f642c9829f0f5a1ddc3ce86e10f2e1e9c3d280290b4a00c436589db08821c5c05183fb0cee03ec53688870e3e01ca014c003002e00bc01e829b0f2e1b843ce829f0eee0f6401482ef0f26186419e875912ce03ac38b80fb0c9d011e001801709da2964017403d82d2021a017c085007a22640148047010a00f400180ab06da) (ReplayFast.packedGroup 6 0x2adc03586eb12ea1ae42d9851d03f6091c111407d8f2a0a543ca85e90ef62a1c546807d0eb9020605a83ec80fb09d420884070f9a1f54273829b051a1cf43ed811d135a1f6203bc2950f2901d61e4855a80e70bec15681150bad00c628788cf0d8e1b0432a8693006209c2034c01b009602ec34d405d8bbe09d2028c7dd00a21f64040805c80c3022c1af893480a30204140802b0912062c028818914f600663bd80c105ce0062028c2810ef601843ec802b010206240c58a7b00a2030400cc7df02b2076c39e80a10dd21f3c3e480f300361ebc437864b0c02195c44586c100321a9c3d886b10736019200cc03b0fae1f7444c89530fb613ec23988e1079e0062032c03b0b46094c02d8447085617e41c086790c4618fc0e185ff0562010c0a080dd0126250202dc2f9055608242ea40518b72014402d406181021f7402ec05d0f9a0a0420880610fad017602e885906a6160c1ed8ab1069e14644ba405d89b61f7202dc5cb0b9e16bc0e840558b2a1e52028ca8d0fb9012e05a804a809f0464078404b85a609ac041404186b20a1a01fc8cb10e221ba01ec473067e124201ac51b07ad00a60de8210803316a400c402786de004c45840218322057200cc253148221ba004c9cf0c8a1a143e34003802e1eac00b83110006002400c802106a6014442c83dd07b6147c24f8a35030a0aa2010c017005221240a180090032009c398803500421e3c27e8a6d0b62098c2e68a7907b62acc352844105de0692010c017004e1cc40148849001200640108a6d02b61bcc4204021817a008445a8a78806b005c424814300120b9416b85150f1d00a60048017004e1cc401486ae806315bc24840298006006400480170efa178c08288a6804f005c42780090b7204dc01480270f1e029c4d98a6d00620a240188017109e00a4013878f109204dc05389b314da006400481db0d960bbc0a78033880e2102018c017109e00a4013878f109204dc05389b314da00640048003080e098c2d883e510822a9401e859b07da119411e8032804f005c0048019000600c43b982e3004e093a018c017026e03cc0048019000600c41498753045e0c7432f8691006900f61f28841154a166c444403585261d4c4be8035004e173201ac70b0a0a29e42a483db0c620fac4f6833f0e4a214a018c25d002e2124004801907ca000c1b887c505a20c64536865d0b56056c4458841154a166c0b2858d0bae11041f083fb019603b41c9870b0ff618c41a683b70da100a60798017109e002400c870b00060c44013877d0bc61abc05085c70a0a29e429683db07d6119419f8a1b04fe1e3c17482790ca2217c248847108e614cc44440278afe24541db40218b620b442e64019802e1eac0018017106e006426e80090a4a00843988027037200ec2c687f70f1e214c04383690166099a013c5250bc624b41a783b71319008600b8837135e005c07980030032137400485250622178c1e386af125a157410c81ed00420ba42d8898c8043002400c8003002e14942f1892d043209f43574019802e1eac00b88370012000c01080190f1e1f0c2f183c7031a180433080290e62048c23784670ee604ac18a802714f2113c0234019802e20dc004800306220974014873105ca1abc0dc858d0fee214c26889ff06d20ddc4aa80188053005c41b89af002e20dc079800900060c441e38405108201cc2f1846708de23542278071011a29e42ac85c70b5a151a013c227045e157427587528043000c00b8009106e0bbc1798a6d00521e3c3e180ad04c6009c0108730805f0d941ba40278bc6009a010c021078e178c3c782630b620c440798137011e1e0c11384eb0aba29e428d8467009e2354227842508a20db410e80710d6900a600b883700121f1435789ae804f0b5c04e86a514f100862f181b680330a0c01086aa8013005c3d5801710ae006400488490052000c013878f0062074c0174031804e005c014800300320d4c17782f314da00d4398804b0ee600c43a984e5007d00c600b878f0052000c00c8353001221240a183e500621d9c552896c806b005c013878f0012215c07588488063005c00484071091009e01480030032005c42b80091092009c4ed865d1116086c017c11d1081009e00b80030e1600a412e8019005e1d4c1a988570012212418882ef05e629b403b8773045e299432f86bd09ba010439884370b86141404380b7142d006600b80091092050c01483e510ae209c38487f9109e009c3c7803b00321eac3b9803103a60c6409e85a510822a94051873108822a0453683fb0516012a018c0170ff21c244138857004e1e3c00c87730052002442487ab05de0bcc0758a6d00961cc2013c0170f56005c01a877304ba215c0048849005200c409e89db0e62197405e8a53111605fc10d8027108100c600b80350ee6097401488570012212417782f314da012c166873112be2854363866514ca089c02a805a8013005c004803d0f1d00260048017000600a442b83e50b46209c38487f900621aec363888b0cca19540348319062e081c09940518b062162004c0170052000c0048353104e1c243fc80310d8e1954087875309ca1534398803f87e6216433f8583117500f600b8009000600a41e38861023a21641b683dd030a248a018c029000600241a9801710ae243c282809110b100be1a984e502f6)))) (q (q (ReplayFast.packedGroup 6 0x6f406b4179835601c2098c13100e301c439841178276053c0b34111825e171a071c1c300f9031e1ec80c680e3000c038871a809725f401fc19b0bd6012c07182a100c200fa071c5eb009600fc14c80e311e615e40bc829d032e1fbc3d3403f85322b0c01f407185321c5a025c38f081a00fe08b81110096139c038803f06be167a0b2c1790335012e025819a817f02fc1f5404b85321e6c0b28299022e1e8c025840f071d05e6088817882cb0a64204879a80e3045c03841118542066a01fc117007d02fe2328361070a04f40b28a4302a102de05f80b70221059e0f2816680bb01740b341838306059a00dc01b02cd001e0ed80068217042c0b341fd8ffe059a0fdc93302cd06560ca816680bf017c0b341e783ce059a0f4c1e902cd07e6290816680c7018c0b341c98392059a0fbc2e702cd061e0ed818683e707ec0b3406780ce059a0ebc1db03ad07360ed82ea83570b6c0b34193853a066a021c043046100a634c81ab0452064c0e68028838f071c0b341f1828613742ae406d80da08e2011c3d9004507be2b683e7117d05760a1809902b907b6294816683cb0914163832c814b000c3ec4079814a160c03c80c683bb04ec0ae855d01de04fc07d4013922221c442d400b802a002c009833883b31eb400182990fbd07560cb878e8047050c0a9802283a709140b341d1858e059a0e7c2dd02cd0736107820a83970a6441b41c181b61eaa0acc09f02b1056e0ad817a837703ec196415987b205620dcc12f0b9502f605e80a50132023a0acc0b9018e0564326416782ce1d620acc12702b1059e3b9829902cd06de232856507d9014e24280530b1106d6090842881b71d4c00182970fb9035e06d80d7031100b6016810e820b0f7408241b3828605420d4c15d01dd0696044849a8343005c4ec414b8a1e011200ec01d04f104960a5814101dd036606c80db0249053e0a5814f00f5067e00187d282a705240a9417b82f6276201fc14306e60dec01f81f082c3050c04c811e82bb04ec0a7814b02b90036055800c80ef027c1ec816080bb148c1ad401782f6005c15a817b002e017403b805d053a05ea02ec17b00ba065e00b877b05321dda0bcc2990e7101760cf8525032e05ec02e85b10b7205e42e7419f82f6066e00b80188317000c3ee4125824a21720c4c125113d0606092838082ff04942fc406d824a01b20bec1250ce50166092805882f70edc0cb857d106e103c1a7880e815b02b441b4179864e25420b8c13d02a1001e0038011030d05be09785ce82db0a443d5405d8bc201720b5c29102d500ae01583f0818303cc060416b852a1f720b4c421077d059e001875c82cb04f40a9409d813a022447d416181720fda011c0230072146c2e3411f82a6054408f814f02bb01ec07d80b30ab5016e2d5805a80e716ac0394041870a01020adc5e50235056622e845682af117422c40ef88da03ba0aac46b01dd054e23380ee82a311bc077414f82a603ba0a5c14b01dd052622780ee828b0f2c0774143878e03ba0a0c45301dd04fe22880ee827b0f0c077413b8bde03ba09bc5e301dd04ce2f680ee82630544077412f8bce03ba047c09f0172023a094c50510b5049641380030f9e0a643ce412384a2094c2c485b514d9046e00180648233084c298411780062a1a077c0ef109104562f2894681df000c191401b8022072400d80ee800b00143244111800a0e32087c0051435042e002823a820b001419d4101800a0c1207dc00505fd03e6002821480f7001403d4025804a1c5a066c0cd07f900fe251803e80e31cec03840f591f201c2078c97100e103b646e807081d324e403840e3915a01c206ec9ff00e103464f68070819f27ac03840c791a201c2062c1a100e1030e2588070817b067c03840b986d201c2059c54500e102ae2a08070814b120c03840a3895a01c204fc59700e102762658070813313440384093896e01c2048c4b500e1023e25c8070811b12cc038408b895e01c2044c47b00e1021e251836c810b128c198400f898e01c2006c5190aa500160078005001a021437182990e150216001869a80ab026402a408385fa098c15e40818b620b2c2f085ca80fb094c158407190a6000c1d3406b89ba23ea034c5190a4e002a032c0190fb90156212812480a300ec129899c809f0dbc00a800b00260cdc19d83ea807f022403883c909ed006600c803f0f9a0154479403f807e0eaa025ca5b0e760cc201fc03f081e1f4a01fc03f0fb222643ed8473097e1e5414a877b081222e43ea403f80aa15ca00cc795150e2a3400c871b052a03ac3bd4019951a17a4543807d007e013c14a877b04ea012c3d782530076076c2d187cf0f920a6c1f48271086a10ac32586010cae222c360805b0032243c1e783d90d5a1f542798a0f0d4211cc33840198dd60fb402880bb047e006403587d8809f0a543bd827507ba020201fc07d052a1dec2f4827500962a1c5468069052a1dec3d7825301e6076c37487cf0f92013c0508051016a00fc139869b086a192c30081590cae222c360806b0fb21ec4032814480d711fc43a404f852a1dec3d78253009e019c440869b00d622d44ba406b8b46072c28e82710c960c041f6888b0faa1c644b0404f9102013a034c07d052a1dec2f482750096001c05d8063009f0fb4086810b07b6013a025c01b05a6012c034869b00c6) (ReplayFast.packedGroup 6 0x1434004405d83a20bf4131813b02ce045c095819501a615d44dd4057803a017414c805680bb215c0e7812f037d015e3d681cf0f561eb4099804b83f625ec02e401b8b66006a018c0b5014900b6519802d0ff5008609d8131036500760018065003a007e1488174803b00fc01085a3009e143c0ea801d0052000c03281c1006203ac00f86510c02180c42f86c10b8210c421e804d00b2057402489e50a1206b4494817d045218ba018c04f00ae218a010c03f011e075400e800300ca02bc2f28037059629b401081c0803b012c0ea80bb0172013c28780430052233c36386550c5a1ef452b80df0062052c488863d04aa007426285f106fe0e640f181e104520712025c03f03aa02ec05c80c3000601940ba840d02760f94027850f015a1944320807114da0bf407380810096089c045407180060194129804d00e1030e0ea80b901760f9402788630d2e1954056c0ad04f102ee01f800300ca044c0474087810e20da05cc165038102ae06582ba814b02ec355409b8532036a04bc61302f9023e0ec88568117077c15d405f81fe172a02ac05f0212015403b40818262039c196407581ee035415d4071809e203c0ae8343021901be0668070809f02944dc884e8097033409881ba806f179408c8099006e157c025803f011e25fa025c0370096073c16581190bca0e4402780fb00ea01ec0ba80c501a20c0c088404f8b5e008c01f806f024e0484027839307be0472037c06f07b60f7c09e406f823201bc076802280df115407a404f824e06d201bc5e5023202ac01b83c10a96050401f8478806f02ac02582d901ca046404c8023007e04fc29585c50102035c02788b512320f6c1aa80c114ee025c04d80c702ae01bc462803706f60a9404580c3051d020601f813f0a56020408c8099004604e405c811c828316bc2e3413f8bca046404c804b064a157209ec03f1082008c01f8403106d04e61b9836306f5047641b84031081012e2f2804a823300fc40784110045043e07285ce80eb026403a40818bca068200cc081003101c603881e70575043648084928213017c03840f381e60732038c10900e1041e083807081ff07dc03840fd828e01c202fc05f00e1018e0318070817702ec03840f1829a01c2073c2c900e1039616f8070816b02d4038406780ce01c2070c0e700e1037607f8070819b038403840cb81fa01c205ec0e500e102de09d81a8803709a400d400d801e0032046c47d011902ce01f86da814700fc36b408f807e29e2043c38f033d016601f880e808700fc38440418b36032c0a083fa805300fc3fc402184a600ec01f80230ff21c2405381390a9a192c32986510cae0084302860310be05ec42784c108e614241868511008600a428280590b8e10b42d080a30311002e1008353028613744308917001601042c1892680f31a940384077821a01c2015c13703a90046015803f109e130400187dd02ba0134008803f1205011e0998a06805700fc0088199007e004441b800300ca12f4023840d0276050c09280fb0aba054c36b4011805600fc00884c1109e01dc08e808710c101de01f80110982213c25e802b06a6245c1e0847907b601dc51c810e80ef0d4c48b83c108f2050c0ad885703aa0f6c1a980eb00e20fc4050867f04f211fc1da4011807e00ac00880030fba013609d8160803f15340ea4011803e00fc01584bd034e02dc1ed80ed017201dc03c80f1011e1154059807b07920dec02680bd002203740d140bd8172033405e86aa816f00fc05b802a81db00fc01940b782b200ca04fc1d501d601c43d5853f0027004c536401f807e02dc01f802b097a130442781a7003e05cc043408d83f2060a015c15d000612f40d3803f00ca1f8c0158137011a00fc1dc408d81da0d740d280890276024c2aa808d03a60dac0c3809f02be0242049c13b01da02cc055814f06b207740a2807b027e0552046c555012602342998118826f00fc001816d00c9043e18983f0805700fc3f1802b016f14cc3d5402b82ba00fc36b83db03da1f8c044800300ca04f401585890b6a29b405b816d0b4607541298a0b026d02de53685050b72125c1f880a1016e065a015c15d0fc6022425e81a70b02043c24e8163005609840c2402b87b600ac0c3410f82ba0d7408787aa832f1ac40ea4175807e1eaa0aec03f101e1314427413d800600fc03288570bca05ea05bc17504f602da09bc88301d100e613181b0804700fc0118837056e008c01f8837007216bc09b811b124a075409e8a6d1382192c0bd884f028605440ae847300a20f440a98840827b04dc01c811b059625ea088c1d7044900f605480a70f09008e011811b007216bc0dc82cb026e23a403881110a0a249401f817b109e07545368841014e21bc328885f0812203c0d98919007a057206bc03f017f069c0e04023826e00fc01c817b070a008c50e4039807e062c09b803f007212f453c80bf0492157409e83b7022102fe01f8a79007212f409b8753017e213c262880f02861574192816e817f04dc0d040a385f6035a01cc1370072146c4bc4039807e29e423c803f026e05bc16c81d5059629b454e8071014e00e441b803f026e05ec427825304ee192c20781ef02e2203c028847302b900e60b78137153a0b6401f817b129204f408880390afe05c405f81b70652223c2ae8559010a028a06bc2ab055a)) (q (ReplayFast.packedGroup 5 0x3a4000404d80d20002025c061000101160fa800080870d3c000403b89ba000201cc357000100d624a8000805f1264000402988fe0002012c47d00010076292800080370d4c000401989c20002004c3db0071000e000813b001e07b40e980930aa90006001811b0532007408d800103fa215a000c00302360a4400081d48007015c0ea800300021eb2001c11b003a073c00c4001800203ac0014001823600043fc82990f2d0006004800080331eac2f0804a801300740bc80af0bc20062000c02500020a6442b4001804a0024148800103aa2b1c5368029001300240434001809e00bc012829103aa00d4260804500860074012829103aa000c21a842b009e00d42c684730b4614142838001003629b2000c17d14ae192c4458657030218fc0bf800900060074129805b00a2000420383bc806b009401d8035004a0a440ea8ac714da00a600e8291000600a4282803f013e02ca014c01d00370bf414c802902f2006c0e9803103920aec06e81f2806b0094001803b0822101c22f829103aa000c0218059006a0a6404f8159108100ee00481ca806b00ec00184350856168c027850702fa1f1c3648a56805f026c012c01d02f20092014c17901fa03c408580f900f6071c05581f28003000404a80e28033017c2d78035021d002620680038012021c01f800300ca1eac01482fd003204c400e8179005e04ec196402f82f201bc08540298f56000c0328019026200740bc840f101e04ec0e98143065a03bc02a8100803701dc083806700c602f4070847900361aaa00cc03f003210ec0018065003a00a40e887ab01520bf401781d5027609e408b81670ca6071c095860500e900be001816a8033000c032801d005200bc14c80190f5900be0e888570f5604bc2d8802f05fa020c0a7832d03d205ba014c04f14da02e402e843b026e0754058870710e6192c32885050a0e1434207885f080a016400180650276010c014804f003a074c026814308e613042ac834900a214e41e9809680bb008c047402f8b620652004c11b0012008400e800902ea0a440ea80b9009e029c13c865110be192c34c813b03a6050c01d81a7009a06cc23984c11346123c282833f0ab20fcc29c8945005e129202bc1930f550026004801f03a9002600e800902f204c40ba813b03a60cb417e8101028a01540774009809e02e40ae80570b460c4400e802900860164053804904f2192c32986510c02195c445861f0c0a180c42f86c1035e06b40c7820502ea0174536840900da10f4218800908e607ac0c88aa70a0e03640c088eb00f90026129803b001101b6096806d026a01fa004c5a3009e159c3d8866900e6) (q (ReplayFast.packedGroup 4 0x12c48687a0800b215c0b685a30016002400281d5027620dc01e814304f21804360840511662104282812501f60162005c00b001300fc019885702da240c0028301014220a40ea4005807e0084206883702da0012003c577000d0016004885703aa0034014800f000a29b2007c9110c021b042d485bd0a0a0152002c00d00520014007804308f1003e012826305fa039c27c8054801b00c400d83f10b060f6c082804d00a9002605f82a4800f15f42c28025004d000e01f818b02da062c01b8007101e000c0bb400790ae07543d58003013220dc028818d0c021b04003856104c600e45368129005d001e003818b01321eac29980510276050c021800d08f205a405b40078006240a002c26305fa039c03c4003807e000c01b818a80071eac299802b10ae07040c58003000e001400880510276003c005805b101e0f6c024812304e2194430181ad031e02442a5811e800b07040d3818b04da0144007805d000a013a003c53300a2001c282890f0d8e19544888a6d0012016a001c8570056062c3d580030a66014400385050db60024009400780ae0ee2002c02f019e001c0024001811a0002005c00b00010176049800080b7028c000405983e2000202bc09d0001005e00b8000801b0034000405580d60002028c0890001003e0078000809f) (ReplayFast.packedGroup 3 0x46c00f803f000e00040118856800300143d581990006075400580a7000a203c06d8049010a000409582790ca6102430f884101a6166c24040018016001c09d85b9000a203c0818003000e0014042859b07b20e8444781710082052406480fb08f2000400480f305160cb2000c00101820c02005c005000e0664002880f0206000c098813b000a02142cd83d90ff60c041d0802d02a205c402080310292051403d80fb033a005402d80530a8600d42aa400984c60112003c3b9000b00fc00380230009001e481801b000a00ec00b85e5003a04540178141000d00160048005003204cc02382a10532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h44 h56 h58 h60 h63 h64 h92 h110 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1129,Z2222,Z3333⟩,⟨Z360,(R u92 Z1328 92),(R u121 Z2525 121),Z3745⟩,⟨Z684,Z1582,(R u101 Z2746 101),Z3927⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1174 71),(R u101 Z2313 101),Z3439⟩,⟨Z440,(R u92 Z1438 92),(R Z2593 u122 122),Z3816⟩,⟨(R u71 Z742 71),(R u92 Z1638 92),Z2786,Z3968⟩,⟨Z961,(R u101 Z1935 101),Z3105,(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4144 u60 60),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1221 120),Z2382,Z3531⟩,⟨(R Z487 u76 76),Z1497,Z2651,Z3876⟩,⟨(R u12 Z776 12),Z1724,(R u120 Z2833 120),Z3986⟩,⟨Z1032,(R u120 Z2049 120),(R (R Z3183 u30 30) u58 58),Z4059⟩⟩,⟨⟨Z288,(R u121 Z1271 121),Z2437,Z3616⟩,⟨Z628,Z1543,Z2687,(R Z3905 u27 27)⟩,⟨(R u65 Z843 65),Z1761,(R u57 Z2920 57),Z4004⟩,⟨(R (R Z1101 u18 18) u30 30),(R u121 Z2106 121),Z3303,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1145 7),(R u44 (R u12 Z2232 12) 44),Z3375⟩,⟨(R u71 Z366 71),(R u92 Z1372 92),Z2541,Z3756⟩,⟨(R Z702 u110 110),Z1591,Z2760,(R Z3933 u60 60)⟩,⟨Z912,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),Z4027⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4127 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1183,(R Z2325 u110 110),Z3456⟩,⟨(R u12 Z453 12),(R u92 (R Z1446 u76 76) 92),Z2618,Z3824⟩,⟨(R u71 Z751 71),Z1646,(R u120 Z2792 120),Z3972⟩,⟨Z976,(R Z1957 u110 110),(R u57 Z3112 57),(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4150 u60 60),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1226 120),(R u63 Z2394 63),Z3550⟩,⟨Z535,Z1529,Z2675,Z3880⟩,⟨Z788,Z1732,(R u120 Z2887 120),Z3990⟩,⟨Z1054,(R u120 Z2056 120),(R Z3206 u122 122),Z4065⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1279 121),(R (R Z2483 u108 108) u110 110),Z3632⟩,⟨Z641,Z1547,(R u120 Z2691 120),Z3909⟩,⟨(R u65 Z856 65),Z1799,(R u57 Z2924 57),Z4008⟩,⟨Z1106,Z2152,(R u120 Z3307 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1151,(R u44 (R u12 Z2241 12) 44),Z3386⟩,⟨Z386,(R u92 Z1421 92),(R (R Z2566 u18 18) u58 58),Z3776⟩,⟨(R u7 Z716 7),Z1606,Z2772,Z3960⟩,⟨Z921,(R u101 Z1901 101),(R u121 Z3027 121),Z4032⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4133,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1194,Z2339,Z3505⟩,⟨Z459,(R Z1472 u30 30),Z2639,Z3841⟩,⟨(R u12 Z764 12),(R u37 (R u1 Z1672 1) 37),Z2796,(R Z3977 u60 60)⟩,⟨(R u92 Z1004 92),(R u37 (R u7 Z1973 7) 37),(R u121 Z3138 121),Z4051⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4156,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1235,Z2412,Z3568⟩,⟨(R u44 (R u12 Z559 12) 44),Z1533,(R u120 Z2679 120),Z3897⟩,⟨Z800,Z1751,(R u120 Z2903 120),Z3994⟩,⟨Z1064,(R u57 Z2067 57),(R u63 Z3231 63),Z4069⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2488,Z3663⟩,⟨(R Z651 u69 69),Z1556,(R u37 Z2703 37),Z3916⟩,⟨Z895,Z1818,(R u57 Z2928 57),Z4012⟩,⟨Z1117,(R (R Z2168 u110 110) u122 122),Z3317,Z4091⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,(R u71 Z1167 71),(R u37 Z2281 37),Z3427⟩,⟨(R u65 Z418 65),(R u92 Z1427 92),(R Z2588 u122 122),Z3784⟩,⟨(R u71 Z733 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2780 120),Z3964⟩,⟨Z947,(R u37 Z1912 37),(R u121 Z3040 121),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1206 u56 56),Z2346,Z3515⟩,⟨Z483,Z1493,Z2644,Z3868⟩,⟨(R u12 Z771 12),(R u101 (R u65 Z1698 65) 101),Z2806,(R Z3982 u27 27)⟩,⟨Z1019,(R u101 (R u71 Z1999 71) 101),Z3158,Z4055⟩⟩,⟨⟨Z264,(R u57 Z1253 57),(R Z2433 u127 127),Z3591⟩,⟨Z605,Z1539,Z2683,Z3901⟩,⟨Z811,Z1755,(R u120 Z2909 120),(R Z4000 u27 27)⟩,⟨(R Z1075 u69 69),(R u121 Z2093 121),(R (R u63 Z3235 63) u64 64),Z4073⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3670⟩,⟨(R Z678 u30 30),(R u63 Z1568 63),(R u101 Z2736 101),Z3922⟩,⟨Z903,(R Z1868 u108 108),(R u121 Z2937 121),Z4018⟩,⟨Z1125,(R Z2218 u108 108),Z3324,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4104,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1132 7),(R u44 Z2224 44),Z3335⟩,⟨(R u71 Z362 71),(R Z1339 u122 122),(R u121 Z2529 121),Z3746⟩,⟨Z689,Z1584,Z2748,Z3928⟩,⟨Z909,(R u101 Z1889 101),(R u121 Z2942 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1175 71),(R u101 Z2316 101),Z3446⟩,⟨(R u12 Z443 12),(R u92 (R Z1441 u76 76) 92),Z2594,Z3817⟩,⟨(R u71 Z745 71),(R u92 Z1639 92),Z2788,Z3969⟩,⟨Z964,(R u101 Z1937 101),(R u63 (R u57 Z3106 57) 63),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4145,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1222,(R u63 Z2385 63),Z3534⟩,⟨(R Z490 u76 76),Z1498,Z2657,Z3877⟩,⟨(R u12 Z777 12),Z1726,(R u120 Z2836 120),Z3987⟩,⟨(R Z1046 u5 5),(R u120 Z2051 120),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4060⟩⟩,⟨⟨Z290,(R u121 Z1274 121),(R Z2459 u64 64),Z3617⟩,⟨Z629,Z1544,Z2688,(R Z3906 u27 27)⟩,⟨(R u65 Z845 65),Z1763,(R u57 Z2921 57),Z4005⟩,⟨(R (R Z1102 u18 18) u30 30),(R u121 Z2109 121),(R u120 Z3304 120),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1146 7),(R u44 Z2234 44),Z3382⟩,⟨(R u71 Z367 71),(R u92 Z1373 92),Z2547,Z3757⟩,⟨(R Z703 u110 110),(R Z1603 u127 127),Z2762,(R Z3934 u60 60)⟩,⟨Z914,(R u101 Z1896 101),Z2999,Z4028⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1184,Z2332,Z3458⟩,⟨(R u12 Z454 12),(R Z1469 u30 30),Z2623,Z3830⟩,⟨Z758,(R u92 Z1651 92),(R u120 Z2793 120),Z3973⟩,⟨(R (R Z992 u18 18) u28 28),Z1958,(R u63 (R u57 Z3118 57) 63),(R (R Z4047 u27 27) u60 60)⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,(R u120 Z1227 120),(R u63 Z2401 63),Z3563⟩,⟨Z538,Z1530,Z2676,Z3881⟩,⟨Z794,Z1734,(R u120 Z2888 120),Z3991⟩,⟨Z1056,(R u120 Z2057 120),(R (R Z3207 u110 110) u122 122),Z4066⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1280 121),(R (R Z2484 u108 108) u110 110),Z3635⟩,⟨Z644,Z1551,(R u120 Z2692 120),Z3910⟩,⟨Z859,Z1813,(R u57 Z2925 57),Z4009⟩,⟨Z1109,(R (R (R Z2164 u108 108) u110 110) u122 122),(R u120 Z3308 120),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1161 71),(R (R u44 Z2244 44) u60 60),Z3388⟩,⟨(R u1 Z398 1),(R u92 Z1422 92),(R (R Z2567 u18 18) u58 58),Z3778⟩,⟨(R u7 Z719 7),Z1614,Z2773,Z3961⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4134,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,Z2341,Z3509⟩,⟨Z472,Z1485,Z2641,Z3854⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),Z2798,Z3978⟩,⟨(R u92 Z1007 92),(R u37 (R u7 Z1974 7) 37),(R u121 Z3149 121),Z4052⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4159 u60 60),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u57 Z1242 57),Z2415,Z3569⟩,⟨(R (R u12 Z567 12) u28 28),Z1534,(R u120 Z2680 120),Z3898⟩,⟨Z804,Z1752,(R u120 Z2906 120),(R Z3996 u60 60)⟩,⟨Z1067,(R u57 Z2070 57),(R (R u63 Z3232 63) u64 64),Z4070⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3665⟩,⟨Z652,(R u63 Z1557 63),(R u37 Z2706 37),Z3918⟩,⟨Z897,(R Z1865 u108 108),(R (R u57 Z2929 57) u58 58),(R Z4014 u60 60)⟩,⟨Z1121,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3319,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4118,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1169 71),(R u37 Z2285 37),Z3433⟩,⟨(R u65 Z421 65),(R u92 Z1429 92),(R Z2589 u122 122),Z3789⟩,⟨(R u71 Z736 71),(R (R Z1631 u28 28) u64 64),(R u120 Z2781 120),Z3965⟩,⟨Z952,(R u37 Z1913 37),(R u121 Z3041 121),(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1210,Z2348,Z3519⟩,⟨Z484,Z1494,Z2645,Z3873⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),(R u63 Z2817 63),Z3983⟩,⟨Z1023,(R u101 (R u71 Z2000 71) 101),(R (R Z3179 u58 58) u64 64),Z4056⟩⟩,⟨⟨(R Z272 u5 5),(R u57 Z1254 57),(R Z2434 u127 127),Z3613⟩,⟨Z609,Z1540,(R u120 Z2684 120),Z3902⟩,⟨(R u1 Z823 1),Z1756,(R u120 Z2910 120),Z4001⟩,⟨Z1076,(R u121 Z2096 121),(R (R u63 Z3236 63) u64 64),Z4074⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1322,(R u121 Z2516 121),Z3696⟩,⟨Z679,(R u63 Z1569 63),(R u101 Z2738 101),Z3923⟩,⟨Z905,(R Z1869 u108 108),(R u121 Z2938 121),Z4019⟩,⟨Z1126,(R Z2219 u108 108),Z3325,(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1135 7),(R u44 (R u12 Z2227 12) 44),Z3337⟩,⟨(R u71 Z364 71),(R u92 Z1369 92),(R u121 Z2532 121),Z3752⟩,⟨Z690,Z1585,Z2753,Z3929⟩,⟨Z910,(R u101 Z1891 101),(R u121 Z2943 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1177,(R u101 Z2317 101),Z3449⟩,⟨(R u12 Z451 12),(R u92 (R Z1444 u76 76) 92),Z2615,Z3820⟩,⟨(R u71 Z746 71),(R u92 Z1643 92),(R u120 Z2790 120),Z3970⟩,⟨Z966,(R u101 Z1938 101),(R u57 Z3110 57),(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4147,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1223 120),(R u63 Z2388 63),Z3536⟩,⟨Z493,Z1499,Z2663,Z3878⟩,⟨Z778,Z1728,(R u120 Z2839 120),Z3988⟩,⟨(R Z1049 u5 5),(R u120 Z2053 120),Z3193,(R Z4062 u60 60)⟩⟩,⟨⟨Z291,(R u121 Z1276 121),Z2469,Z3619⟩,⟨Z631,Z1545,Z2689,Z3907⟩,⟨(R u65 Z847 65),Z1765,(R u57 Z2922 57),Z4006⟩,⟨Z1104,Z2117,(R u120 Z3305 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),(R u44 (R u12 Z2236 12) 44),Z3384⟩,⟨(R u71 Z368 71),(R u92 Z1375 92),(R (R Z2563 u18 18) u58 58),Z3762⟩,⟨(R Z704 u110 110),(R Z1604 u127 127),Z2770,Z3935⟩,⟨Z916,(R u101 Z1898 101),(R u63 (R u57 Z3010 57) 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1187,Z2333,Z3477⟩,⟨(R u12 Z456 12),(R Z1470 u30 30),Z2626,Z3833⟩,⟨(R u12 Z759 12),Z1656,(R u120 Z2794 120),Z3974⟩,⟨(R (R Z994 u18 18) u28 28),(R u37 (R u7 Z1962 7) 37),(R u121 Z3136 121),(R Z4048 u27 27)⟩⟩,⟨⟨⟨Z180,Z4153,Z180,Z180⟩,(R u120 Z1228 120),Z2404,Z3564⟩,⟨(R Z540 u76 76),Z1531,Z2677,Z3882⟩,⟨Z798,Z1749,(R u120 Z2897 120),Z3992⟩,⟨Z1058,Z2059,(R (R Z3209 u110 110) u122 122),Z4067⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1288,(R Z2485 u110 110),Z3645⟩,⟨(R Z646 u69 69),Z1552,Z2693,Z3914⟩,⟨Z891,Z1814,(R u57 Z2926 57),Z4010⟩,⟨Z1113,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3309,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1163 71),Z2276,Z3390⟩,⟨(R u1 Z405 1),(R u92 Z1424 92),Z2583,Z3780⟩,⟨(R u7 Z720 7),(R (R Z1627 u28 28) u30 30),(R Z2776 u56 56),Z3962⟩,⟨(R Z943 u27 27),(R u37 Z1906 37),(R u121 Z3029 121),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,Z2343,Z3510⟩,⟨Z473,Z1487,Z2642,Z3861⟩,⟨(R u12 Z769 12),(R u37 (R u1 Z1678 1) 37),Z2799,Z3980⟩,⟨(R u92 Z1010 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z3150 121),Z4053⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,(R u57 Z1244 57),Z2421,Z3570⟩,⟨Z599,Z1535,Z2681,Z3899⟩,⟨(R Z805 u76 76),Z1753,(R u120 Z2907 120),Z3997⟩,⟨(R Z1072 u69 69),(R u57 Z2074 57),(R (R u63 Z3233 63) u64 64),Z4071⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1312 u18 18) u28 28) u58 58),(R u57 Z2493 57),Z3666⟩,⟨(R Z673 u30 30),(R u63 Z1562 63),(R u37 Z2710 37),Z3920⟩,⟨Z899,(R Z1866 u108 108),(R u121 Z2935 121),Z4015⟩,⟨Z1123,Z2170,Z3321,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1171 71),(R u37 Z2291 37),Z3434⟩,⟨(R u65 Z424 65),(R u92 Z1433 92),(R Z2591 u122 122),Z3792⟩,⟨(R u71 Z739 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2783 120),Z3966⟩,⟨Z954,(R u101 Z1932 101),(R u92 Z3096 92),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1212 120),Z2349,Z3521⟩,⟨Z485,Z1495,Z2647,Z3874⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),(R u63 Z2824 63),Z3984⟩,⟨Z1025,(R Z2034 u56 56),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4057⟩⟩,⟨⟨Z285,(R u121 Z1265 121),Z2435,Z3614⟩,⟨(R Z621 u5 5),Z1541,(R u120 Z2685 120),Z3903⟩,⟨(R Z833 u18 18),Z1758,(R u120 Z2911 120),Z4002⟩,⟨Z1080,(R u121 Z2100 121),(R u120 Z3301 120),(R Z4076 u60 60)⟩⟩,⟨⟨Z334,(R u92 Z1325 92),(R u121 Z2519 121),Z3703⟩,⟨Z680,Z1580,(R u101 Z2742 101),Z3925⟩,⟨Z906,(R Z1870 u108 108),(R u121 Z2939 121),Z4021⟩,⟨Z1127,(R Z2220 u108 108),Z3327,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4106,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1139 7),(R u44 (R u12 Z2230 12) 44),Z3339⟩,⟨(R u71 Z365 71),(R u92 Z1370 92),Z2537,Z3754⟩,⟨(R Z701 u110 110),Z1590,Z2758,Z3930⟩,⟨Z911,(R u101 Z1892 101),(R u121 Z2944 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u101 Z2322 101),Z3452⟩,⟨(R u12 Z452 12),(R u92 (R Z1445 u76 76) 92),Z2616,Z3823⟩,⟨(R u71 Z749 71),(R u92 Z1644 92),(R u120 Z2791 120),Z3971⟩,⟨Z970,(R u101 Z1941 101),(R u57 Z3111 57),(R Z4044 u27 27)⟩⟩,⟨⟨⟨Z160,Z4148,Z160,Z160⟩,(R u120 Z1224 120),(R u63 Z2392 63),Z3545⟩,⟨(R Z519 u27 27),Z1528,(R u120 Z2674 120),Z3879⟩,⟨Z787,Z1729,(R Z2858 u127 127),Z3989⟩,⟨Z1051,(R u120 Z2054 120),(R (R Z3205 u110 110) u122 122),Z4063⟩⟩,⟨⟨Z293,(R u121 Z1277 121),(R (R Z2482 u108 108) u110 110),Z3620⟩,⟨Z635,Z1546,(R u120 Z2690 120),Z3908⟩,⟨(R u65 Z849 65),Z1787,(R u57 Z2923 57),Z4007⟩,⟨Z1105,(R u44 Z2119 44),Z3306,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4111 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1149 7),(R u44 (R u12 Z2238 12) 44),Z3385⟩,⟨(R u71 Z369 71),Z1393,(R (R Z2565 u18 18) u58 58),Z3763⟩,⟨Z705,(R Z1605 u127 127),Z2771,Z3936⟩,⟨Z917,(R u101 Z1899 101),(R u63 (R u57 Z3011 57) 63),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,Z2335,Z3501⟩,⟨Z457,(R Z1471 u30 30),Z2637,Z3835⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120),Z3975⟩,⟨(R (R Z996 u18 18) u28 28),(R u37 (R u7 Z1971 7) 37),(R u121 Z3137 121),Z4050⟩⟩,⟨⟨⟨Z186,(R Z4155 u60 60),Z186,Z186⟩,Z1229,Z2409,Z3566⟩,⟨(R Z541 u76 76),Z1532,(R u120 Z2678 120),Z3886⟩,⟨Z799,Z1750,(R u120 Z2899 120),Z3993⟩,⟨Z1060,Z2064,(R (R Z3210 u110 110) u122 122),Z4068⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1309 u18 18) u28 28) u30 30),(R (R Z2487 u108 108) u110 110),Z3651⟩,⟨(R Z647 u69 69),Z1553,Z2700,Z3915⟩,⟨Z894,Z1817,(R u57 Z2927 57),Z4011⟩,⟨Z1116,(R (R Z2167 u108 108) u122 122),(R u120 Z3310 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3395⟩,⟨(R u65 Z415 65),(R u92 Z1425 92),Z2586,Z3783⟩,⟨(R u7 Z723 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2777 u56 56),(R Z3963 u27 27)⟩,⟨Z945,(R u37 Z1911 37),(R u121 Z3039 121),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4137 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1205 u56 56),Z2345,Z3512⟩,⟨Z476,Z1489,Z2643,Z3866⟩,⟨(R u12 Z770 12),(R u101 (R u65 Z1692 65) 101),Z2804,Z3981⟩,⟨(R u92 Z1011 92),(R u101 (R u71 Z1997 71) 101),(R Z3155 u127 127),Z4054⟩⟩,⟨⟨⟨Z261,(R Z4165 u60 60),Z261,Z261⟩,(R u57 Z1245 57),(R Z2432 u127 127),Z3589⟩,⟨Z602,Z1536,Z2682,Z3900⟩,⟨(R Z809 u76 76),Z1754,(R u120 Z2908 120),Z3999⟩,⟨(R Z1074 u69 69),Z2086,(R (R u63 Z3234 63) u64 64),Z4072⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1313 u18 18) u30 30) u58 58),(R u57 Z2497 57),Z3668⟩,⟨(R Z675 u30 30),(R u63 Z1563 63),(R u101 Z2729 101),Z3921⟩,⟨Z902,Z1867,(R u121 Z2936 121),(R Z4017 u27 27)⟩,⟨Z1124,(R Z2217 u108 108),Z3322,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4120,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1172 71),(R u37 Z2294 37),Z3437⟩,⟨Z436,(R u92 Z1435 92),(R Z2592 u122 122),Z3811⟩,⟨(R u71 Z740 71),(R u92 Z1637 92),Z2784,Z3967⟩,⟨Z958,(R u101 Z1934 101),(R (R Z3099 u108 108) u122 122),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4142,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1217 120),Z2351,Z3524⟩,⟨Z486,Z1496,Z2650,Z3875⟩,⟨(R u12 Z775 12),Z1712,(R Z2829 u56 56),Z3985⟩,⟨Z1028,Z2048,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4058⟩⟩,⟨⟨Z287,(R u121 Z1268 121),(R u44 Z2436 44),Z3615⟩,⟨Z626,Z1542,(R u120 Z2686 120),Z3904⟩,⟨(R u65 Z840 65),Z1760,(R u57 Z2919 57),Z4003⟩,⟨(R (R Z1098 u18 18) u30 30),(R u121 Z2102 121),Z3302,Z4077⟩⟩,⟨⟨(R u7 Z337 7),(R u92 Z1326 92),(R u121 Z2523 121),Z3727⟩,⟨Z683,Z1581,(R u101 Z2745 101),Z3926⟩,⟨Z907,(R u37 Z1876 37),(R u121 Z2940 121),Z4022⟩,⟨Z1128,(R Z2221 u108 108),Z3328,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
