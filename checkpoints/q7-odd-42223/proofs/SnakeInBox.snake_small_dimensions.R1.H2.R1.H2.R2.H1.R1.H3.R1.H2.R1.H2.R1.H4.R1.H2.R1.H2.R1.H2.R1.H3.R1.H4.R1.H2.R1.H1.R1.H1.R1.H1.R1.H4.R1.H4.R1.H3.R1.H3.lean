import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2465117 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (lf 1351717) (lf 17114341567) (lf 53332689952801)) (node (node (lf 95118293049477) (lf 3227987) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 1482909) (lf 117657945423896) (lf 1482909) (lf 1482909)) (lf 4228243495) (lf 53331750395921) (lf 13503516619794991923246)) (node (node (lf 4228112407) (lf 13893025846) (lf 4228112407) (lf 4228112407)) (lf 34638307581975) (lf 14564384921) (lf 974935))) (node (node (node (lf 1089541) (lf 3277083) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 4362592289) (lf 9445746397716005191840)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 128105521160359) (lf 8560262142083443769480) (lf 7047274537)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (lf 26941189365801) (lf 6107586579) (lf 16040927409)) (node (node (lf 18144022470681) (lf 13422362691) (lf 18144022470681) (lf 18144022470681)) (lf 106115288719541) (lf 16846135515) (lf 1040507))) (node (node (node (lf 581639) (lf 3326257) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 9445602264933327044768) (lf 15772442787)) (node (node (lf 10805715085) (lf 12886007872) (lf 10805715085) (lf 10805715085)) (lf 11745468587) (lf 1925339) (lf 1049465172316979368)) (node (node (lf 119307817394327) (lf 126455112319016) (lf 119307817394327) (lf 119307817394327)) (lf 106114751766673) (lf 52232641470535) (lf 1007735)) (node (node (lf 106113677910173) (lf 13422420040) (lf 106113677910173) (lf 106113677910173)) (lf 12013887643) (lf 14832853149) (lf 69827243663423))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (lf 56628540203047) (lf 11953940561512599404548) (lf 8707908163813707907236)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 97318390292645) (lf 13758931085) (lf 7315742765)) (node (node (lf 6241394717) (lf 105565196386356) (lf 6241394717) (lf 6241394717)) (lf 12148170915) (lf 9076770979996205891734) (lf 2023651)) (node (node (lf 1335331) (lf 17047347326) (lf 1335331) (lf 1335331)) (lf 434205) (lf 123710025195735) (lf 9445881518900173848766)))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (lf 55528357404707) (lf 140200686117039) (lf 436900846807679008)) (node (node (lf 918828892453707908) (lf 3277151) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727112241161) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 139648178307096) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 14027432137) (lf 16040943791)) (node (node (lf 10805829787) (lf 126456051843126) (lf 10805829787) (lf 10805829787)) (lf 531454995955236886) (lf 15101272265) (lf 8523800631))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (lf 125905424130211) (lf 106115691389105) (lf 1859683)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 128105521225897) (lf 745551) (lf 57731139051561)) (node (node (lf 118209782210711) (lf 94569274638376) (lf 118209782210711) (lf 118209782210711)) (lf 11215841098488869093392) (lf 1728659) (lf 15906709681)) (node (node (lf 18143888220177) (lf 1597519) (lf 18143888220177) (lf 18143888220177)) (lf 106115288719513) (lf 14967070875) (lf 8523833435))) (node (node (node (lf 1630343) (lf 3277117) (lf 1630343) (lf 1630343)) (lf 8412490009117514285188) (lf 581699) (lf 59930162520101)) (node (node (lf 14026940553) (lf 1597575) (lf 14026940553) (lf 14026940553)) (lf 11745452195) (lf 6241787981) (lf 7449960491)) (node (node (lf 1270064574955225115) (lf 105564659515436) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 12953460905) (lf 4353854988144777773126) (lf 1007699)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (lf 137451705614490) (lf 14832738461) (lf 572024230804963390))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707747) (lf 15369576645) (lf 1892455)) (node (node (lf 1253523) (lf 17046757502) (lf 1253523) (lf 1253523)) (lf 130303739125901) (lf 8707854109071898083468) (lf 15906726117)) (node (node (lf 121506840682651) (lf 12080242740) (lf 121506840682651) (lf 121506840682651)) (lf 12282388627) (lf 53332287348809) (lf 2056403)) (node (node (lf 2886000675) (lf 139652339056726) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 123710025162911) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 17114325175) (lf 123710025212065)) (node (node (lf 647199) (lf 3244397) (lf 647199) (lf 647199)) (lf 3837138962656239321096) (lf 3837319124235667931144) (lf 9076843046387410583718)) (node (node (lf 47832447000599) (lf 100066027552796) (lf 47832447000599) (lf 47832447000599)) (lf 11745452199) (lf 15101206729) (lf 140203773485287)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 105015777091735) (lf 1008925627905540248) (lf 17114783975))) (node (node (node (lf 13221601413) (lf 3227943) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 141300197744801) (lf 7181492323)) (node (node (lf 2214731785) (lf 11275395112) (lf 2214731785) (lf 2214731785)) (lf 8560081976655523119240) (lf 1695949) (lf 128108608659625)) (node (node (lf 18143619768329) (lf 11274838056) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 14832787653) (lf 17248886961)) (node (node (lf 53328528777233) (lf 15033172035) (lf 53328528777233) (lf 53328528777233)) (lf 101716973658265) (lf 1810525) (lf 2056427))) (node (node (node (lf 40134925950981) (lf 3211583) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 1630403) (lf 486445941139456068)) (node (node (lf 7674638256168252833928) (lf 1695751) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 7315628109) (lf 16846266603)) (node (node (lf 10537361555) (lf 11543371820) (lf 10537361555) (lf 10537361555)) (lf 1466419) (lf 122610110881991) (lf 679987)) (node (node (lf 123705863938193) (lf 14362992726) (lf 123705863938193) (lf 123705863938193)) (lf 4362510381) (lf 69825498701915) (lf 140204578824415))) (node (node (node (lf 6198790635083801870468) (lf 3244363) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875314855) (lf 15369543813) (lf 61029808365607)) (node (node (lf 10537345157) (lf 98966247473176) (lf 10537345157) (lf 10537345157)) (lf 8707655931444491223180) (lf 778319) (lf 15906676909)) (node (node (lf 14832345229) (lf 125356405981236) (lf 14832345229) (lf 14832345229)) (lf 3557187621) (lf 48934106505241) (lf 1728691)) (node (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 140202699579551) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 140200551833759) (lf 141302345474257)) (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (lf 92919941079177) (lf 8560262142083443769540) (lf 7047274597)) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 8265082710607389065360) (lf 17248936173)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (lf 9076653869361651925142) (lf 6376087579) (lf 16577781943))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (lf 125906229469349) (lf 869299194036617376) (lf 15772459235)) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 1794255) (lf 15638241481)) (node (node (lf 48380659310600) (lf 13892911144) (lf 48380659310600) (lf 48380659310600)) (lf 12953460911) (lf 2007257) (lf 1071986469257216176)) (node (node (lf 53330676293649) (lf 15435874371) (lf 53330676293649) (lf 53330676293649)) (lf 864792845495894168) (lf 6510321693) (lf 893021))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 55530505183301) (lf 486445941139210276)) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (lf 7315267629) (lf 15906513101) (lf 9224444023324234498218)) (node (node (lf 14698111123) (lf 125355869110316) (lf 14698111123) (lf 14698111123)) (lf 3691405347) (lf 122609976533143) (lf 2007267)) (node (node (lf 123708011454617) (lf 15302516836) (lf 123708011454617) (lf 123708011454617)) (lf 532525) (lf 69825498701855) (lf 9445881521099734106334))) (node (node (node (lf 9887797121271134789636) (lf 3178833) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8486285992611741450374) (lf 98530627489893313900199942) (lf 4353900032388126785574)) (node (node (lf 1253509) (lf 13087473688) (lf 1253509) (lf 1253509)) (lf 3288719399) (lf 1827023) (lf 1957999)) (node (node (lf 4228128799) (lf 12214362166) (lf 4228128799) (lf 4228128799)) (lf 1098979476296319140) (lf 6510288921) (lf 2007221)) (node (lf 12013854883) (lf 11732696719620923834398) (lf 1843297) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 106115691372719) (lf 436900847076180048)) (node (node (lf 112711552966797) (lf 3277139) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 8486430125394151096454) (lf 131407143526599)) (node (node (lf 1482885) (lf 123155503644696) (lf 1482885) (lf 1482885)) (lf 7449468967) (lf 53331750363153) (lf 13503584176538449985582)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 279253416822489110) (lf 123709622509769) (lf 974903))) (node (node (node (lf 2483101701) (lf 3178785) (lf 2483101701) (lf 2483101701)) (lf 88255274414894044026257412) (lf 35738356162593) (lf 9445746397716005126304)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (lf 97318121808009) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 118209782161559) (lf 125354795368476) (lf 118209782161559) (lf 118209782161559)) (lf 35737416622121) (lf 12470404365078690807826) (lf 16040730801)) (node (node (lf 35736342749209) (lf 13423370312) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974313) (lf 14832853147) (lf 1007723))) (node (node (node (lf 1122439) (lf 3178813) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 1153027619828400288) (lf 8634112179769926238370)) (node (node (lf 14026940557) (lf 548871) (lf 14026940557) (lf 14026940557)) (lf 11611234467) (lf 1053962173398220994) (lf 7449976939)) (node (node (lf 10805780617) (lf 139649252048936) (lf 10805780617) (lf 10805780617)) (lf 12953460909) (lf 52232641470487) (lf 974947)) (node (node (lf 123705863954589) (lf 13893173320) (lf 123705863954589) (lf 123705863954589)) (lf 16845725851) (lf 15101305037) (lf 69826438225983))) (node (node (node (lf 92919001325701) (lf 3162439) (lf 92919001325701) (lf 92919001325701)) (lf 88858040197222780681601030) (lf 13758963909) (lf 9003056068993060733092)) (node (node (lf 14161240211) (lf 15435874311) (lf 14161240211) (lf 14161240211)) (lf 97318390292621) (lf 15906611405) (lf 7315693645)) (node (node (lf 414348759850500108) (lf 12080144436) (lf 414348759850500108) (lf 414348759850500108)) (lf 12148170899) (lf 9076798002144061472918) (lf 2023635)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 368669) (lf 140202833862875) (lf 9408965512754617893054)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275619) (lf 140200686117023) (lf 436899747296051232)) (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (lf 26940786647049) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 47830433718291) (lf 92369446043676) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 114912724066449) (lf 17114718439)) (node (node (lf 10805829783) (lf 139650191573046) (lf 10805829783) (lf 10805829783)) (lf 531458844581478422) (lf 15101272217) (lf 7986798679))) (node (node (node (lf 1122437) (lf 3260709) (lf 1122437) (lf 1122437)) (lf 99517413499043) (lf 106115691389089) (lf 6913040483)) (node (node (lf 1187857) (lf 10469212167) (lf 1187857) (lf 1187857)) (lf 128105521160329) (lf 876623) (lf 7047028777)) (node (node (lf 6715326495144419672198) (lf 98967321215016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11215908654132681342992) (lf 14698602707) (lf 17248919761)) (node (node (lf 35736342732825) (lf 1695939) (lf 35736342732825) (lf 35736342732825)) (lf 101717107875993) (lf 14698569883) (lf 17114816747))) (node (node (node (lf 1122313) (lf 3309885) (lf 1122313) (lf 1122313)) (lf 8412526037914533249156) (lf 680003) (lf 55531981545509)) (node (node (lf 11879587985) (lf 13422362631) (lf 11879587985) (lf 11879587985)) (lf 15772016811) (lf 7315529805) (lf 4501501009324950700074)) (node (node (lf 1270064574955216914) (lf 11543273516) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 11879653521) (lf 4353854988144777773078) (lf 1007667)) (node (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (lf 137451705548954) (lf 1008927827197264028) (lf 572024230268092478))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774371) (lf 13490495621) (lf 61029942616135)) (node (node (lf 12147990675) (lf 85772107743256) (lf 12147990675) (lf 12147990675)) (lf 130303739076749) (lf 1695823) (lf 15906726061)) (node (node (lf 10537361549) (lf 13893009460) (lf 10537361549) (lf 10537361549)) (lf 1466531) (lf 6510288983) (lf 2056371)) (node (node (lf 6644097059) (lf 125359358771296) (lf 6644097059) (lf 6644097059)) (lf 35738356211743) (lf 140202833862815) (lf 17248821441)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 17114325167) (lf 123710025179345)) (node (node (lf 647215) (lf 3309933) (lf 647215) (lf 647215)) (lf 468396903785332744) (lf 3837319128084159971336) (lf 9076870068535266164902)) (node (node (lf 47832446984211) (lf 105563585773596) (lf 47832446984211) (lf 47832446984211)) (lf 12819226795) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 12819095707) (lf 12885549120) (lf 12819095707) (lf 12819095707)) (lf 135802505339063) (lf 1794139) (lf 17114783959))) (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (lf 95119098552453) (lf 106115288670369) (lf 6913024035)) (node (node (lf 3288473609) (lf 11543085063) (lf 3288473609) (lf 3288473609)) (lf 8560118005452542083208) (lf 1679555) (lf 15638257865)) (node (node (lf 48380659310614) (lf 13087604776) (lf 48380659310614) (lf 48380659310614)) (lf 11879702701) (lf 1728709) (lf 15638077617)) (node (node (lf 35736342700049) (lf 15033983072) (lf 35736342700049) (lf 35736342700049)) (lf 106115288604825) (lf 6510321755) (lf 2056411))) (node (node (node (lf 22541666230281) (lf 3244351) (lf 22541666230281) (lf 22541666230281)) (lf 25841275035683) (lf 1728707) (lf 486445941139456036)) (node (node (lf 1204243) (lf 1105999) (lf 1204243) (lf 1204243)) (lf 3020251173) (lf 3984911095072614285324) (lf 15906726059)) (node (node (lf 14698127515) (lf 13892943916) (lf 14698127515) (lf 14698127515)) (lf 3691421747) (lf 135804653084887) (lf 549504032302579762)) (node (node (lf 123708011454621) (lf 15033172047) (lf 123708011454621) (lf 123708011454621)) (lf 4362510365) (lf 53332690034719) (lf 140204310388927))) (node (node (node (lf 7379382255801213173892) (lf 3260747) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875298467) (lf 8412634141899923931268) (lf 61029808136231)) (node (node (lf 12147990681) (lf 100065759117336) (lf 12147990681) (lf 12147990681)) (lf 1062946280693907596) (lf 909391) (lf 15906480301)) (node (node (lf 990879889489084556) (lf 126455917625396) (lf 990879889489084556) (lf 990879889489084556)) (lf 3557179428) (lf 5973401625) (lf 9224480056518695862450)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (lf 69823216672815) (lf 8265145767599913156766) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (lf 55528357404677) (lf 9371810785588483047582) (lf 141302345441441)) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 10469629980) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 1728595) (lf 16040960209)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (lf 9076626847213796245654) (lf 4501428942933745877018) (lf 16577650871))) (node (node (node (lf 73735) (lf 3211569) (lf 73735) (lf 73735)) (lf 125905424130181) (lf 1153027620231119024) (lf 15369789603)) (node (node (lf 5436219409) (lf 12214255623) (lf 5436219409) (lf 5436219409)) (lf 58827026554915) (lf 1925327) (lf 15638241449)) (node (node (lf 10805780631) (lf 117659019165736) (lf 10805780631) (lf 10805780631)) (lf 106114751766697) (lf 1810629) (lf 1153052362329948336)) (node (node (lf 87045020344130017658339344) (lf 15436636262) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 864792845361676440) (lf 12839366271999406604316) (lf 8188166236))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628003282983) (lf 55530236715013) (lf 130307497435301)) (node (node (lf 1237139) (lf 15033171975) (lf 1237139) (lf 1237139)) (lf 3020201997) (lf 14027432077) (lf 1941613)) (node (node (lf 981871590655615122) (lf 126455380754476) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691405331) (lf 9076798002144061571270) (lf 2007251)) (node (node (lf 123708011454609) (lf 15435874383) (lf 123708011454609) (lf 123708011454609)) (lf 532509) (lf 69825364451415) (lf 9445881521099734106302))) (node (node (node (lf 95117487743109) (lf 3211601) (lf 95117487743109) (lf 95117487743109)) (lf 8486322021408760414342) (lf 98531217785703672605851654) (lf 4353927054535982366758)) (node (node (lf 1482905) (lf 109961363914776) (lf 1482905) (lf 1482905)) (lf 4228259887) (lf 1958095) (lf 69826438324327)) (node (node (lf 6375612447) (lf 13087719478) (lf 6375612447) (lf 6375612447)) (lf 1499191) (lf 5973286937) (lf 2023543)) (node (lf 15235080355) (lf 12953575607) (lf 53332690051161) (lf 3260675))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 548869) (lf 548869)) (lf 29139809902627) (lf 106115691372703) (lf 436900847076180000)) (node (node (lf 918820095555379332) (lf 3342675) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727112241189) (lf 8486466157489704943750) (lf 135805726941383)) (node (node (lf 810733705035399300) (lf 125354526933016) (lf 810733705035399300) (lf 810733705035399300)) (lf 7449600047) (lf 12396576851988690042896) (lf 16040943847)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 531458844581576742) (lf 123709622509721) (lf 8523800679))) (node (node (node (lf 4630585349) (lf 3293473) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 4362477601) (lf 9445746397715736690848)) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (lf 128104984289445) (lf 647245) (lf 7047258185)) (node (node (lf 100615985488019) (lf 126454307012636) (lf 100615985488019) (lf 100615985488019)) (lf 26941055115281) (lf 1761491) (lf 17248919785)) (node (node (lf 53328528793625) (lf 647235) (lf 53328528793625) (lf 53328528793625)) (lf 101717107974297) (lf 14967070931) (lf 1007707))) (node (node (node (lf 1237127) (lf 3195197) (lf 1237127) (lf 1237127)) (lf 6641602578041397330052) (lf 1597507) (lf 1876069)) (node (node (lf 10805715081) (lf 1597447) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 1679437) (lf 7315742819)) (node (node (lf 119309428072601) (lf 98967589650476) (lf 119309428072601) (lf 119309428072601)) (lf 11879686289) (lf 47834326425623) (lf 974899)) (node (node (lf 106113677910169) (lf 117661166649416) (lf 106113677910169) (lf 106113677910169)) (lf 104465551409306) (lf 15101304989) (lf 572024230805094494))) (node (node (node (lf 110511187370117) (lf 3211591) (lf 110511187370117) (lf 110511187370117)) (lf 88859811084653856798556166) (lf 125907840344261) (lf 9003074083391570215076)) (node (node (lf 10537345171) (lf 15436144742) (lf 10537345171) (lf 10537345171)) (lf 130304007577771) (lf 14832738445) (lf 7315693613)) (node (node (lf 10805813403) (lf 13087703092) (lf 10805813403) (lf 10805813403)) (lf 1499315) (lf 9076798001593970114710) (lf 2023603)) (node (node (lf 3422855203) (lf 125358687682646) (lf 3422855203) (lf 3422855203)) (lf 1423172670111186972) (lf 123710025195679) (lf 17249067233)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 12819292335) (lf 123710025212121)) (node (node (lf 385041) (lf 3342691) (lf 385041) (lf 385041)) (lf 216195324652584968) (lf 44535120453641) (lf 9076870068535266394278)) (node (node (lf 30238650343447) (lf 94568469331996) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 15101206733) (lf 16040911023)) (node (node (lf 12819112095) (lf 12885450816) (lf 12819112095) (lf 12819112095)) (lf 101717107957927) (lf 14564270233) (lf 7986798647))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 141300197744825) (lf 7181475939)) (node (node (lf 2214731789) (lf 10470088732) (lf 2214731789) (lf 2214731789)) (lf 6789194545579406164104) (lf 745539) (lf 15638257893)) (node (node (lf 7895918115861830975622) (lf 100066832859176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11215908654132547092496) (lf 14430134419) (lf 17248919729)) (node (node (lf 53328528777241) (lf 14362001475) (lf 53328528777241) (lf 53328528777241)) (lf 106115288703145) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 22541666164741) (lf 3326269) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113556504708) (lf 811075) (lf 59930430971941)) (node (node (lf 14027071633) (lf 13422878792) (lf 14027071633) (lf 14027071633)) (lf 15771984035) (lf 6241755205) (lf 16040960235)) (node (node (lf 10671595675) (lf 13087637548) (lf 10671595675) (lf 10671595675)) (lf 12953460881) (lf 4353827965996922093590) (lf 811091)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 137450900242586) (lf 1826911) (lf 572022031244836926))) (node (node (node (lf 110512261177481) (lf 3162443) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 125907571875973) (lf 61029942616103)) (node (node (lf 1286291) (lf 92369177608216) (lf 1286291) (lf 1286291)) (lf 792728653582860428) (lf 663631) (lf 130307900350637)) (node (node (lf 14832345243) (lf 117659824472116) (lf 14832345243) (lf 14832345243)) (lf 1466515) (lf 53332287348761) (lf 1859795)) (node (node (lf 3615787041520735256611) (lf 126458870415456) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 69823350956087) (lf 140202699612375) (lf 141304291655872)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 17114325151) (lf 123710025179297)) (node (node (lf 9961593105864873607174) (lf 3162479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 468400752277372936) (lf 3837319128084159954952) (lf 9076870067985174806694)) (node (node (lf 47832447049751) (lf 10469531676) (lf 47832447049751) (lf 47832447049751)) (lf 16040452267) (lf 14027399313) (lf 9372022478413690945710)) (node (node (lf 14966579355) (lf 13893107776) (lf 14966579355) (lf 14966579355)) (lf 7010591510958326464662) (lf 6376104027) (lf 17114783927))) (node (node (node (lf 1613957) (lf 3326247) (lf 1613957) (lf 1613957)) (lf 125905692598437) (lf 141300197695665) (lf 106993846205060452603936802)) (node (node (lf 5435957257) (lf 11543830572) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123400) (lf 1794253) (lf 15638257833)) (node (node (lf 48380189523976) (lf 109962437656616) (lf 48380189523976) (lf 48380189523976)) (lf 106114751783081) (lf 1810649) (lf 1153052362330144976)) (node (node (lf 53328528744465) (lf 15301640259) (lf 53328528744465) (lf 53328528744465)) (lf 864792845495992472) (lf 53332555816989) (lf 1007725))) (node (node (node (lf 40133852274697) (lf 3277119) (lf 40133852274697) (lf 40133852274697)) (lf 30239321546787) (lf 1859779) (lf 468429893160960036)) (node (node (lf 1812127763) (lf 1695879) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 14027432133) (lf 16040943787)) (node (node (lf 120407194820755) (lf 117659287601196) (lf 120407194820755) (lf 120407194820755)) (lf 3557187619) (lf 122610110881943) (lf 2023669)) (node (node (lf 106113677861009) (lf 15034081376) (lf 106113677861009) (lf 106113677861009)) (lf 532533) (lf 69825498701911) (lf 140204310257855))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 1630279) (lf 4353927054535982596166)) (node (node (lf 1286297) (lf 105563317338136) (lf 1286297) (lf 1286297)) (lf 1062944631225090188) (lf 1712335) (lf 130307497500845)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 12416622771) (lf 6510288969) (lf 2007269)) (node (node (lf 15235063971) (lf 139653412798566) (lf 15235063971) (lf 15235063971)) (lf 69823216672799) (lf 9371954918371161129118) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3326231) (lf 1597603) (lf 1597603)) (lf 55528894275589) (lf 1581121) (lf 9445746397716005191888)) (node (node (lf 1695889) (lf 3309935) (lf 1695889) (lf 1695889)) (lf 101716705222823) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 13892812828) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 6107619411) (lf 16040960177)) (node (node (lf 8191210140627843104918) (lf 126456722931776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076653869361651826838) (lf 14967087323) (lf 1144050110474928310))) (node (node (node (lf 188423) (lf 3244337) (lf 188423) (lf 188423)) (lf 99517413499013) (lf 1153027620231119008) (lf 15772475619)) (node (node (lf 2951695242168969035784) (lf 12214919222) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1342130966160048171) (lf 1794243) (lf 128108474212521)) (node (node (lf 10268893321) (lf 123156577386536) (lf 10268893321) (lf 10268893321)) (lf 97318390276241) (lf 1098999269854691524) (lf 1153052362061512880)) (node (node (lf 87046200935750735069642768) (lf 17046683715) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12819194011) (lf 15101305051) (lf 2089087))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540153895) (lf 55530505150469) (lf 9003074085041039229124)) (node (node (lf 1269907) (lf 15033491552) (lf 1269907) (lf 1269907)) (lf 7315234853) (lf 14832738501) (lf 7315742821)) (node (node (lf 1286173) (lf 139649520484396) (lf 1286173) (lf 1286173)) (lf 12282405043) (lf 8191327264458147414166) (lf 2007219)) (node (node (lf 7084274890716363292816) (lf 15436734566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 3557138461) (lf 69825364418591) (lf 9445881521099733975230))) (node (node (node (lf 95118293082253) (lf 3293521) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447494) (lf 98531217821735768159698950) (lf 4353927053985891008550)) (node (node (lf 12147990661) (lf 10201194520) (lf 12147990661) (lf 12147990661)) (lf 7449485359) (lf 1712209) (lf 69826438324271)) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (lf 34638307680279) (lf 15101272279) (lf 1040503)) (node (lf 15235113123) (lf 12953575599) (lf 53332690051153) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3326217) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 140200686117047) (lf 436900847076114464)) (node (node (lf 918828891648401540) (lf 3277149) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727649128487) (lf 1646665) (lf 135805726941351)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 4058562945784431853606) (lf 12396644407632502292496) (lf 17114718443)) (node (node (lf 3468267126628559306774) (lf 125356540198966) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 531458844581576726) (lf 119311441666201) (lf 8523800663))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 35738289045536) (lf 9445746396616225063072)) (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 128105521160357) (lf 630851) (lf 7047258153)) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 1794259) (lf 15906709713)) (node (node (lf 53330676293663) (lf 1695811) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719529) (lf 16846151899) (lf 8523833451))) (node (node (node (lf 1368199) (lf 3244349) (lf 1368199) (lf 1368199)) (lf 8412526040113757855906) (lf 565315) (lf 57731139264549)) (node (node (lf 11879456905) (lf 1105987) (lf 11879456905) (lf 11879456905)) (lf 15772000427) (lf 5436448837) (lf 7449960547)) (node (node (lf 7969822190145161576584) (lf 100067101294636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106114751733905) (lf 52232641372183) (lf 1007715)) (node (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 137451705614506) (lf 123709890863261) (lf 572024230805094462))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 110512261111941) (lf 110512261111941)) (lf 96218610196643) (lf 112713432342661) (lf 9003074085041038983332)) (node (node (lf 12147957907) (lf 17046683655) (lf 12147957907) (lf 12147957907)) (lf 130303739125925) (lf 15906480269) (lf 13429720636300764741676)) (node (node (lf 88521223397517) (lf 109963242962996) (lf 88521223397517) (lf 88521223397517)) (lf 12282388643) (lf 1777753) (lf 2056419)) (node (node (lf 6644080675) (lf 126458199326806) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 140202833862871) (lf 17249067201)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 12819292319) (lf 123710025212113)) (node (node (lf 647185) (lf 3178861) (lf 647185) (lf 647185)) (lf 468400752277372964) (lf 3837319128084159971396) (lf 8781695141208057757862)) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 14027432081) (lf 17114718383)) (node (node (lf 14966595743) (lf 13087801408) (lf 14966595743) (lf 14966595743)) (lf 105015777091751) (lf 123709622395033) (lf 7986667575))) (node (node (node (lf 1155205) (lf 3326245) (lf 1155205) (lf 1155205)) (lf 125906229436579) (lf 141300197744817) (lf 6778806307)) (node (node (lf 5435957261) (lf 11274616839) (lf 5435957261) (lf 5435957261)) (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 128108608659657)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 14698569875) (lf 17248886993)) (node (node (lf 35736342732817) (lf 14362894422) (lf 35736342732817) (lf 35736342732817)) (lf 106115288703129) (lf 9224371956933029675162) (lf 2089211))) (node (node (node (lf 40133852209157) (lf 3162431) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113757855876) (lf 1614019) (lf 59930162274341)) (node (node (lf 14027202705) (lf 647175) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 7315497029) (lf 15906726115)) (node (node (lf 120407194837147) (lf 109962706092076) (lf 120407194837147) (lf 120407194837147)) (lf 7084346957107568115856) (lf 4353854988144777674774) (lf 811059)) (node (node (lf 106113677893777) (lf 14362001487) (lf 106113677893777) (lf 106113677893777)) (lf 1126004372394033306) (lf 53332690034775) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3195211) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 15369609413) (lf 61029808365639)) (node (node (lf 1482899) (lf 94568200896536) (lf 1482899) (lf 1482899)) (lf 1062946280693907620) (lf 647239) (lf 15906676941)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 1482805) (lf 5973401673) (lf 1859763)) (node (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 122610245099679) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 140200551833775) (lf 123710025113761)) (node (node (lf 1187975) (lf 3211631) (lf 1187975) (lf 1187975)) (lf 468400752277356552) (lf 110514274869385) (lf 1908841)) (node (node (lf 84023517438318590189256710) (lf 13087506460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226791) (lf 15101206673) (lf 16040960233)) (node (node (lf 12819095703) (lf 117660629778496) (lf 12819095703) (lf 12819095703)) (lf 9076653869361651925158) (lf 6241869907) (lf 16577781975))) (node (node (node (lf 13221798021) (lf 3195179) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 141300197695649) (lf 15504023779)) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034107016) (lf 1925325) (lf 128108608430249)) (node (node (lf 396334361072549896) (lf 11274936360) (lf 396334361072549896) (lf 396334361072549896)) (lf 11879702697) (lf 1777861) (lf 1153052362330144944)) (node (node (lf 53330676293657) (lf 15302418532) (lf 53330676293657) (lf 53330676293657)) (lf 833265998702641304) (lf 6510321741) (lf 1007709))) (node (node (node (lf 40134926016521) (lf 3326271) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613411) (lf 1613893) (lf 486444291670442020)) (node (node (lf 3422740499) (lf 14362001415) (lf 3422740499) (lf 3422740499)) (lf 3288702989) (lf 14832771277) (lf 15772442795)) (node (node (lf 14698143899) (lf 123156845821996) (lf 14698143899) (lf 14698143899)) (lf 3557187603) (lf 119311441649815) (lf 2056437)) (node (node (lf 123705863905425) (lf 15301640271) (lf 123705863905425) (lf 123705863905425)) (lf 4362444829) (lf 53332690001951) (lf 140203773386943))) (node (node (node (lf 9887797121270329483268) (lf 3342667) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6715398561535624495238) (lf 56630687899719) (lf 4353927054535982596134)) (node (node (lf 12147957893) (lf 10201096216) (lf 12147957893) (lf 12147957893)) (lf 1062946280693858444) (lf 1695943) (lf 1067481769849749676)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (lf 12416622757) (lf 53332287234073) (lf 16443547829)) (node (lf 11476983971) (lf 11732417495893667069982) (lf 9371950412022486253726) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3195163) (lf 873787397950718084) (lf 873787397950718084)) (lf 88253503491431971867082756) (lf 4362592305) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (lf 97318121824393) (lf 8560262138234951729288) (lf 7047274569)) (node (node (lf 100615985504407) (lf 117658213859356) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 5839151123) (lf 16040927441)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (lf 9076653868811560468630) (lf 14832853203) (lf 2056315))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (lf 125906229502117) (lf 1153027620231053472) (lf 15504007331)) (node (node (lf 9731940489) (lf 12885426183) (lf 9731940489) (lf 9731940489)) (lf 96218878664867) (lf 1925315) (lf 15638012073)) (node (node (lf 88520954929289) (lf 125355600674856) (lf 88520954929289) (lf 88520954929289)) (lf 11879686313) (lf 1761367) (lf 1153051262549885104)) (node (node (lf 87046201075363972919820304) (lf 17047249022) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 16845889691) (lf 123709890977949) (lf 69827243663455))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 11953832472922519257092) (lf 9003074085041039229092)) (node (node (lf 1466515) (lf 15301640199) (lf 1466515) (lf 1466515)) (lf 3984712917445207425036) (lf 15906480325) (lf 59930565189677)) (node (node (lf 2214830107) (lf 100067638165556) (lf 2214830107) (lf 2214830107)) (lf 1482931) (lf 9076798002144061571222) (lf 2056439)) (node (node (lf 8264866511433774596240) (lf 17046683727) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 434221) (lf 105785658223678075989245982) (lf 9445881521099197104318))) (node (node (node (lf 112711552868493) (lf 3342673) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707295297670) (lf 127008023060679) (lf 135805324288167)) (node (node (lf 1286277) (lf 13892780056) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 6375596059) (lf 12214460470) (lf 6375596059) (lf 6375596059)) (lf 30239992635415) (lf 14564384969) (lf 974951)) (node (lf 8338730055520019054755) (lf 12953575583) (lf 53332690051105) (lf 3293443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x39c07b8227003d 0x27de3b2875506f2 0x24024fcc4690a79 0x271a4fdc56b0af2) (w 0x27124fec9e30ade 0x27f64fe856b0aea 0x27fe2a58751070d 0x280608a85d707d6)) (q (w 0x97433b874f0709 0x12fe25f801e9407 0xad2502c1f1059e 0xbca503c6b504e2) (w 0x8fc3604a09877a 0x30c17b8a0b8462 0x2a41a2873b0e6e 0x270c1a98967082a))) (q (q (w 0x3d448c4a0d919a 0x1d4c2a186030b72 0x23ec35d89c90c56 0xe1c12e8111126a) (w 0x11743284a0f870a 0x21bc00584af0dc6 0x203c4e487f50fe6 0x44c49a80950d76)) (q (w 0x280412e826104be 0x10044c88385070e 0x283c3a387a30f4a 0x145c34b89c713fa) (w 0xd1439d873709fa 0x27044d088cb0156 0x11764be89c507ce 0xca440688a31071)))) (q (q (q (w 0x10540544329812a 0x270c506845d0feb 0x1f7c3c9877b119a 0x1e444e5879512fa) (w 0x11763ef84130fb2 0xf6c48c81530799 0x2a406182ec9197 0x80446589910816)) (q (w 0x18ac46689c30ca6 0xee24fec6990826 0x9fc07980c90562 0x105416183790152) (w 0xf6c1ea891912ce 0x27f417384011322 0x1bcc26188cd0e4e 0x104c4e189a30dd6))) (q (q (w 0x1b6c37889c91396 0xaac0b780d08e4f 0x54c1bc80a90b5e 0xba448c8967082a) (w 0x270c46583db07aa 0x10044c8416f919a 0x194c100816f0557 0x1a64209862b0ec6)) (q (w 0x1d9436d87911396 0x1c9c39e86c10eaa 0x268c37586f30986 0x1bc44e487911386) (w 0x1d543b2879508ba 0x26420b7c7df0fb2 0x5bc1a182e51196 0x117437586f30986))))) (q (q (q (q (w 0x1f643b289c31346 0x2c401880082df 0x5bc1ec894e88bb 0x145c1a5873c82df) (w 0xadc0f7827e8e4f 0x5bc1554801856a 0x2284438416f8fbe 0x232e00584af0fee)) (q (w 0x1fde00587f90fed 0x2543f988a5101d 0x84432947f98016 0x1dca500c62b13fb) (w 0xeb421d4a0d8a5e 0x284628b8622941f 0x284e2de85c30985 0x1f7250ac6e50ca5))) (q (q (w 0x280a50bc7950822 0x8fc32f4a038f1a 0x1a44004a198de2 0xecc20583490152) (w 0x286e29285649003 0x2a250ec25d0709 0x10fa50fc1c903b6 0x253c4c88a218686)) (q (w 0x288e4b383df07aa 0x24640c481cf0151 0x23344e183e10792 0x7dc13f4a258eca) (w 0x28a61ea8990944f 0x1c3c3e98a23144a 0x28a23e9c96702de 0x1f4c3ee4a238802)))) (q (q (q (w 0x253a3e9c9671446 0x16e43024a2387be 0x28ae0ea80a8944b 0x1f40544a2d838a) (w 0xf6c17b8919082a 0x23344e1894f0462 0x2544018816945f 0x28ba40bc86b1007)) (q (w 0x1f417b4a2f87b2 0x1c8438b8a2e9463 0xf9c3878a03126a 0x28be37c870b1396) (w 0x5cc519c5b10f75 0xbdc06283bd0db6 0x8c403e82b105da 0xf641ed894f1232))) (q (q (w 0x94420a80a90696 0x270c3a5874f0cee 0x285251ac78d119a 0x80411c89c90c56) (w 0xb0c075801e942b 0xac403e805f05da 0x1054118833f0152 0xf641ed894f1232)) (q (w 0x28bc51a838504a2 0x270c4d18a03126a 0x1e341f386f9119a 0x28be387870b1396) (w 0xab45058a15129d 0xaaa505c9cb056a 0x1aec4e442ab945e 0x19dc113862b056e)))))) (q (q (q (q (q (w 0x2334505825104fe 0x28564e5897d0f1a 0x1e3433b874f0711 0x4442b98132945f) (w 0x28541d888fb146b 0xd2c4be819f018a 0x271c5098a10946f 0x4442b98133036e)) (q (w 0x284e4e289c31346 0xd2c03483b11429 0x285450988fa942b 0xd2c5078991146e) (w 0xf22507c97d138a 0x4cc0d58919029a 0x203445188049427 0x4da50ac09500ba))) (q (q (w 0x282c0cf8a378096 0x26441a483ad0882 0x15cc51782511426 0x1102505c9cb0222) (w 0x27da509c349038a 0x2a450588fb0762 0x23344e189a3141e 0x27de4be89c50eca)) (q (w 0x1c7414782010cbd 0x1102505c31f0e42 0x2462507c3af145a 0x283c4c883db01e6) (w 0x4444e488fb1416 0x97433b8a2f0c56 0x1e4c4e289f7126a 0xaac3ee87550ec2)))) (q (q (q (w 0x1c3c37c88cd1386 0x285c4be878d0e0e 0x1f4c0b7870b1396 0x1f4e20388008557) (w 0x1f4c5098a2b0881 0x24d23e9c3490766 0x23344e187d30d42 0x272a3e9c6971396)) (q (w 0x1c2c15588018d42 0xf544b349f782de 0x1f4c4c883b1141f 0x5bc387870b0556) (w 0xde2509c9f7126a 0x1ddc11c8a1786be 0x27dc49a83d512ce 0x1c3c3e989911426))) (q (q (w 0x1c2c4e586991392 0x156a0b7c2ab02de 0x15cc4e242ab8a4a 0xbdc061873e8fa7) (w 0x19da4fbc6f1068a 0x64c2d74a1384ba 0x28b6292855e9457 0x181251cc5cd0f89)) (q (w 0x3840954a3b8baa 0x14942b04a3d8322 0xe6c0cb812c947f 0x22944374197872e) (w 0x290604a84af101e 0x1cf2521c19502b5 0xec44974a458692 0x1ae44b84a47875e))))) (q (q (q (q (w 0x292e1a487369493 0x29364cd81d913d5 0x14f2527c0e9003d 0x1a6432a4a518eda) (w 0x14442504a538c56 0x20de452883694ab 0x295e11a86bd0561 0x296619f83491291)) (q (w 0xcec11883ad0559 0x207e452881e94b7 0x1cfa52ec7930abd 0x293a52fc5110fd6) (w 0x10041e44a4f8c76 0x298e113837894c3 0xad2532c3350151 0xe52533c33504da))) (q (q (w 0x6340544a698806 0xd9c1ca430d861a 0x1d941ce4a6b84d2 0x9b4534840314db) (w 0x29be1ff80a894d3 0xbb417784e70109 0x29ce1a9838494e3 0x114424f4a758f06)) (q (w 0x1f6a53bc01f089e 0xdca53cc4070f2a 0x296415b4a7b86a6 0x9a41b3839a94fb) (w 0x1dd4234866294ff 0xcec11882b69503 0x2a163af83c89507 0x1e5c2b04a878732)))) (q (q (q (w 0x226c4344a8988fe 0x2a2e1f687c690d3 0x1582546c6370cb9 0x2a2547c5250f26) (w 0xf9c1e44a918626 0xcfc11a82b69527 0x2a5e16182ee952b 0xe6254cc26d0151)) (q (w 0x7bc15b4a9b87f6 0x102c0544a9d856a 0xcbc0544a9f8812 0xf340c68a909543) (w 0x2a8e0c48a918792 0x29ba552c5d50f91 0x54c2614a6f87fa 0x2aa616183cc954f))) (q (q (w 0x2aae2f387930fb9 0x1fd2556c3df1291 0x5340ce47f58826 0x2ac620683c6955f) (w 0x197a559c86f095d 0x11a432e4ab58c76 0x2a0e1d68a82956f 0x2ac255cc3170569)) (q (w 0x103c1e44ab18582 0x2ac40548abb829a 0x1c3c19b873c957b 0x1d143a587c8957f) (w 0x1f343a087ca9583 0x124405a848e8f97 0x6542d485f48f9b 0x1b0c36386509587))))))) (q (q (q (q (q (q (w 0xa0c0f18262958b 0x2cc0588426958f 0x2a243b686909593 0x22943f94acb88fe) (w 0x2b3e3158652959b 0x2b46091847f0ac1 0x1fc63f8886d095d 0xc3e065830f0151)) (q (w 0x2a2569c5150151 0x1f6a56ac34d0672 0x11ac24f4ad78ece 0x18e432e4ad980ca) (w 0xcdc0544adb8dd2 0x2b7e08f80a895bb 0x1dd411d84710cc5 0x11a4357866295c3))) (q (q (w 0x11bc29e4ae38c6e 0x204c44d885495cb 0x1ddc1d78a1690ab 0xd1c1d9844095cf) (w 0x168c0ad4ae983aa 0x93a576c0dd15d7 0xf22123c2470022 0xa4a127c36507f6)) (q (w 0x56a577c25d0d46 0xf143d98af18322 0x9741474af3878e 0xfc1c44af58d3a) (w 0x1e3450e4af7807a 0x11fc3578690943b 0x4d257cc6370f2e 0x14f257dc0590af6)))) (q (q (q (w 0x1da43ab84630afe 0x2bfe04182f695fb 0x21ca580c2510cf1 0x221c3fec4af0ffa) (w 0x221e107829690e7 0x1cfa581c46f0cc9 0x4fc1564b058d7e 0x1ac6358865e960f)) (q (w 0x27d2584c20106e5 0x16409c4b0b8efe 0xe62587c1ad161b 0x17fc0994b118246) (w 0x21c643884ae9627 0x197a58ac7831315 0xeb41bc4b178d5a 0x9c41cb4b198472))) (q (q (w 0x189c26a853c9637 0x19d258ec7690eae 0x203c04a4b1f8c56 0x2c860808926901f) (w 0x2c3a591c1110265 0x1be439d4b0f8aee 0xd0419880a8964b 0x2ca623b8678964f)) (q (w 0x2cae088878f070d 0x29ea596c269032d 0x4243fc4b2f842a 0x1ddc58c4b31821a) (w 0x2cce037849e9633 0x2cd63aa876506f1 0x1a5259bc75f072d 0x1ec41274b398eda))))) (q (q (q (q (w 0x2cf61ea899e9677 0x14f259fc5030925 0xd4c1c44b418ec6 0x2d16128839e9687) (w 0x1ca43bc877095d 0x50e062802b0286 0x1dca534c3a714d1 0x1a2a5a3c7910c7e)) (q (w 0xad25a4c7910e16 0x44409a4b4b80de 0x217e450885e969b 0x2d3e45187ef0015) (w 0x15225a8c7a10f91 0x1a325a9c51d0b9e 0x1d543ac826f0e1a 0x2d5e1008a7a96ab))) (q (q (w 0xbb25acc2c303fd 0xb3a5adc2250586 0x18e438a4b5d8daa 0x17342af4b5f8c6e) (w 0x18dc5a44b61820e 0x2d9635c865c96c7 0x198633387590cc1 0x199e27d84f50e79)) (q (w 0x1f7e3f0875f0fbd 0x2a23f0c06901a1 0x29925b3c4170832 0x1aac4664a65868e) (w 0x200449a4b699162 0x113c22884989003 0x1aac34f894096d7 0x83449f48019002)))) (q (q (q (w 0xf9c50e4b6d8432 0x101420180a896df 0x2dce37c8a3896e3 0x137626e84d70931) (w 0x156a585c77d1615 0x1f1a2cfc59f0b3a 0x2dde1f38b758df2 0x1cfc27186cd0985)) (q (w 0x9b41cb4b798e7a 0xe5c08f8a9896f7 0x48c2af4a998732 0x2dfe08e855e96fb) (w 0x12825c0c3e7078d 0xecc2214b838096 0x2a7c38787de970b 0x2e1e30881db143e))) (q (q (w 0x1cf25c4c19f087d 0x10fa5c5c6b30e16 0xf844864b8d8802 0x2e461f3843e971f) (w 0x29ba5b5cb6b16f1 0x2de61f38b5111d2 0x260a5c9c6f30e75 0xf225cac7810f06)) (q (w 0x28725cbc5a10b46 0x17545a84b9986a6 0x2e7610a89589737 0x1eea58ac77d1629) (w 0x1dac1e24b9f8db6 0x2b5c5a443c58796 0x1ae433043cb8e16 0x2e862a3867895af)))))) (q (q (q (q (q (w 0x252409c89b1025 0x2e8e1fc885590aa 0x2e963cb847f0ac5 0x15762ae87630ac5) (w 0x19822b1c7110fb5 0x208a5d3c6f1046a 0x6ec411c80d1146 0x41c57d41bb812a)) (q (w 0x208e41180949753 0x2eae3f3870b0e6d 0x1d941b58b5d0fb5 0x2b540a683c50792) (w 0x1ebc20083390fce 0x17742ed8a40975b 0x2ec61db8442975f 0xf225d9c4010fbd))) (q (q (w 0x1d941e34bb582b6 0x2ee60fc8772976f 0x1cea5d6cbad1719 0x1f6a5ddc34d0a2e) (w 0x1ec436686d3176e 0x2efe3788660977b 0xf1a5e0c7070fb5 0xd945e1c7b1058e)) (q (w 0x1140238394978b 0x48c2ae4bc786ca 0x2f2e01087f69793 0x11c4748795073d) (w 0x13941794bcd808a 0x4a41cc4bcf89c6 0xea421e4bd18f36 0x1394017808897a7)))) (q (q (q (w 0x229444b40898fc2 0x1f86257870110de 0x7fa437c5cd0f91 0x1ec41e34bd5858a) (w 0x2f6616183c697af 0xcce1a283330151 0x2f6e28885830c39 0x1d3c1b94bdd8bce)) (q (w 0x228c44786e697bf 0x209a436c4af10da 0x2c11087ef1146 0x2f8609383988fdf) (w 0x194a5f1c7a10f75 0x1bcc1794be58e9e 0x2fa63b3868c97cf 0xc325f5c63b03fd))) (q (q (w 0xb14177430d8196 0x2fb612e8292858b 0xab25f7c7eb0c45 0x1fac21f4bf180be) (w 0x2fd62e68b5097e7 0xc723f9c7f30015 0x1d543324bf784de 0x4441c44bf98ec2)) (q (w 0x2ff63f3843e97f7 0x1f8a42ac85507ed 0x2e325ffc7950f5e 0x2b3440c4c018fce) (w 0x204c04a4acd8016 0x300e3f589209027 0x1a2a599c47f1665 0x1882602c79708fe))))) (q (q (q (q (w 0x30263f48c078bce 0x1102605c62b0ced 0x2a9a606c4070fce 0x235446483fb178a) (w 0x28f60228a3c954f 0x2bb2561c4f91585 0x10c0a14aed82da 0x2d7618a8b5c8287)) (q (w 0x9ea241c4510905 0x13ec38a427b808e 0x120622884808e2b 0x17ca242c4510909) (w 0x13e42fb45f389f2 0x190e22a86428bef 0x17d2239c44f08e5 0x11c13f45f589f2))) (q (q (w 0x9de023827684ff 0x9f213cc04704f1 0xc44513427d808e 0x4ae022812a944f) (w 0x1462096c0450259 0x10c039451989ea 0x1c6021807080e7 0xc3a571c77515c5)) (q (w 0x10445ff430f89f6 0x2d7e27d8b5e97ff 0x28625aac6b516a9 0xf408b4a198eee) (w 0x46601e8118822f 0x11e2283c4ed0a0d 0x10423d44798082 0x11f6020847c88f7)))) (q (q (q (w 0x17202dc03b00b5 0x111c22f405d8076 0x1186223846088bf 0x1c022efc4f10bbd) (w 0x13b4282470189e6 0x1c0e27987028a0b 0x148a31ac44d0c69 0xfc13245238896)) (q (w 0x98e01f826284cb 0x2a52533c3a714cd 0xd945584a958d76 0x2b3e34c8ace9563) (w 0x2b62563c03b158d 0xd0c6004ad98b1a 0x2a1e1b28a869803 0x2c72565c7971595))) (q (q (w 0xec50a4b1d8b86 0x280634e8a00942b 0x2a8a527c455149d 0x13cc3f04aa3814a) (w 0x2e1e3f58b868fc3 0x2cc255ec3651579 0x199c5b54b31807a 0x2a661d58a9896d7)) (q (w 0x2a5d6cc011759 0x1ffc00547fb8ff6 0x1ffe40880948017 0x252406c80d0129) (w 0x21d42574095902a 0x20464418522895f 0x148a40ac8850a45 0x223431a45239102)))))))) (q (q (q (q (q (q (q (w 0x218e45188628c6b 0x2252427c8a3109d 0x228c40648759146 0x202e452880a901b) (w 0x2172422c8a51089 0x22943f9485d914a 0x22064528ab28fe7 0x20a2433c8a110cd)) (q (w 0x228441848299142 0x148e45085229063 0x1fea415c89b1055 0x222c43e47fb9136) (w 0x2096445882490fb 0x252005c88b0015 0x222c25740959116 0x201e42c8806895f))) (q (q (w 0x20ba40ec8591039 0x216441a482f90b2 0x210642c8840906b 0x215a426c8591099) (w 0x115400f485790b2 0x113e227801e88ab 0x7a259c4b3003d 0x111400f445388a6)) (q (w 0x1146228801e888b 0x7a25ec4bd003d 0x26a400f4859918a 0x22164d5801e9107) (w 0x7a445c9a3003d 0x24cc00f488d929a 0x226e4df801e912b 0x7a450c9b7003d)))) (q (q (q (w 0x26ec00f48a3922e 0x23164d7801e914b 0x7a48bc965003d 0x25ec00f4933931e) (w 0x23e647c801e929b 0x130a00fc9b3003d 0x4c261401b8036 0x7600e84c28027)) (q (w 0x11e2261c8c90985 0x112423d44798892 0x11f6224847c88f7 0x11ea23cc4ef08f1) (w 0x13bc23e447b89de 0x221646a888488fb 0x1202241c4f70905 0x13dc242448189ee))) (q (q (w 0x23260238a26890b 0x1142222c8c70889 0xe442c44518092 0x220e469888290b3) (w 0x222a261c8d50985 0x22d4446488b919a 0x22564588894911b 0x228244dc8e91135)) (q (w 0x22b445148a191c2 0x229647288a49147 0x245a456c8d91189 0x230449948b59172) (w 0x245e45e894c918b 0x7a47cc8a911f1 0x27c551401f91ba 0x24ce3f38bac91bb))))) (q (q (q (q (w 0xb0c163801b1189 0x26541638013132a 0x74009824a929b 0xbcc17686eb0de2) (w 0x25ee018808492cb 0xb0416188850151 0x10045cd89e0931f 0x56425e49a387ce)) (q (w 0x1a3c3b086929353 0x26a41b683cc8d1f 0xe1a349c7b3097a 0x85449149ab86a6) (w 0xdac1e649af9216 0x168c3d986931367 0x2a40a683c48d27 0x1dd433249b794de))) (q (q (w 0x117431787529377 0x175443b87fd1022 0x1d9454249bf8ba2 0xcc41a089b6944f) (w 0x2a8e3d78a60950b 0xf1a559c05f01a1 0xd942088b9b8f5e 0x53420783c4975b)) (q (w 0x1ecc4d483c89803 0x30463b0839e981f 0x304e3d98157049d 0x30561aa83570fed) (w 0x305e0a987b3049d 0x12f24fcc77513f1 0x1dca60cc36d06d6 0x120a60dc7750c72)))) (q (q (q (w 0x30762ae855f0f2e 0x307e2bc857511f5 0x307c481857b138d 0x15bc2bd89009843) (w 0x308c3e988fa9847 0xef421782f28fa7 0x24242bd89cc9847 0x309e2b589d0984b)) (q (w 0x240a614c7b30b5d 0x30ae4fd89e30ae6 0x30b600f857911f1 0x30be484857913dd) (w 0x30c647c85731159 0x374619c7570791 0x30d6294836d0a7a 0x30de4e1857513a9))) (q (q (w 0x23fa613cc2713a9 0x6a61cc9d50af2 0x2fca61dc36d1786 0x2f5c00e4bf38686) (w 0xb0c13c4bd78586 0xe643af8799078e 0x157a61ec365072a 0x1e6c0ad8129032a)) (q (w 0xcec1d98438987f 0x2c9c08f8c3c9883 0xea462084390662 0xcf41564c3d87f6) (w 0x47c20680a900d2 0x7fc3b0839b072e 0xd94161822504d2 0x111444187f89887)))))) (q (q (q (q (q (w 0x274c46d87f8988b 0x1f41764c479362 0x1e44388868a9893 0x313610882969897) (w 0x313e277881708f9 0x314612a82030525 0x314e12c82551661 0x315600e801b1145)) (q (w 0x315e00d801d1119 0x157a62cc4750ab9 0x8ac1bc4c5b947a 0x22743804c5d86c2) (w 0x4c4624c5f812a 0x22d2630c01d0036 0x318e00e801b0026 0xa4a62bc01318ad))) (q (q (w 0x14c5984c65809a 0x1592633c1390266 0x6d409c4b399672 0x17645204c6980a6) (w 0x18ac33c4c6b8ba2 0x1e3412e869d18db 0x1ffc433847a98df 0x2a963c38aa498e3)) (q (w 0x31ce28184ff18d5 0x245a63ac35d06f1 0x260400e80130036 0x6dc0d5892098ef) (w 0x31ee083813498f3 0x21e2631c96b18c5 0x194a63ec5050fe2 0x4d263fc62b0d3a)))) (q (q (q (w 0x2e72640c03d0076 0x4c62a4b9d841a 0x320e34a89dc98ab 0xe7a630c99518c1) (w 0x321e1288c85820e 0xa3c31482510d19 0x1abc32e4c898ca6 0x11945b24c8b88ca)) (q (w 0x2d9627e860888cb 0x2252646c40515a9 0x24e4009801d0036 0x112c2268752991f) (w 0x13cc27887c49923 0x325641181be9927 0x325e0bc817b0f91 0x109a566cacd0231))) (q (q (w 0xa5a64cc3270366 0x182264dc04d004e 0x1dca64ec4ed09e2 0x4da64fc45308aa) (w 0x19e2650c03d0076 0x1641494ca38c66 0x3ac07e88f8994b 0xa3c0118294994f)) (q (w 0x32ae0d981389953 0x6040994cad80a6 0xde2658c1a5195f 0x194a659c35d0742) (w 0xfcc4074cb5840e 0x6940c34cb787ea 0x32dc598880f0bb2 0x32ee28886229973))))) (q (q (q (q (w 0x32f602981a90271 0xe5a65fc325052d 0x33061ae83a1080e 0x20c2744cc38f2a) (w 0x331e0d68132998b 0x332614b81e30529 0x332e0268217052d 0x1ffa666c63b0cc9)) (q (w 0x209c1114ccf8366 0xe1462983868447 0x80c12a828e99a3 0x221e026888699a7) (w 0xe842218c8d0879 0x22cc4a58a40991b 0x18bc65a4cd592a2 0x2bde57b88ba996b))) (q (q (w 0x335e27684f10c05 0x16ea66cc0590925 0x16424845bb90e6 0x694086813690e7) (w 0x337605b813899b7 0x25466fc83f0655 0x338e06c875299c3 0x3322672c119026d)) (q (w 0x2543f9883f0656 0x8fc1bc4ce7901e 0x9cc3464ce98eee 0x1acc675c7990c7e) (w 0x33be1c0829499db 0x33c645589151481 0x33ce438862f0fed 0x33d638387ab0fb1)))) (q (q (q (w 0x19e2111cb4f0445 0x18b43284cf78e9a 0x33ee17e87e099f3 0x33f618182fd051d) (w 0x33fe0bb81830c09 0x28c2680c62d13f9 0x18dc50c4a318682 0x249407588a49a07)) (q (w 0x341e36387529a0b 0x3426093852d1511 0x342e48880fd122d 0x341649280fd1a09) (w 0x2862686c2431119 0x8fc5df4d0f8c76 0x344e18c82769a23 0x110a4fec6e513f9))) (q (q (w 0x17543e24d158686 0x1e243e44d178f0e 0x346e3d08d1987da 0xaaa68ec25d0529) (w 0x143c5c94d1f8bce 0x4441c54b93868a 0xd641ad87f29a43 0x43c08587f89a47)) (q (w 0xd9c1b4844e9a4b 0x34a616681fe9a4f 0x34ae3cd8123147d 0x34b628e851f1195) (w 0x34be1ae83a50735 0x2b7a680c6df1a01 0x2dc41cb839904ea 0x1d2c3e34adf8752))))))) (q (q (q (q (q (q (w 0x34ce02681389a63 0x34d62e1850d0c4d 0x14f469bc03508e5 0x34ee28884a29a73) (w 0x11e269ec18b0255 0x2d843024817902e 0x96c40b4d3f8266 0x21c240bc6770cea)) (q (w 0x2a6a6a0c47910ce 0x8c450b4a9b86ca 0xd4c1f683869a87 0x2b761a58adc9a8b) (w 0xf226a3c1f7059d 0x2f626a4c36d02a2 0x8741b94bd986d6 0x351e1888d469a97))) (q (q (w 0x11e26a6c50909d1 0x12fa6a7c7f310ca 0x2cb26a8c22d0482 0x1982596c3610746) (w 0x2fea6a9c4710066 0x6dc2134d5584ba 0x356622e88609aaf 0x153a6adc4770ce9)) (q (w 0xa2c09c4d5d88ea 0x31fe10a8c7e9abf 0x15b459587510a95 0x1ea43e24d618222) (w 0x359631e87729ac7 0x15726b3c74d0ce9 0x1ea45204d69820e 0x35b6292853c9ad7)))) (q (q (q (w 0x1e9c6b54d6f8b62 0x35c62e686089ad7 0x156c0cc80db0255 0x34c3f94d738ac2) (w 0x84c1028b309aeb 0x1e3412e8aef0712 0x1eea6bbc05906a6 0x6b45124d798e8e)) (q (w 0xac01982b29af7 0xfbc1f88a409afb 0x360610a86589aff 0x10e26c1cd790ca1) (w 0x1f826c2c3e7033e 0x16cc4384d878b2a 0xfb43c48a729b13 0x363669183889b17))) (q (q (w 0x81c1938b31101e 0xfa41498295042e 0x33bc09b4d8f87d6 0x36463a8854c99df) (w 0xe226c9cd23101d 0x15c423b854d0ea2 0x4aa6cac78d0222 0xa0c09a4d978332)) (q (w 0x96412a87f89b33 0x366e23b854e8ff3 0x15226cec33f0e6d 0x2c43044d9f99ee) (w 0x66c3ed4da1816a 0x368e38587910fb2 0x1f6255bc775156d 0x34aa6d2c5e70fca))))) (q (q (q (q (w 0x1ab45b14d2b88fe 0x369e0cf813296c7 0x2b4e5c58da315a5 0x1bc411a87750cbd) (w 0x144439e4da98c6e 0x15fc1554dab8fd6 0x36be0e080a89b5b 0x1a326d8c33f15fd)) (q (w 0xaba6d9c7050c7a 0x30126dac349075a 0x36ba6dbc7050c7a 0x1ab46814daf839e) (w 0x36e610587f69a07 0x36ee17e82f90ced 0x181405d81850ffd 0x51a6dec2fb0c16))) (q (q (w 0x1f6a6dfc3ab023e 0x117a389c7130812 0x2d3e5a78dc190b6 0x14f422b8bdf0ca9) (w 0x370e3838a7897bf 0x180a56fc79915bd 0x1c4a6e2c5b50ba2 0x160451f47138f22)) (q (w 0xe726e3c1230f36 0xcd45b880a9023e 0x33ca1cec3b3068e 0x1e9c3a94cf38c5a) (w 0x18126e4c8711022 0x16d62da8dcb8ba2 0x373610a835706e5 0x373e3f384070875)))) (q (q (q (w 0xb126cccd990711 0x4c0824dd18dd6 0x3742d74dd38036 0xc5c0ff452f8a5e) (w 0x15dc09c43178626 0x29b41ca4dd580b2 0x247648e8c54872b 0xaca536c35f0791)) (q (w 0x92a62ac2af018e 0x11426ebc00f0032 0x1a042414dd986ce 0xd9c139839a8d03) (w 0x178c3d687dc9bb7 0x377e02781389bbb 0x37526f0c1910259 0x1b415b4de3836e))) (q (q (w 0x379e03782b69bcb 0x1c526f4c1250731 0x13e43ec46cd8d9a 0x37a40544deb89f6) (w 0x1d4a6f4c36916e2 0x17643e44ded8c52 0x1e2465b880f1bdf 0x37ce38787da9be3)) (q (w 0xfec21d4df58812 0x52e2cc814a9bef 0x113a2ccc313059d 0x10e26fcc53d01de) (w 0x21e42824dfb9b5e 0x37fe02582b69bfb 0x380645080eb1245 0xada531c36114c5)))))) (q (q (q (q (q (w 0x38160338e038476 0x1e141f786ff0f8d 0x64459d82ce9c0f 0xcec1a380a9136e) (w 0xe5c13682691bf6 0x2cee1b283fb0732 0x15326f0c0e11bc1 0x8cc15b4cf799ee)) (q (w 0x382e19e805f1c13 0x3836157802d0569 0x105e1368417072d 0x383e0d685b90c15) (w 0x384602280470735 0x23d2709c7a10f89 0x116c4654e1587aa 0x140c24a4e1788b2))) (q (q (w 0x1a6c3158b289c33 0x386e28186089653 0x387629681270ac9 0x1a32636c69b18d9) (w 0xada70fc63f04d6 0x1152710c34700be 0x388e29e803501b6 0xd94136840d072d)) (q (w 0x315403982b29c4b 0x2dc45e880a88567 0x26c0398a6698ab 0x120602484809c4f) (w 0xaba0cbce11032d 0x9b419a8e27005a 0x3b445a4e2794ce 0x17446a04e2981fe)))) (q (q (q (w 0x1e6c6f04d418baa 0x2fc61198bf09c57 0x38b61fd8365072d 0x197a717c3471bc9) (w 0x1532718c7610eaa 0x16641e64d679ace 0x6400784c1181e 0xb3a2ccc15906da)) (q (w 0x303e1fe83cd03e2 0x15562ac85550935 0x344274816902b5 0xb417082e70792) (w 0xb603d800f006e 0x5a6315869b0ca5 0x278400e801b1135 0x116c10e86549c67))) (q (q (w 0x16f42e1801c9c6b 0x38e612e8d949c6f 0x331e088856d198d 0x1c25dbc75f176d) (w 0xb1c1e64e3b8192 0x38fe16083c69c7b 0x364e029804d1b25 0x38ca720c1f704f1)) (q (w 0xb12719c9e10026 0x12424142c5845a 0x121602484848907 0x1a024bdc4e112f5) (w 0x254c62b4681808e 0x312e31e8c4a98af 0x36da653c0f3194d 0x1e6c70e4db78d66))))) (q (q (q (q (w 0x237604c88dc9c3b 0x1192627c041189d 0x18dc64544658dde 0x34a61b58d289917) (w 0x369258bc637162d 0x1e5420b4da58f26 0x37d63f38df4882f 0x2fc2702c6bd1c09)) (q (w 0x1ecc2cc4bf1867a 0xb1637682c48b33 0x36c21e5c7910795 0xe9c7134db18de6) (w 0x2b462c38ad09c4f 0x310a5ebc36b17ad 0x246c6784c438756 0x34b62258d2c99e3))) (q (q (w 0x2d3a596c0191659 0x1ab46d44b4f888e 0x37a600a8de89b53 0x37e259dc3a71675) (w 0x1db47114df98ef2 0x35062788d409c47 0x31aa6b3c78b1acd 0x21646224c6b89e2)) (q (w 0x32c62bc8cb0988b 0x34925d7c4f1175d 0x1e3c6904d25807a 0x35863c78d609a43) (w 0x27fa3fcc03f0ff1 0x13c463949ff8f1e 0x385e2238e1698e7 0x364a721c577167d)))) (q (q (q (w 0x32746de4d938076 0x26fe27889be9b7b 0x391627b84fb0d1d 0x391e02380490d1d) (w 0x1662694c6411a51 0x1e6c5684599802a 0x310e00b8c4295a3 0x388a596c0171659)) (q (w 0x11246a04e238eb2 0x390e02a8e429a83 0x30a24dfcc91137d 0x1b4c1e74e4982a6) (w 0x1c1436c43cf8f62 0x2cc2369c2c70dd6 0xd6410b83270646 0x28741c58aef052a))) (q (q (w 0x392e12e878d00b2 0xe226a2c7891a89 0x39361a9878d04ba 0x392a727c5251ae5) (w 0x9743c680591b1e 0x31363548c4c9b1f 0xdac31f822516b1 0x392e5608a1c96b3)) (q (w 0xe620dec8230379 0x8143fb48238752 0x16409b4e518426 0x395634e89fc9ca7) (w 0x395e4f983ed130d 0x2f8a5bfc52d16fd 0x54c1e44e598b62 0xb041764e5b8f66))))))))) (q (q (q (q (q (q (q (q (w 0x1bac2e08c769cbb 0x3b448b4e5f89c6 0x5c472f82f30586 0x197a72fc0ff0686) (w 0x1ec44d94e618dd2 0x397c1ef89469367 0x2f0272fc10112be 0x1d9c3ee4bc18f56)) (q (w 0x10f41a68a9e9cc7 0x1644be4e658886 0xff416583c69ccf 0x39ae04a889c9cd3) (w 0x4da736c6e50f75 0x39c60da8e6f80a6 0x39ce3e483050f89 0x257a73ac3df12bd))) (q (q (w 0x251c1ef8e778202 0x39ee07a83b69cf3 0x2d4273ec2cd1365 0x3a062e68e7f87ce) (w 0x3a0e37986eb18ed 0x1f40b98a0902a6 0x397c45e898114de 0x245a72fce790686)) (q (w 0x3fc07683b716b6 0xb0c1e24e8581ea 0x204076816b122e 0x10e473b836f1d0a) (w 0x397e73c83431cbe 0x54c0b38e8305e5 0x397a73bc2c1078a 0x136439b4e7982ca)))) (q (q (q (w 0x1ebc6fa4e838e7a 0x5740758d0a9d0b 0x39e41e282c91cea 0x2b546d78e77128e) (w 0x397c4c088bd0382 0x39de3b58df49a17 0x397c0e78a6f1a15 0xf12685c8bd1302)) (q (w 0x10045cd4e5f87fa 0x39e65f283729737 0x54c3d98c191551 0x1d343e185489553) (w 0x15bc50e86790cf6 0x1a8c12e84770f1e 0x2cfe02b8b3e9d0f 0x3a2623185c90a79))) (q (q (w 0x72745c16d0a79 0x1bcc4b24e8d8dea 0x64c054496585e6 0x7432089b3062e) (w 0x8945ad8c490106 0x5c0088aa906d6 0xbac36c4c498586 0x2af420d83170636)) (q (w 0x19044d987b10326 0x1f400e8a6f0fea 0x44554836b0106 0x394a175c2c3002e) (w 0xf5447843178222 0x2caa748c1b71d1f 0x1bb47464e9386a6 0x26cc2e4801c9d1b))))) (q (q (q (q (w 0x5c0088aa902e6 0x3a442134e958586 0x3a5e3d08aa49d23 0x2c0e11686f51605) (w 0xccc624cc4912c9 0xbac00b80111552 0xb0c1e383cd0326 0x2bd44b94e9986d6)) (q (w 0xf544b8895f1256 0x8b474682f49d37 0x4041868c489d3b 0x4455482c305d6) (w 0xefc74c4c49802e 0x4041758c491d2a 0x1b6c1008652877f 0x2a82624c2f305da))) (q (q (w 0x2a8600b8b5b067a 0x534550810112c9 0x2f5c04182c3078a 0x5c0088aa9077e) (w 0xf140a683331d2b 0xefe1618017077e 0x2f5a5acc26b16b1 0x44554808305d6)) (q (w 0x13343f042eb802e 0x3a6631f81fe97af 0xe125b0cb610f91 0x5ca74fc74f0e86) (w 0x1e1c4b64ea189c6 0xbb411589649d47 0xb0c5428b5905d6 0x259600b80111552)))) (q (q (q (w 0xa4618182fd0521 0xe0e1c587450705 0x4455486eb0039 0xccc179438b802e) (w 0x744d9814d0716 0x4455482c305d6 0xa0474d438b802e 0x267457a89769367)) (q (w 0x80411589b31336 0x2aa416182eb1d3a 0x26ce00b831f0022 0xbac4d986f305e9) (w 0x26ce74a838b0586 0x534554c33317cd 0x5c16182eb078a 0xb0c5f34e958716))) (q (q (w 0x8ac1ea892a9d37 0x26cc49786f305ea 0x26ce17582c30716 0x2a8417a814d1d41) (w 0x3a6c18689b3044a 0x5c16182eb1d2a 0x2a145f349b38716 0x5c16182eb1366)) (q (w 0x300455449b38716 0xb0c175838b1366 0x50c68a42eb802e 0xeb452d86bf0e4a) (w 0x16e448e438b9b6a 0x7640e589d51367 0x2a8625c84bb0962 0xef44ea81731365)))))) (q (q (q (q (q (w 0x13e4258843f0c46 0x16c425c84bb09ea 0x26ce3cb8b38877b 0x4dc083811113a2) (w 0x2a8447f80590af6 0x13e427d83bd033e 0x40448e4b3989ee 0xf6c600c96b17cf)) (q (w 0x2ce44ca8e9587aa 0x12ec25887a10f76 0x391435989c30972 0x1e446f54b3993ba) (w 0x2ce44f087af1bd7 0xa0413b8e450e4a 0x26044ee86db014e 0x1bdc17482e50586))) (q (q (w 0x2ce625d84b10c8a 0x12e425d84b11d29 0x1f9c74dc9951d2b 0x29cc080896a9d3b) (w 0x12ec25885b9123a 0x23fa750c7830972 0x15740e689d10222 0x13dc27a84f90c3e)) (q (w 0x3f44424ea5820e 0x3aa60b981511d4f 0x3aa430d8ea50705 0xf541ed896b123a) (w 0x3a844ea87eb132a 0x16c425c84bb0962 0x221230dc7a10f76 0x5cc0a88ea181fe)))) (q (q (q (w 0x27443cb8a1a9d4b 0x12c09b81070222 0x2a8415b88ff1872 0x2474752819f086e) (w 0x26543f589d50b72 0x1eec2d8861b07da 0x12e425d84f90962 0x1e84722825109ee)) (q (w 0x13d439e8e9d13c2 0x2ce449c86b509f6 0xb0c17382e505d2 0x12ec25886450dee) (w 0x186e4c089dd0db6 0x1bc43568d471c89 0x3a9c48e4a1b8976 0x26541e483db01ba))) (q (q (w 0x25ac1bc8cb3071e 0x24e43538653042a 0x9c431487590ece 0x12ec2588e450d16) (w 0x1e641b284f70972 0x2d14149438f89f6 0x4dc4b58215020e 0x23fc1d0857b00b2)) (q (w 0xfec0cf8aa10876 0x1eec74a8995077a 0x1c9435a89c31272 0x1e841c786970d66) (w 0xd943cc8bff13c2 0x1b6c27c84fb0c36 0xb9417382c313b2 0x277450d86f705d2))))) (q (q (q (q (w 0x24e21c7c4bb0962 0xe841d3896b18fe 0x276474a89951bee 0x286e08483888c37) (w 0x23fc5a78b3986b6 0x1eec26683bd1542 0x9743c688d10f42 0x13e427d8bb2968b)) (q (w 0x32d410b8b449767 0x1b042438acf0ca2 0x1a5c4ec862b0cd2 0x2d1649c8bb313c2) (w 0x44429187fb1b91 0x23fc61b81330212 0x24740cf8aa103a6 0x11641f083bd0b2e))) (q (q (w 0x194471a87bb0416 0x25ac1a98753159e 0x2d1435f838b1386 0x12c45d989e10f42) (w 0x234427584b90976 0x276431582e9134e 0x26043c688c90d2e 0x1bc439286690c36)) (q (w 0xef636d82e705ca 0x3bc2cbc1031109 0xe3c1de8e9a968b 0x1c60158070877b) (w 0x24e26a3c3d512d5 0x30e463f81391bfe 0x67c21b8aa111fe 0xf842d8891d1d4a)))) (q (q (q (w 0x1e845a2896b0f76 0x3a6c3f387eb13c2 0x1bc44ec83bd0cce 0xb0c17382e505d2) (w 0x1b6c25c84bb0962 0xf8c60042e5871e 0x12e425d84b107be 0x24740e9862285cf)) (q (w 0x12c43dd83e30b62 0x12e425d84f509f2 0xb9c4a9438f8f42 0x3912172c2e505cf) (w 0x1ef420d43bd8d6a 0x1aec11c8db49803 0xa8414e86669bff 0x3a761ec89528ccf))) (q (q (w 0x3a964ee82711301 0x1ddc753c3ad142d 0xf7c4b58ea98472 0x254c25d84b10dee) (w 0x3aac74e89949d57 0xf544ca4e9d9272 0x310447f4eab8fce 0x11740b381091d5b)) (q (w 0x804105821d05da 0xdcc757c9a711a2 0xcfc4d384eb10ee 0x16cc1ea89951272) (w 0xd4c3d087bb0b6e 0xf8448e82e5078a 0x3a7437889d90db6 0x3ac625884b90976))))))) (q (q (q (q (q (q (w 0x270c24e80671109 0x2774352845716b2 0x13d456786530cae 0x4447564eb389ee) (w 0x3abc176881502ce 0x1d4c06c8eb30402 0xf140a88eb10c5a 0xd4c539838907ce)) (q (w 0x1c9449c833f05ca 0x12c425d83e1123a 0x26543f589d50b66 0x27843d087bb07aa) (w 0x3a7437889d91d56 0x3122755c6db0972 0xf14315869902ce 0xe9c1fd89dd0872))) (q (q (w 0x3aac4c04c4984e2 0xf844ca891d1892 0xb9425d84b107aa 0x276425c8939067e) (w 0x31261288e9d0de2 0x285c3ab816b0799 0x350a755c35f075a 0x1ebc20d8ead8746)) (q (w 0x2941e683c50eae 0x5ac20dc35f014e 0x106a755c2311d56 0x3c014815b1506) (w 0x2741768eab14e2 0xcfc11884b9014a 0x1e0c75240298e4a 0x24e4624841b8efe)))) (q (q (q (w 0x3124014896a9893 0xa649c8e9d05ca 0x2744624c79b0555 0x31d4531827e9d4b) (w 0xa6c33380a70ef2 0x13ec27a873d0d6a 0x10ec4ca4c75867e 0x260453983e71d2a)) (q (w 0xcfc333841b04a2 0x199e20387de8837 0x31d44b5861b0835 0xa439e86b513ba) (w 0xcfc36d84f509f6 0xa674e86f11272 0x13ec3d08bff13c1 0x544442441b89f2))) (q (q (w 0x7fc3b383cc8c37 0x3b40b5888506d6 0x25ac1f0891d0102 0xbb474a89950716) (w 0x12ec2588acf0402 0xef44ee833f0db6 0x12e401486f113b2 0xa617289391d3a)) (q (w 0xa4a0b5c7e71765 0x2f24613438b842a 0x29ce37882e6877b 0x2f2625883db17cd) (w 0x309e39e83430ded 0x309a63acacf13b1 0x12ec27a84b109f6 0x2f9e2dc8be6984f))))) (q (q (q (q (w 0x31d410a896b0f76 0x1e8425c84bb0962 0x29c263ac9d913aa 0x32cc13b80110202) (w 0x80410a896b0ef2 0x3a5614080a7013a 0x1e5c1e389a313a1 0x7ec0fc868b0ebe)) (q (w 0x13dc05384fb04ee 0x29e722877d0502 0x1e6434586290ca5 0x27747228e95014e) (w 0x27844ea86f718ea 0x309c39687e70fd6 0x29cc4ec86a71d36 0x13dc25d84b109f6))) (q (q (w 0x29e01482e50db6 0x385c48e80d31d41 0x1eec31685b90b66 0x3a5465a86530cb2) (w 0x12e425d84b113aa 0x7ee4e188d109d6 0x67c5508b0d11fd 0x16c430e86230ace)) (q (w 0x106c27a84f90f76 0x7ee4e1841b03f6 0x1cb627c84fb0ccd 0x25aa0fdc27303f5) (w 0x194c10082151966 0x7ec34a86290eb2 0x13dc27d86b30f32 0x1de465941fb8d2e)))) (q (q (q (w 0x31fc567896b0402 0x18720fdc1fb13ba 0x1e843dd85b10b12 0x2752613c4f509f2) (w 0x12c461387bb17ce 0x27843d084b90976 0x1b0463f896b1766 0x2f9e4ec828113ba)) (q (w 0x8045a28e951d31 0x309e10a896b06be 0x67c4e8831711fd 0x188c2be858b0ace) (w 0xc5e27a84f90c3a 0x21dc4268a7b07c9 0x194c32c862d08b2 0x10744d384eb184e))) (q (q (w 0x1c940fd898105a2 0xa434b82e50e52 0x29c35989c30db6 0xc5c4ea85b90b66) (w 0x26043d087bb0b62 0xa4394872503f6 0x1acc4e186db05ca 0x2ecc4f041fb814e)) (q (w 0x12c437b8be703f6 0x29c39289d90976 0x1592014c6db0052 0xb4437b40a7820e) (w 0x29cc0148e9a83f7 0xb961fd843c8053 0x12c41f1891d0396 0xef218bc4b90976)))))) (q (q (q (q (q (w 0xef627b84f90ace 0x17545528d850c09 0x29ce27b8dc68def 0xf9c37b8aa10871) (w 0x274437bc7a1154a 0x1cc43f389e114e6 0xef61de89d50752 0xd0c4a983a9062d)) (q (w 0x13d427d83bd0e76 0xc5c4a943bd8052 0xef43f5873b0686 0xa427a84fb0752) (w 0x16416e8296862f 0x1b944ec86b91386 0x1cb44f0831f071e 0x1a5c3f5834312a6))) (q (q (w 0x1fac39d831711fe 0xef627a802909f6 0x13e42b385731d49 0x2bec4e1472d89ee) (w 0xaac2b2857f020e 0x1e6c27b84f90a4a 0x1cc64ca831711fe 0x13e427d87e70ccd)) (q (w 0x31a465888548ccf 0x3a5c73988d109d6 0x199c4f085d50836 0x275439889d10f02) (w 0xc5c47f872d077a 0x26ca18bc99506f6 0xe1c4ee8251020e 0x13e427d8a1d070a)))) (q (q (q (w 0x16447f43bd89ee 0x25ac35c8ae71386 0x804108820d13b2 0xc7c34b828f052a) (w 0x247220dc34312a6 0xf8c47f866781e6 0xf7c626805912d6 0x1ab435989d91386)) (q (w 0x254c20d825d13ba 0x12ec258831f0686 0x72c5da472d8972 0xf9c34a84390ece) (w 0x34c4e883bd0f2e 0xebc69187f30dee 0x16402b88ff1be2 0x12e405284fb00a2))) (q (q (w 0x269c46884f709d6 0x254a398c35f0f42 0x285c0738885047a 0x18a43ac863f13fa) (w 0x1bdc4e887970d2a 0x26ce27b84fb075e 0x13ec34a863f1689 0x2f2c2394a7389ee)) (q (w 0x247474587ff0a3e 0x35ec1e48e710a96 0x16442ea89a30222 0x1d8c3af879713a2) (w 0x23fc66d8a730eaa 0x12c41af87311366 0x234427584b90976 0x27844c08783134e))))) (q (q (q (q (w 0x30dc4e189d902d6 0x2cbc4b547318bf2 0x1ab435989d90e62 0x95412e825913ba) (w 0x260434b872d04a2 0x1bda398c995062e 0x2cbc4ec46f7875e 0x151433c49a38d5a)) (q (w 0x276431587531367 0x277474389c30d72 0x25ac1a983891346 0x1a5c3c1856b0dee) (w 0x1cb40b589e10f42 0x16042ae46f7932a 0x13e41a98389020e 0x15924d1c78309ee))) (q (q (w 0x13dc27c87550eb6 0x254c0f882f294e7 0xcc1f18085110a 0x3cc0738a17123a) (w 0x27425d84b114e6 0x10e2539c3af0972 0x41c1c183e70276 0x268c4b583af14e6)) (q (w 0x1cb401486f713a2 0x1bde4ca83171302 0xfcc1fa8d930269 0x269c27583890706) (w 0x83c6348ce08e5b 0x268e46884eb1952 0x276402c86b91385 0x2cc4101820719ce)))) (q (q (q (w 0x1a5c4d388d109d6 0x268c6348109021a 0x1cb41f9810d1347 0x1a5c4ca816b13c2) (w 0x2a863728ace94e7 0x20e44ee89d90656 0x270c40686b30d72 0xa4c147805900a6)) (q (w 0x234427583f314e6 0x17e461c872d021a 0x26543c1816b13c2 0x23fc18b89810d2e) (w 0x268c14948d18dee 0x1a5c4d384eb1b26 0x1644e144eb821a 0xbf44ee82950d66))) (q (q (w 0x1f1c1de84eb0dfe 0x30e439689d111a2 0x1e8437b88ff0bf2 0x26043c1816b13c2) (w 0x44434b8995062e 0x1bdc47f8c390e5a 0x26540b589e10e62 0x17e418b89810f06)) (q (w 0x277412e841a82d7 0x27821dec9810d5a 0x2bd44ee8deb071e 0xef44ec86e50422) (w 0x254c18f87eb1302 0x974641438f8686 0x1d9c27b84fb04a2 0x26041c7841b0ebe)))))))) (q (q (q (q (q (q (q (w 0x5ac4ea87eb0e76 0xa427a84fb062e 0x298c2cb416b932a 0xc5e1d6877901de) (w 0x22144c7822505dd 0x27646a80a5013a 0x296119802f05ed 0x27407683e11239)) (q (w 0x12e425d84b1014a 0xc5c4b583df12a6 0x24e41a48939132a 0x276014899502d6) (w 0x8ac11e861b0789 0x12e45e4416b85c2 0x9741c143178976 0xc5e18b809c871f))) (q (q (w 0x351a1dec1b91005 0x2c4204ec09d062e 0xf6c33343178f36 0x265425c84bb0962) (w 0x26541ea896b0686 0x13d427d87390686 0x199a20dc09d0052 0x12c41ef896b07c6)) (q (w 0x106c4a984b90976 0x13ae3b485648837 0x27439a87eb1d35 0x13de01484f509f6) (w 0x5ac3f183b91669 0x25ac3d7891d17fe 0x355c1f383d507b6 0xd0c19f89950fda)))) (q (q (q (w 0x12ec27c84b109f6 0x275447f831f0972 0x1cd439c84f705ce 0x13ec27a8029013a) (w 0x41c2a740298836 0x5ae0fb8276813b 0x39e2173c62f03d9 0x72c21c441b842a)) (q (w 0x38ac1ca44b18752 0x303c1e444b9872e 0x13d63fc83888977 0xab227bc4770a91) (w 0x20b410f44f980e6 0x1324304400b8016 0x1d141b944fb8c0a 0x15fc4fc4597842a))) (q (q (w 0x18f43d886d28c37 0x17042e48c610ccf 0xf841ef89131292 0x1bde2d387728da7) (w 0x39c409b81a519cd 0x37c1b589168e5b 0x32406782b48e63 0x221601a853c905b)) (q (w 0x2346119802b0561 0x23561f083d51225 0x184233850b0945 0x119e1ea8aac80c3) (w 0x23fe041803305d9 0x2d1a49cc3df12b9 0x2ada4a9c7af06d6 0x2a24b5c6370de2))))) (q (q (q (q (w 0xa453740a98052 0x263e0148abc9303 0x287a4cac0291521 0xa456a49a38052) (w 0xcce0148332934f 0x2de24e1c0291531 0xa449949d18052 0x27560148b869267)) (q (w 0x1fd24ecc029153d 0xa45b347f58052 0xc36014830c93bb 0x30f24f0c02916e1) (w 0xa400e4a1f8052 0x26de01489b6803b 0x310a537c0291509 0xa45934a738052))) (q (q (w 0x2a460148c3a950b 0x4a00dc0290035 0xa464640138052 0x2a7e0148adc9533) (w 0x36ba556c02915bd 0xa45694abd8052 0x2b560148c5495a7 0x2cea56ec0291bd1)) (q (w 0xa46e94adf8052 0xe76014839c95eb 0xefa588c0291bf5 0xa471b43bf8052) (w 0x2cd60148e64964f 0x299259dc0291d19 0xa44b24a658052 0x2aa60148aa892cb)))) (q (q (q (w 0x186a014c02905d5 0x186e2e282eb8a4a 0x177e30585950bbd 0x7a5a2cd970ab5) (w 0x11c44514b4786da 0x2db45ce892896cf 0x247c3c5892496db 0x2de6385868c96e3)) (q (w 0xf2213bc1ef04ed 0xf9c1ca4b879bc2 0x60409b4b9d84a2 0x11402485609767) (w 0x2f263be8b3c976b 0x222a5e5c3650ee5 0x3fc71d4be7803a 0x15fc23f849f0932))) (q (q (w 0x2f2a5ffc4690d5e 0x18dc2928c0f8f5e 0xf544ce899712ee 0x1e043bf8bc90ef6) (w 0x4da613c7750f06 0x165c4cd4c37820e 0x24ba613cc2707aa 0x1cd2613cc2707aa)) (q (w 0x65a61cc70b0d66 0x1bd4330419784e6 0x18ec3b94c3b88de 0x165e2cb89f2987b) (w 0x27a40978b0b17fe 0x1df41f089270f02 0x1dd431b8bca97ff 0xfec1b28c849797)))))) (q (q (q (q (q (w 0xa4c12882f90e5a 0xf7c71a8dcd052e 0x1645e589f3042a 0x1dec5ff89cd0d56) (w 0x239c613841d0e86 0x2c2c58a89df137a 0x14940978c2f13de 0x1cb63be878113d2)) (q (w 0x904237801b1135 0xefc1fd8c17178a 0x24e4378865f0cba 0x2c2c58a8c270d5a) (w 0x165c3be83e1124e 0x1df439687670eae 0x7400988a48b2f 0x1c2c53c472d8036))) (q (q (w 0x7422749ef8fce 0x2ffe2618bcb8036 0x2e52617c47108de 0x14143014c4393de) (w 0x31564f78c26989b 0x165c3c18c271a16 0x28845e68abc98eb 0x256c3f38df506ca)) (q (w 0x31d44c4840707be 0x1dfc613877d0ef6 0x24425e6c5970f06 0x165c3c183e118aa) (w 0xf844924c55979a 0x1dfc5e68c5518eb 0x31560098244979b 0x320e35586a71391)))) (q (q (q (w 0x2f32642c2010525 0x7a2cbc5970f5e 0x2f3600d8013003a 0x4c00d801d1159) (w 0x29e46ee8711191b 0x1dec5ca89e7080e 0x1c463f487810efe 0x2c7253cc5830c49)) (q (w 0xd044c74b1d8afa 0x38cc5e28938931f 0x27a458a86210bc2 0x10fa658c77d0f02) (w 0x74c4748939131e 0x165c61387eb162a 0xf8449383fb0efa 0x263e3be8b15184e))) (q (q (w 0x74c2e28b1d1961 0x1e044f4857d0fd6 0xf8449383fb0efa 0x309c4c7877d162a) (w 0x1004555498f8b2e 0x31ec2b24b1d8fd2 0x2aac62189e69963 0x263c3c0877f0fd2)) (q (w 0x2a2621cc270b2e 0x22f42f389a31422 0x101c2058409172a 0x165c4c787e91886) (w 0x1c424d1c783184e 0x263c4d18b1d0b86 0x263c3d78c270b2e 0x6c22882aa8b2f))))) (q (q (q (q (w 0x170c2be8b270026 0x25043d789ee8e23 0x309c3c1892d0efe 0x165e3be85971286) (w 0x3a224c7c3691bb1 0x38b24d1c5250afe 0x2c2c138877b074e 0x2c2e58a8bc90b2e)) (q (w 0xe7a58ecc2f0cc5 0x123a593c41106ca 0x155c7114b95899a 0x1a3c34686d3164e) (w 0x1ad43858e4719d6 0x26744cb897704e2 0x1dfc3c0878307aa 0x155e58585970ef6))) (q (q (w 0x9c43488e0d131d 0x1dac4f746d38ede 0x9c420383a7072e 0x24424c7c5970ef6) (w 0xf844c78c279a16 0x263e3c185571616 0x2c2e3bf878113cd 0xe9c56f80471c59)) (q (w 0x26243bd8c7515bf 0x1dfc2cb85570f06 0xf544cb4557931e 0x263e5f48da48b2f) (w 0x1a3a5f4c20b08b9 0x1c42621c6b50e16 0x1ad44c747118b7a 0x1714604498f8e16)))) (q (q (q (w 0x1f72604c57d03a6 0x3944624c758bda 0x1ae03580a899c3 0xf9c37c85cd0fbd) (w 0x342e60d8c2e99cf 0x270e70889dd1385 0x1cda4eec2730d21 0x7445040cf819e)) (q (w 0x23e26a3c0130036 0x9bc0544d858036 0x1eb42f687d89b2f 0x367635a8d9c9b4b) (w 0x12526d7c1231535 0x7140544dd389fa 0x9044dd4dd983aa 0x1ebc6a44ddd88e2))) (q (q (w 0x37ae2f880a89bd3 0x31d22b1c7ab0ac5 0x9c41ce4c758f5a 0x37ee28a8b8a873b) (w 0x1dec5e483a91535 0x1e044f48b150246 0x2c563be85571212 0x123a5e4c5571c29)) (q (w 0x1840094e0d89fa 0x9cc2f884530152 0x312c295804704ea 0x34243578af9174a) (w 0x186091847f15a2 0x2312568c0c90e71 0x10441df8de901e2 0xf544bb88d508ce))))))) (q (q (q (q (q (q (w 0x2e965e48b150f06 0x2f26009801d1b09 0x37a4625c0ff11f1 0xf7c47588ef12ca) (w 0x155c479840707c2 0x25965d28b150f06 0x247c4aa81cb143d 0x2c526c2c3e107be)) (q (w 0x208c3b58ba513de 0x1e043bd8d850246 0x101c4b283a9178e 0x309a4b2cb15174a) (w 0x25945d2878307c2 0x1862c3806092cb 0x371c4f7c0f908a1 0x36166f587dc962b))) (q (q (w 0x36ba6f4c20b0fe5 0x1dec5d28daf8752 0x1e0c4c48557120e 0x155e4b28b0b0efe) (w 0x25962ab8ea312e9 0x2c2e0778103193d 0x27720cbc019032d 0x149c72449dd8c7e)) (q (w 0x39cc3f087c4974b 0xf541ec89449bd7 0x376e3cc8dda9c23 0x22b270ac3db121d) (w 0x13bc6384e2b801a 0x386e0d88e1a98e3 0x248271bc7a10f8d 0xf6c4934e4587b6)))) (q (q (q (w 0x3a261ed88a29ccb 0x3a3607380f71189 0xe7c1e3831104f1 0x3a661e9890c9d2b) (w 0x3a6e1cf81f7078d 0x153a035c04300d5 0x246274ec03d0082 0x3a8e4928ea188ee)) (q (w 0x152274ace9b1d29 0x112422589ad0baa 0x3a966d082969d37 0xe5c720c3111c81) (w 0xbda755c365078e 0x247a757c6f10666 0x1bec6394eb181e6 0x1d1c3df86769d67))) (q (q (w 0x33860788ce08f7f 0x1d343e48b9d0cf1 0x22b25cec5490e92 0x22b275ac0e701ee) (w 0x7a75bc227046e 0xab275cc0f101ca 0xcf40544ebb84da 0x3af611282ad065e)) (q (w 0x182a75fc1e30cf1 0xd9474a4ec189fa 0x3b0e05d86089d2b 0x126270ac0f51c29) (w 0x3952762c4690d72 0x3d446a4e558c56 0x3b2646a890e9d8f 0x1282765cda10529))))) (q (q (q (q (w 0x2745ce4ecd8a2a 0x2e7635f8ecc813b 0x1bc23486bd093d 0x1a7c23b809c9d9f) (w 0x27be07489ee813b 0x1f2a768c243122d 0x1f0433b4ed38ce6 0x13cc62f47c18ea6)) (q (w 0x1be4128868e98bf 0x3b0e05b8ec29dab 0x392c1c78e9f1741 0x6f25d0c25d0d42) (w 0x7bc68941bd8172 0x3b5e26886589a27 0x338276cc3d512bd 0x11ca670c467077e))) (q (q (w 0x8bc76840318062 0xf401f838288e7 0x69e0d383bc9da3 0x6be19381af084d) (w 0x25821dec25d1651 0x3b761f08edb81f6 0x8ac54b4edf9226 0x3b866988384952f)) (q (w 0x302a771c2f905fa 0x11d46b44ee584ba 0x974350867b145e 0x54471e801a9ad3) (w 0x64c0ad4ee786da 0x3bae07d895e9dd3 0x384407283bf1169 0xf6c07d890f01f2)))) (q (q (q (w 0x3ec49540e587aa 0x17542b586049ddb 0x227c28088029ddf 0xf32280c7010fc2) (w 0x3242774c3c71dd2 0x3fc2294c918f42 0x166a778c3bf0a52 0x3d476f459b8a3a)) (q (w 0x2312779c0e51dbf 0x2d844d54ef586da 0x3bde22b865896c3 0x15a435184771b3d) (w 0x3be607d896e9b3f 0x38c272ec32f1cb9 0x8cc1584e31846a 0x3a365318e8c9df7))) (q (q (w 0x6e421380bb0c15 0x3bf60f182648373 0x35b258fc699163d 0x3d44874d379a6e) (w 0x3c0622e88149dff 0x2582562c6a51589 0x3a32763c0e51d8e 0x1f1a1d8c7790762)) (q (w 0xfb43a98d8b0ce2 0x150c5a84d8b86a6 0x1e841f68d8b1356 0x3a3602b87f89b17) (w 0x1f2276bc4cd1dad 0x197a781c7a90ba2 0x12c1584f058c72 0x368409b4f0784a2)))))) (q (q (q (q (q (w 0x3c2e37c87389e13 0x3132786c3010ced 0x21fe4018c6b10fe 0xf1a626c3150e29) (w 0xd8c4464f0f86be 0x3ac07e88949e23 0x329a789c929077e 0x1cea653c8ef077e)) (q (w 0x132c3054ec19d82 0x329e65388ea9e2b 0x1eea78bcdd50a09 0x1aac14b4f198dba) (w 0x2d409c4f1b80b2 0x14b4093855e9e3b 0x3c86378873e9e3f 0x1152791c2411d5d))) (q (q (w 0xefc50c80fd01d6 0x25641df8e009e4b 0x8bc55a4e019246 0x7dc25e815a956b) (w 0xe5c1e483c7023e 0x1d5c07980f70732 0x2f1c1ae83790eaa 0x8ac44a4f2781ce)) (q (w 0x223211ec929047a 0x8f41188227046e 0x2c6e3cc8b1a847b 0x3ca648582371145) (w 0x3cae224844d0ce9 0x2952796c4751601 0x1b6c5674a558d7e 0xace6be82b29e5f)))) (q (q (q (w 0x1afc54f8de50151 0x35f413682ae9afb 0x34126f2c6bf153e 0x1ec400d40298052) (w 0x16414a4ee79dce 0x3cce08889549e63 0x256a0d1c1a3199d 0x38aa014c9250052)) (q (w 0x25547928d0f01d6 0x80c3fb4ccf923e 0x4c5f34e2b841e 0x30645064be78036) (w 0x28363d988b9116a 0x23c2792cc87026d 0x348c1c34ca7994e 0x5ae188816a9e6b))) (q (q (w 0x1cc2018c4e10061 0x1e644ee431186ca 0x158e3c885628e63 0x36924eec795164d) (w 0x1ddc55a4b278f26 0x36963cd8f1e956b 0x2eea4d5c5571355 0x1147114bbb8fd6)) (q (w 0x2c0e31d8b029c47 0x303a4b5c6ad12d5 0x15fc6954c0f8f2a 0x2ca63c58b289a57) (w 0x2aea5cec06d1739 0x1046384abb86ca 0x2cd63f38b3498e3 0x2cca5a1c5571685))))) (q (q (q (q (w 0x1e4c4c74b338b0e 0x1b4e3b286d2931f 0xe720cbc367032d 0xeac4e1439d8f32) (w 0x3af600b8ebc9387 0x3b921dec78f0779 0x1d043df469d8d3a 0x1efe0068f228e83)) (q (w 0x2c2a1d2c3a51e4d 0x11346794b0b8ef2 0x362e3c38d8a99e7 0x367a0dec4ed0379) (w 0x1e1c5d04d9f8f16 0x140627985009743 0x363a016c0990059 0x155c5b04d8f8d52))) (q (q (w 0x21fe66b887e96c3 0x36ba581c7751605 0xd7c6744daf8f36 0x2cce35b8b329dcb) (w 0x270a0cbc799032d 0x1e3434e49c38f2a 0x35a63c68d688d3b 0x3ca2016c4b50059)) (q (w 0x2b041c34f1f94c6 0xe1a0bec17f02fa 0x5de0bb8c970e96 0x5fe009801d193d) (w 0x327e3c48d311655 0x1b5e36b81fd0c85 0x34c63cc8271073d 0x329a791c6e30ca1)))) (q (q (q (w 0x19e2653c3db07b2 0x23e2793c041007e 0x9f2794c10301de 0xb3469486d90632) (w 0x312e0768c4a84fb 0x72694c0511d19 0x30bc29e4e8d8f66 0x3cde3b487b10f66)) (q (w 0x1cc479cc037089d 0x18dc3568b170cba 0x1afc54f8a9c9e77 0x398631c8e609e7b) (w 0x44464f8ed50705 0x33163798cc49dab 0x152279fc64f0921 0x3d0e2ca8f418a3a))) (q (q (w 0x113a7a2c51d0a95 0x3d1e29e888501da 0x37e27a4c1031145 0x36445954f4b910a) (w 0x3b407f801e9b23 0x10401d84929e9b 0x3d46379873e9e9f 0x25b27a9c4571ad9)) (q (w 0x6ac2134ccf999e 0x36460888d909eab 0x1dca7abc7b3185d 0x3bc00f4f598f66) (w 0x1bbc32e4f5b8206 0x3d7e12883829ebb 0x141e40688790a0d 0x3d2a60dc7b11835)))))))))) (q (q (q (q (q (q (w 0x33127b0c76d0c7e 0x1c2662c4630a12 0x11a424f84990192 0x13ec6fe860880e3) (w 0x128c01581049bfb 0x14f42318bfe9ec7 0x17546b04bff910a 0x15b62b68a3a9ac3)) (q (w 0xe1c130825f1661 0xf544b84a3b870a 0x5400688f89ecb 0x329e1ea8ca69ecf) (w 0x1f127b4c6bf0e79 0xcc1254f0b9e16 0x38f63d88e3c9ed7 0x7fa7b6c3a31bc9))) (q (q (w 0x1e84649426784ce 0x3dbe67986549927 0x290215ec2bd05cd 0x2a246bc9ad11ae) (w 0x290a7b8c0170592 0x6dc64e4a438b52 0x235e4e788d69ee7 0x3d42657c179195d)) (q (w 0x17ca7a8c50f068a 0x5fa7bac1950b52 0xe627bbc4c30036 0xaa41dc4f798776) (w 0x1540278a3a8553 0x14442f38a789ef7 0x1f945ee4a798fca 0x3df6036849c97bb)))) (q (q (q (w 0x4e26c8c78f1b21 0x14545824f7f9ef6 0x2a43fa8df29f03 0x27c43bb89729be7) (w 0x3e162d385f69f07 0x2a7c3cd790ca5 0x39f400e400b86b6 0x3e2e088838e9f13)) (q (w 0x19926d8cdb10985 0x12c09a4f8d9676 0x3cfe23e8f3e9f1f 0xf5e1eb83d1121d) (w 0xf5e1eb8e991289 0x347a6dcc21d1b71 0x8640b44d1f8afa 0x170462b41698dca))) (q (q (w 0x3e4611482ae9d33 0x310a751cea30a9d 0x30bc7ae4c4384e2 0x8d42348bbe9ebb) (w 0x15f46034bbf8d7e 0x2f861b48be0980f 0x247a782c6ed1e09 0x3bc11e4ea39d46)) (q (w 0x3e56377873e9f27 0x120c28b8d97131d 0x301c5ee861d0316 0x2ed468f8cf50e22) (w 0x179c2928a5d0f26 0x40448647118afa 0x38441ec83db131f 0x13cc735870294bb))))) (q (q (q (q (w 0xbac2e08f76980f 0x347e4d185251836 0x2eca6cbc4cd0ca1 0xe841cb4bb382f2) (w 0x1a7c33c4e6b86ba 0x26aa7cbc78108ee 0x7cc1cb4f998306 0x1aec15b41f383de)) (q (w 0x1eac6b24f9b8472 0x3e760c5812c9acb 0x2b8c117824308a1 0x229434c88a09f3f) (w 0x3e8e1088f1a9f43 0x3e96121822f08a5 0x3e4e3bc8f931965 0x3c827d3c86f0c49))) (q (q (w 0x9a475e4f218d76 0x1aa635489fc9d7b 0x3ea607f80ed1189 0x152c2a4811518e1) (w 0x3eb61808ba29f57 0x3ba27d7c3e31225 0x4047d74fb18f62 0x3bc462822b1292)) (q (w 0x8b44624faf8066 0xcc46a846701da 0x38f27d9cfaf12c2 0x23527dac0dd01be) (w 0xcc11288c501da 0x2de27dbcfaf12c2 0x3ee635a8b798f22 0x3edc7d7846712c1)))) (q (q (q (w 0x25841df88d49f6f 0xcc12582471f5e 0x91e7d78fb31f6e 0x2eba7d7c2cd078d) (w 0x3ece23b85490f9a 0x397e55e82c11cbd 0x3ede1638a6f05e5 0x38fa7ddc10111d5)) (q (w 0x38fe3ab875d07fa 0x3d2a7dec5d50a9d 0x1e5c292877306c2 0x3f061df88ee9f7f) (w 0x1cf27e1c7b10ee5 0x1e8c78c4fc58a2a 0x3d5e3d88f569e33 0x153a7e3c0dd0791))) (q (q (w 0x4446c88d6719ce 0xe241828d9299cf 0x3f2612e838f0d3a 0x37cc3ee81950791) (w 0x1a8c7984df38fea 0x1de412383789e63 0x80410c8a7c9f97 0x15462a8848094fb)) (q (w 0x3f3602a81b5026d 0x3bf27e7c5cd1b35 0x114c29e4efd8506 0x74009801b089e) (w 0x28044cd4fd18986 0x25b27e9c92f133a 0x22e27eac5570f02 0xf127ebc8c107aa)))))) (q (q (q (q (w 0x118c5e54fd982b6 0x36c69e4bcb88d6 0x1d545a0413b8276 0xe140c081169683) (w 0x385c79141178712 0x34f628f851d1a5a 0x110a791c7531c6a 0x7544c04fdb83aa)) (q (w 0x124a7eec4430876 0x203c27f87f300a2 0x15827efcb3f1482 0x2c6a296c52d023a) (w 0x388258dc6b50da6 0x29fc4f7423b8476 0xeac3cd81231b8e 0x1ac631b86b093df))) (q (q (w 0xf7c4a483bf1f51 0x35963c88d6494ff 0xe2418281131fbd 0x1d3c31986311d3e) (w 0x3e5c5a9867b0bae 0x1e0412e84771b3e 0x4044b04d9f8d56 0x2ec14b4a7f94fe)) (q (w 0x38860da80530c16 0x3ea616c82dd1e35 0x1dfc34f847719cd 0x9c0058a3a99cf) (w 0x18ac3c18acf0ca2 0x16f457a400b8d32 0x14a47c6845295eb 0x33327c6c7750eda)))) (q (q (w 0x140c3014b3b9676 0x1bbc00945698ad2 0x1a9c73c4fdf8dd2 0x3f8e07688a49fc3) (w 0x3f963d987b10e59 0x2baa7f3ce5f02e5 0x14445ed86250392 0x3fc7f14aeb9486)) (w 0xf844ad8925077e 0xfe387be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,80824604080933737044191304989248878136249008674439174),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1008895386771816544),(20,1035927426942992412),(22,41542594117089027226949866251921531013),(24,125357748953229),(45,9740061028098951421956),(46,9740205152083120300036),(48,77077544427637189358575769),(53,905319193217540233),(56,70126147119322284827148440),(57,900803498022609028),(68,4482927558662444386088048768786577),(74,14942214005766452543494),(78,3732416491514034475475223639154761),(82,1062946280693899397),(83,9076798001593970114583),(84,95668115996806),(103,9445804952208547651729),(114,1253441),(139,688330328327437770552456183826),(140,10256777044239291965458),(149,819742003801809042),(150,963857191877664914),(157,12215132311),(161,13423091849),(165,1270067323734286354),(180,463926291855745069),(181,100067035119783),(183,77380661420835825108852808),(187,4686004453566807547935),(190,4686004453566807531547),(191,5071211541165355067697819817230470),(203,8523359633541422145688),(209,119686534126683053747281926),(211,123616244075262640916799494),(215,292768063391244305),(220,3579082729848245305361),(221,1582186419313723367543556622385158),(222,237708969987889299084955287558),(249,9076653869361651818659),(253,1067481769849749549),(273,2028404384168011847711556643110916),(285,70126147015730145602445445),(286,815242252061605928),(291,12886253632),(295,137451906982042),(305,10846928735012546469922),(306,10847144907794660253730),(307,68310876637340193592213667),(315,819750800968704165),(316,1035923583082487970),(317,1035927981128999074),(318,5071186779644338728023518235361443),(319,1035927981531652258),(328,4095645584566042001416),(340,8597047531194147020952),(341,1108007568621101254),(345,70125077064033227263738008),(350,6044420535703748113821091779346467),(354,1058471818326024355),(370,1153027619828457632),(371,3726467505962992566307),(373,125908847091913),(390,105015240040582),(391,1076457628526428294),(392,12013568054),(395,7932955736791659724953),(404,193133457167108237248782532614),(409,97318390186118),(449,34088551759894),(453,3837377660033761067016),(455,463904850170945558),(458,855785096552431766),(462,69822587350213336656715910),(466,855784546662383769),(472,864790645600100416),(478,3800484190580187258921),(479,11611168925),(482,12752076954),(485,9445881511203122495678),(487,1067482317055213722),(491,98967590502465),(523,9408668240540568248489),(525,486445941139087401),(546,89070240825411),(551,887298196832829572),(552,109412279795844),(553,950348591616016516),(554,1022406185653944452),(558,15089733908562725355524),(559,1459208065542299652),(560,1459221259950268420),(562,1099004218328064201),(563,12886310965),(569,8449428540408032542774),(572,179226167279687),(573,179227241021511),(574,179227241136199),(576,14362935495),(577,15436677319),(578,15436792007),(599,14942340130748496445506),(600,7121298996998213705881),(601,923326993851793540),(604,57430765657770610398552216),(605,75566497671433415650746522),(606,986377388634980484),(607,1058434982672908420),(609,128657491853447),(622,8560284664479895593158),(629,9261373532570748764310),(634,160626238498417080042890779954383341879300),(635,35667112131297494145056841),(636,4056937535863762914958918949142660),(637,436900846807654432),(640,18445188629502782599727253331441336326),(642,1513254010118275088),(643,237708971168674583382570696710),(652,1008921229187940496),(657,1787978535861379090),(662,9076770979995400216723),(663,1126021967399051411),(680,122610110759111),(682,67405547480326508163293320),(683,974901),(686,999917878962077846),(689,1153061708111863998),(692,3579091739247999787025),(694,4685909894469454659609),(715,117660629778485),(716,14698250387),(717,4501428942933745917978),(719,9076793500193768792262),(730,4685909893919765954589),(733,262472305979671133941301526556),(751,7099155351487940967603626408411166),(761,1008928926708973726),(762,1144037465621479582),(763,1144036915530088606),(781,1031448024156020893),(794,15053020601789300105250),(801,1053968771944571042),(816,1062977070777794724),(819,15772475565),(832,128106528039079),(839,1071984270166769830),(841,995415925581725828),(846,495452590638030889),(852,454917443333496873),(856,9003074084491282948260),(870,1144045712898310318),(873,70126220762173494709846185),(875,126459139874987),(891,74357940935343790536409266),(896,1648378493627318318),(897,1648386740300103726),(904,1153061707440644265),(905,9445881521098727104687),(906,1144045712696983726),(915,9445804950009054306449),(918,1053968771273293926),(920,1044962120432017571),(928,4686026994657910317094),(991,1031419433027993733),(992,2576158204948905274243567503949862),(997,69826371108926),(998,3837319124235667931153),(1001,117661167190105),(1007,1153061708313116862),(1008,33551602663466231138893870),(1015,2028404381750012634529708617285636),(1016,14352044320389790793794),(1017,14499438098204019703812),(1018,140200551514246),(1019,14647012050793696116740),(1020,1582191373794258791636246970105860),(1021,14794586003383372529668),(1022,14794766178158820032578),(1023,14610172612439680614406),(1024,126457260343401),(1025,15089787958356128956422),(1027,3350793),(1029,3219725),(1030,14351918195407746891782),(1031,14462598659850004201478),(1032,1801489334743490578),(1033,14794640053176776130566),(1034,1837518131762454546),(1035,1315893708236805254329856215789287278739849222),(1038,3350807),(1039,3219739),(1041,74356059205296692592320662),(1042,3318049),(1044,3252517),(1045,3285285),(1046,8560230603689764896913),(1047,3350821),(1048,3252519),(1050,3350823),(1051,3219755),(1056,3350833),(1058,3219773),(1062,3350845),(1063,3187007),(1066,193137991266166129909121024006),(1067,3350847),(1068,89070240825351),(1070,3219781),(1071,3252549),(1073,3187015),(1075,3252551),(1076,3285319),(1078,269902968788186869195566759980),(1079,1004372544080232510),(1080,14610298737421724516418),(1081,31435318265738591692202009),(1082,3187055),(1083,15053020595190753755202),(1086,3318097),(1087,1416241615949024695872086655212401595296907270),(1088,14499618272979467206722),(1089,89070240825423),(1090,1098999269854691461),(1091,3837138964855463813125),(1093,900808995714924616),(1094,774708206148550700),(1098,756693807639068712),(1101,1144003375592931454),(1104,1026909785281298532),(1105,729668911339962396),(1106,1035916984536039526),(1110,963859390498111574),(1114,810737003167514676),(1122,864780198695960640),(1124,126456052408487),(1125,2150158270771006118228631549427716),(1128,8560081978854747717765),(1130,12886179893),(1131,529870376669163829950157144080),(1134,137450900168863),(1148,729666712316706840),(1151,7563957798874498965637),(1163,819744202422255670),(1166,1053962173263609884),(1177,1148524018590261382),(1180,139649520484405),(1190,8043699256026075586624),(1193,1148552060901933219),(1202,139652339499127),(1205,127008962584749),(1213,108312365498509),(1216,106115691053190),(1223,99517345398812),(1226,9224173766109469737094),(1233,1098996520337350813),(1235,106114751643782),(1236,986377389238960260),(1237,34088551882774),(1239,8412471988114417819676),(1241,292185285143130405016711774231),(1243,7121226932256075022470),(1245,1062975421309026468),(1247,1416263397510015110796392331513835558891732996),(1249,9408663734191557648528),(1256,9371815289185559822430),(1258,9408852909017017884806),(1260,1148524020670529670),(1262,140200014823574),(1264,869299743725060230),(1271,118209782292633),(1275,9445777926758532939921),(1276,1031445275444134089),(1277,117657945514073),(1278,468429893160771625),(1279,3468384250457521315862),(1280,486445391383207977),(1281,4058752127206357917737),(1282,52594619603403980974112900),(1283,8523224525002375504008),(1284,8707723487088370475148),(1285,604186980938614244832480403494),(1286,609140252142318296232056881204),(1287,109963242963009),(1288,9445746397716004733073),(1289,35667370430758769427669033),(1290,193140408490553001469529890820),(1291,134152768102564),(1292,1044961022799421613),(1293,4353679326865300594707),(1294,463904850171019305),(1295,7121267466302190198918),(1296,1153027620231028896),(1297,109962706092085),(1298,436900846807285789),(1299,16577446042),(1300,109964048269365),(1301,75566055071195379099230367),(1302,1108007568621101206),(1303,4058752127205888016406),(1304,8707732492637753811089),(1305,14832058476),(1306,47832447057945),(1307,617041529609068566),(1308,1004372544080232558),(1309,19608202219155280939571775580621897732),(1310,100065961246871),(1311,1108004270018969750),(1312,2150158270771006118235229424582662),(1313,122606016749714),(1314,9445804950007913652393),(1315,833265447134036008),(1316,1049449226176331828),(1317,9445804952208547520681),(1318,8412440461270913384512),(1319,1031449119506350212),(1320,1099003118413873348),(1321,56631627382820),(1322,8302007721203017785480),(1323,69218419556783805007446152),(1324,97318120980524),(1325,7121258459103539544200),(1326,1409089),(1327,8707908161613006905520),(1328,1148555356886417562),(1329,1098979476296245411),(1330,869292046204256390),(1331,8560158545546373832840),(1332,869295345141883030),(1333,7010591510957722460310),(1334,137451705639066),(1335,7121240444705097097350),(1336,53199119402195294268555396),(1337,824253850907336857),(1338,34088551882790),(1339,574469467638996418572978274436),(1340,1148541614467653792),(1341,3691421732),(1342,574459795051730762488013561893),(1343,12886188096),(1344,1044961022799585444),(1345,8560158544446727987336),(1346,869292046472691846),(1347,855785096552333462),(1348,8523368657784919367830),(1349,4686022498755333857335),(1350,9003074085041173471428),(1351,1148536666665304214),(1352,981896881704902803),(1353,137450900111423),(1354,1031425481348817032),(1355,1062949029674328227),(1356,9445602261084834889862),(1357,1107991623554752662),(1358,8560118009301034098824),(1359,97318121750662),(1360,56631627194404),(1361,140200686010522),(1362,572024229395619902),(1363,61662338067812389898903687),(1364,7563944286425543966854),(1365,9445881521098324631742),(1366,69822587350213885338714246),(1367,8191210140627843129494),(1368,137451235827885),(1369,62870636635070970534658181),(1370,1062977070777671843),(1371,1062977070778040521),(1372,70124745022643749386526856),(1373,137451235696797),(1374,869290396399935622),(1375,9445881511201578803369),(1376,69825297104947),(1377,139653010940059),(1378,499958389288804420),(1379,10846928735012479344649),(1380,35738288791561),(1381,70126220906306276448059542),(1382,1744450650320982405170890815881220),(1383,59380540940324),(1384,8781713156152967176329),(1385,633902378359527612239668691078),(1386,532372554352735999789439778950),(1387,1062975419631304868),(1388,1044945627757355141),(1389,1099007517265797316),(1390,74356059178275094559613072),(1391,1107991623487529117),(1392,1044961022799323269),(1393,127008962584740),(1394,9003042553245705322701),(1395,1031430429687971993),(1396,9445602264932320223377),(1397,5192853996842433314125509920252050),(1398,14832353435),(1399,3800358072196287201288),(1400,981870491076845714),(1401,7010564482212260143250),(1402,70730462477696655934324888),(1403,100063477383175),(1404,1040457422434017446),(1405,40134926082070),(1406,1130524467179135177),(1407,8707786537483153735837),(1408,6161744002556537618502),(1409,125907840114851),(1410,9445795929614049476777),(1411,455615133428830169469295992983),(1412,11073396786),(1413,9224480021880857968774),(1414,396356902134743065),(1415,436889298781052953),(1416,58337681387912967446831238),(1417,3579096243397449687062),(1418,968374536071487634),(1419,1099008066954502308),(1420,1031430429688086697),(1421,8523251547150365360297),(1422,73753109117679898526957732),(1423,531485236082286662),(1424,139650124464156),(1425,396364599655661593),(1426,1153051260939010159),(1427,1153061708313092311),(1428,463926292795432998),(1429,391847256133091353),(1430,74356833937021490886369432),(1431,55529028624425),(1432,1582191373794443236556237485244420),(1433,8523364146487770816665),(1434,1148524020200898694),(1435,9261121310098747441318),(1436,531454995149824019),(1437,73752924587170621149184163),(1438,139650862661685),(1439,31435650374687562276347921),(1440,135804451750084),(1441,30240126844950),(1442,4990007617582793537179848369430674),(1443,1008904733694394464),(1444,1148545463832297670),(1445,70125113957525223174881433),(1446,396364599655604232),(1447,22972247214591635689095172),(1448,69826907979838),(1449,4353868500592994476102),(1450,134705677983913),(1451,11073413173),(1452,127005204226211),(1453,792728653515743372),(1454,131403183644834),(1455,1144045712361414830),(1456,4990007617582793217391283436707893),(1457,140203236565190),(1458,941305654743334944),(1459,8449496083956478656540),(1460,109962438172777),(1461,633895425966095133300089233584),(1462,1026915284315185189),(1463,860244157367992361),(1464,1035945572509343772),(1465,1076482915011870838),(1466,1076430138118160446),(1467,1076465322825826422),(1468,1148545463832297638),(1469,74355948497810652570968233),(1470,74357129233564152391721113),(1471,9076798002144061104275),(1472,137450900242495),(1473,8560262142083443769353),(1474,9445602257235738886297),(1475,9224335911640584355991),(1476,1153027620231053345),(1477,9445881510651823202480),(1478,1153061705292841120),(1479,94568469405740),(1480,1153027619291398207),(1481,1153052360249286801),(1482,31435502800738821360656454),(1483,121510733267122),(1484,463904850171043881),(1485,140200686010538),(1486,972888033719558289),(1487,15905800284),(1488,4685936913316762279977),(1489,311984466314865308045613858822),(1490,122060556427421),(1491,1044961020786090153),(1492,83018027180057),(1493,9408902454662783312048),(1494,17114259626),(1495,2576128491667288936085706539925510),(1496,633883637500336694137533497496),(1497,396351403905458184),(1498,1108004270019068039),(1499,16577446058),(1500,75566940623001156505100451),(1501,1071986468787331217),(1502,1153061708246114494),(1503,125907571679401),(1504,1153061708850094270),(1505,129205368406189),(1506,129205368447149),(1507,104465954168967),(1508,1053962173263577112),(1509,1053962173062619270),(1510,1053965472738410592),(1511,995408229403304106),(1512,7932955736791659724959),(1513,9445602264933259804825),(1514,71032730632416633300484259),(1515,274854729019128883985483579438),(1516,137451705573539),(1517,9445746397716005183689),(1518,1148541614803312841),(1519,604181238061283631701038637092),(1520,9076766462650938220691),(1521,8523710556),(1522,486445941139071012),(1523,1053962173263970376),(1524,1012665479947595263106229518340),(1525,8449410519962276364451),(1526,3837386668332527419400),(1527,8302034753246813757600),(1528,6789181034780523896965),(1529,1013416031782543520),(1530,122604070289470),(1531,71939609518613187676946601),(1532,1112518865702125732),(1533,4353823444802960932889),(1534,1148524020603682976),(1535,73753109063630655013404873),(1536,7084410011900531949695),(1537,1157531217576067100),(1538,8781695141208057897161),(1539,38085258972452033805811718),(1540,1148541614467588253),(1541,4353927054535982620710),(1542,9408708773487305949344),(1543,1148552060566388919),(1544,8375677594010597507222),(1545,120409476751519),(1546,14647012061241271173124),(1547,120409476751517),(1548,120408536825988),(1549,1108014716319056050),(1550,67103352950441143751065734),(1551,109961364119641),(1552,123158725328985),(1553,77682191642742458437296268),(1554,1144024266716463193),(1555,106115086336028),(1556,999920078253867162),(1557,123159664853081),(1558,8264871011734195830873),(1559,128658230165701),(1560,7895936130260004798553),(1561,134702926545050),(1562,990910678432202899),(1563,680091924392255496),(1564,9445881513402145833161),(1565,1044961021390069924),(1566,75566940623002805772632227),(1567,539807147055730798064091488402),(1568,7121298991500185829529),(1569,1148544911861538985),(1570,3286111874179291240596150509764612),(1571,554626153516774707917492453380),(1572,999917878962077879),(1573,89070979186712),(1574,1144045712696983723),(1575,3763523139640452431888),(1576,3837170490052855488520),(1577,1582191373794258791633498526580740),(1578,579421832369809290518511001762),(1579,1053962173263740972),(1580,999917878961684551),(1581,609133602681357536392912265368),(1582,1098979476296278179),(1583,33551602663442038795665414),(1584,1053962173263904832),(1585,1053962173263806516),(1586,3837107435809445978117),(1587,14623090145007869045209964046367006724),(1588,436897545118228497),(1589,2576128492272046993798200480104454),(1590,4353895527687310065702),(1591,463926291654434857),(1592,3763460089245669244944),(1593,2576128492272047016320048250077190),(1594,9445881518898898723006),(1595,1053962173263822902),(1596,1008892082800304153),(1597,83019033681928),(1598,262470492148165809933201719312),(1599,486445391383273513),(1600,5905784839),(1601,125357748199465),(1602,743151115872550920),(1603,9076653868811559428119),(1604,40878588658345829868817308748528033828),(1605,9003074084491283243209),(1606,1053962173935091798),(1607,1053962173263708200),(1608,69826907758642),(1609,8523792463),(1610,1947304459941199242945950717706246),(1611,572024230804463647),(1612,292768063391211537),(1613,3837233542096906035205),(1614,53332220174368),(1615,4685968438514153873433),(1616,48380659310599),(1617,4353900032386247475235),(1618,3837251552646923583513),(1619,10201079832),(1620,468400752277372933),(1621,396352503014367240),(1622,396352504088174609),(1623,48382739734553),(1624,609133602644441523643977244680),(1625,1098984424232886436),(1626,486445941138989091),(1627,118479416146543790589607942),(1628,35808206343969747867618013822442468038230304407556),(1629,9445746397716005068960),(1630,396339309143334929),(1631,3837125451857222836232),(1632,9408947469215358951590),(1633,1148524020133961894),(1634,990904631453655197),(1635,436896996301971481),(1636,468400752277348360),(1637,3837377657284981891077),(1638,9003074083389556687011),(1639,70126147110251853854900252),(1640,19607695129203419520865495694713159684),(1641,3837170491702391414819),(1642,425883413369146834369548369936),(1643,53332488683599),(1644,31435318297265438485454873),(1645,3579064697305511960584),(1646,396343706921345032),(1647,14905257468874591666192),(1648,864777450386096181),(1649,4501537032620585705491),(1650,5638727773255976118991888419274760),(1651,633902372935540777143270563865),(1652,1031425481885761709),(1653,1071984270166646947),(1654,1071983718397567139),(1655,2109588495269298967992738181750792),(1656,386269332112014665571836854288),(1657,250093812170447533423001124868),(1658,1153061708850094302),(1659,292185285143085369019565654038),(1660,486447590608248900),(1661,33551602663466231138893873),(1662,499956736397221924),(1663,436899747295649815),(1664,481942341511651369),(1665,127008962420909),(1666,1035927430969999388),(1667,4501537039771236974642),(1668,8523368657784315240595),(1669,75566940555442764048277682),(1670,69217681669002059599462444),(1671,1044961019779457187),(1672,1044961020786155693),(1673,1076460377775333541),(1674,1153027619828375712),(1675,572024230268117079),(1676,572024229194113079),(1677,69825297129527),(1678,3837386668332997222408),(1679,619044377583638987639725899933),(1680,391847256132993049),(1681,14499438109751106387972),(1682,1764762774112797123438590556241924),(1683,887309743919513732),(1684,1582208708279871308746537518120969),(1685,1040449724912951449),(1686,262469585527588075253608267780),(1687,9076622342513851834518),(1688,8523251546600273944726),(1689,396339309344661509),(1690,1153045214162165920),(1691,73752887702700670919999688),(1692,73752887702700670584455368),(1693,8560302678878136598664),(1694,144297005587189144928536317850731700862980),(1695,4990007617582793082266803685818393),(1696,38387305919409498479984711),(1697,1098979476296278185),(1698,571992890495377430),(1699,1053967671761666148),(1700,137451705442451),(1701,55528894382085),(1702,8707854107422362206348),(1703,212947450041573385342862540804),(1704,8671001134076987064454),(1705,129757943210117),(1706,35667112099754152328241177),(1707,436884902143983641),(1708,11990680904179520684036),(1709,35667370430758769427931209),(1710,7342335617775384059926),(1711,3246847655897093898265),(1712,4685909891718998056985),(1713,572022031244836955),(1714,9408938485109069856946),(1715,33249297426088779860983830),(1716,67103352950386161659338793),(1717,2576170576490284032236265043787782),(1718,1098999269854732484),(1719,1098997070764212317),(1720,1004356049123803168),(1721,74356907868128918665347224),(1722,14499802907367096500228),(1723,17115392654439071734999309483184955408),(1724,7248568412),(1725,436900846807261209),(1726,60755311621173496046141574),(1727,21103644591356310488466182758950109190),(1728,3984965149812410720297),(1729,486445941139406916),(1730,5192928283521803664847668568522886),(1731,274854729019137892834475524142),(1732,119687567288492211101597762),(1733,4685936913316963606581),(1734,973056536625205464232729034756),(1735,17115859162241472142339606384952418310),(1736,3247018808627530489881),(1737,1582191373794627758048966672064521),(1738,3800421132487614578713),(1739,3984965149814424313933),(1740,292180447668748317349927657494),(1741,35667112131297494144983062),(1742,9445804952208480247977),(1743,17115778057366090004492059910343041030),(1744,436900846807162889),(1745,1153061709118496927),(1746,999917878961954963),(1747,88516591820822),(1748,127008962355369),(1749,8781695137907845111984),(1750,1108007568553877702),(1751,118210453495961),(1752,70730204007087599359598727),(1753,1108014716520554662),(1754,8560158544446459527332),(1755,129208120172745),(1756,119989614136321549866778630),(1757,4353900032388126613551),(1758,980477830959744093445263982598),(1759,65288746528717261757423752),(1760,1747438441694011396),(1761,9445881521098995540151),(1762,4685909893919766347805),(1763,118210789040281),(1764,4460688068079215394915491723432973351153713170),(1765,4685909894469723553824),(1766,55528894308371),(1767,1148524020201087152),(1768,1058442681066487971),(1769,7711207445555250233352),(1770,436889298781077529),(1771,1026919682362613907),(1772,869290396399902854),(1773,1040432681274597526),(1774,1062975421308838021),(1775,396356901530705925),(1776,117658147291287),(1777,436889300391763993),(1778,60755311661705892692476038),(1779,70125113957525223174865049),(1780,973051398690463094309457543172),(1781,2576168112700570624422408457125954),(1782,1022384193541914674),(1783,4686022498754461417503),(1784,7951019038277249810684646955024390),(1785,77380661420849017771917446),(1786,1148555360443310255),(1787,1153027619828457648),(1788,66498890018099885557989508),(1789,9445881510651353235601),(1790,117269383594356077916061712),(1791,1031430429688012966),(1792,8412530521718588276764),(1793,70126146975193350909526149),(1794,8449514110450958409861),(1795,572024229798092847),(1796,70124486732196270763475077),(1797,8560118007651766509701),(1798,7711207445555250249796),(1799,436897547735506969),(1800,12081004609),(1801,69826908110942),(1802,98966314688564),(1803,2150185509078721673959301611405318),(1804,31435650374687562141933576),(1805,3579091737048036646929),(1806,999917328065290387),(1807,9076870068535265927331),(1808,257520848017082000808675057681),(1809,1022438076188999831),(1810,1107986675685253289),(1811,70125077104573321095487640),(1812,98966919422004),(1813,119988322769654200953618438),(1814,1107991623554752678),(1815,70125113998062017867710609),(1816,9113754549483296104617),(1817,1144042962843959422),(1818,3837377684774920298501),(1819,69826908110910),(1820,3800421132487614603289),(1821,941344691298836612),(1822,129204563058842),(1823,134703127847085),(1824,126455314186407),(1825,3837359656632313913361),(1826,123155772080193),(1827,130857454854279),(1828,999920078253867165),(1829,4685936917165052977193),(1830,463901001746030614),(1831,9076770979995400454296),(1832,119988322805682997972582406),(1833,3246955742287815188502),(1834,56631627194409),(1835,9371972910221762240575),(1836,14832099436),(1837,120409275383965),(1838,788225053888381068),(1839,7121222423708645408902),(1840,1099007517265797284),(1841,9445881518899435651262),(1842,139648446742593),(1843,7379517314305567694857),(1844,1126029112412356783),(1845,9076667383459068944550),(1846,67076988043309),(1847,3246811622151467221009),(1848,3579064689608527888401),(1849,572024230804963375),(1850,100067638165549),(1851,1148553157863170223),(1852,486445941139087396),(1853,833265998702641309),(1854,15771918490),(1855,105011884245086),(1856,122608365330550),(1857,1153052362061488304),(1858,140204242903215),(1859,38387195193896963911598121),(1860,729668911339962433),(1861,9002984000951648755867),(1862,138004414431395),(1863,98966247579672),(1864,6641512467009475428400),(1865,391847256133115929),(1866,75566940559930968700682390),(1867,69825498636350),(1868,8634071634175449079852),(1869,7895778485578060464195),(1870,531476438982516743),(1871,54429986775078),(1872,7379400247656378327068),(1873,4665484107628745236624419718397974),(1874,257520848090868980952139595793),(1875,1098984424098570404),(1876,125907034874025),(1877,75566940559930968767914152),(1878,1098978926540464297),(1879,8449387998665067561094),(1880,963869836327960604),(1881,21103746035596512866925192324785225734),(1882,963869836932489302),(1883,7896021708000048857174),(1884,1008895387510186080),(1885,55617340003333672759754888),(1886,55617339989819574940057736),(1887,35667149065323534627414051),(1888,633897239908037660842060873760),(1889,436900846807425041),(1890,1031443075883933894),(1891,12886376601),(1892,105565197139996),(1893,257520848090868980952139612177),(1894,8560262138234951311496),(1895,8449581673792694198425),(1896,4161200135),(1897,4685936917165657014311),(1898,574474000999981850562608422937),(1899,468429892825489444),(1900,100067638255670),(1901,105563384447028),(1902,105563384447005),(1903,12886155328),(1904,4686004479955556556838),(1905,4686004453566807679023),(1906,125906430894253),(1907,981896880563921043),(1908,9224353919441487233170),(1909,100065826226228),(1910,92369244815400),(1911,572010485164728352),(1912,116010087850118),(1913,1573017),(1914,864789545618538560),(1915,887268507200036900),(1916,123155570753588),(1917,70124191570778093303955589),(1918,10847144907794593128457),(1919,98966314582044),(1920,222855202038946936513196244996),(1921,572022030372397118),(1922,9003069581441411424420),(1923,8560081976655387877385),(1924,29319919509874975954878481),(1925,584377823914875376269286883422),(1926,35667370430758769427734575),(1927,137451705639082),(1928,6678527593585029709868),(1929,815243902067245096),(1930,4021827107815978278944),(1931,831925025839616035544461680656),(1932,7181475932),(1933,328789163828871193),(1934,396361299577217041),(1935,4949363559935593683622886396723228),(1936,9445764404414980137129),(1937,11145265872911853645257592385191572159207764672518),(1938,4989943235028163053393220659781640),(1939,531481937547378695),(1940,99516675194904),(1941,531485236149411907),(1942,7342556307352338620514),(1943,130299040931876),(1944,3800358068347996520473),(1945,7895981112923118575639),(1946,973056536625236998775969464324),(1947,1130537662258315480),(1948,887299847174111366),(1949,604186074318050032504494243974),(1950,60755311598652198971572358),(1951,54168251868404479359304285120224337928),(1952,4353854989794112364614),(1953,4353850486194484994118),(1954,4353854989794112364566),(1955,73752592536777790965653638),(1956,815240603466088476),(1957,73752592536777792240763014),(1958,123156175233120),(1959,468422745127460871),(1960,1153049061714403473),(1961,1098999269854732357),(1962,292768063861006361),(1963,16846201029),(1964,9076897086833690296498),(1965,123157450342496),(1966,73753109117679898526957773),(1967,91813382119446),(1968,73752998414692509659078790),(1969,4706053881015717916517360525836434),(1970,125356405981249),(1971,89070643503128),(1972,9445804936813304217769),(1973,1026919682362613922),(1974,60755274759210546018631814),(1975,17282012691426659095524608977703845892),(1976,94019184214160),(1977,436897547668693017),(1978,123160269340827),(1979,75566940623005555088785586),(1980,4989948188904125261088249311592598),(1981,19608202219157396707361581719202504713),(1982,70125372288515545213771921),(1983,160630392782173871379383425292067003432985),(1984,9445795925764081000593),(1985,1103508359388889140),(1986,1144052309028421790),(1987,486445941139406884),(1988,119860458971290),(1989,3800421126440300650521),(1990,567042432235281962944978534532),(1991,75322452287510),(1992,70126146975193350909771939),(1993,869295345543512104),(1994,9445777926760882086064),(1995,463924643527991334),(1996,427876053152079903),(1997,8449437547608025669768),(1998,963858841145106578),(1999,8523427196882755428498),(2000,8486529183691675041897),(2001,3726571092053426774041),(2002,8449559144797226287238),(2003,5192853996842174875024607098617918),(2004,490932494578032665),(2005,19608181976366408559500213862661472272),(2006,311984466314865304197323161606),(2007,1126029112211030179),(2008,8670951597230200684690),(2009,95043462222461016864655804842644531770422449796399110),(2010,15772000403),(2011,71335294196267611172470918),(2012,1148544913740472486),(2013,99516003090456),(2014,38387748641263419956707350),(2015,5071206585475893873537794857934982),(2016,734173061125079064),(2017,9076897091781962383538),(2018,9445804950007443751057),(2019,137451705614483),(2020,160630393045845194110829033518820856348681),(2021,864792295673053248),(2022,3579064707200713932817),(2023,67401968339036117913903126),(2024,9003065071243976442060),(2025,69521647207922283781292077),(2026,14362771575),(2027,12886376583),(2028,8043636193535657738386),(2029,9445602261634255102097),(2030,9445602261634255102086),(2031,130307497607301),(2032,486444288650321956),(2033,15435874357),(2034,138004145995878),(2035,66498041301226114029551750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465117,get4 s2465117 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465117 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3de07b82271149 0x24927f4c2371149 0x26741ed8feb8202 0x149c2998f8c933b) (w 0xde41fd81f28a67 0x1de43cd83a106ba 0x40c07788a5133a 0x3fb608188a49f1b)) (q (w 0x110c21e840514c9 0x7c401988a49fdf 0x1d541ca8a1701b6 0xf1c1d08eab1c82) (w 0x3fc61ae899d07f6 0x12e408d80f70749 0xfec1d0835d072a 0x3de7f8899d049e))) (q (q (w 0x3ab411b80dd1409 0xe927f9c3a1142e 0xe646f0811b1fd2 0x9b41348ff30eaa) (w 0x93c1e38ff101ee 0x3e341d0835d11ca 0x229207bc99d07f6 0xe640f9803301b6)) (q (w 0x3dc3ab875f142e 0xd744ce83a107f6 0xb8418482ce81ef 0xe961f1895a85c3) (w 0x1f6a7c6c3390875 0x3c646354fe98f26 0x26e447187e713ea 0x3fce281860a9fe3)))) (q (q (q (w 0x3fd63d0840113e9 0x3bc3bc8c5d1fd9 0x256c1f18fea9fef 0x27545ee4ff79fee) (w 0x1d8473149d594f2 0x2aae3f48aaa94f3 0x1e7c3d08ff513ea 0x10043d78aaa97bb)) (q (w 0x170c2de872c9557 0x2f641e38f4b058e 0x398e1af877911ca 0x3fe67f285c315f9) (w 0x68608681a10265 0x160c2928ff91cc5 0x219412c8d8c9cc7 0x13d27fdc47b18e2))) (q (q (w 0x3fec2a687510a3e 0x68457d8135009a 0x13d60888783197a 0x27fa737c1a91cdd) (w 0x4340998caf02f6 0xf240778aea82f7 0xf9c1af8ff915d7 0x272c08085670fd6)) (q (w 0x241c2b989e70af6 0x2baa7fdcff7075e 0xd7c08085670fd6 0x279c2bd89cb1ff2) (w 0x3fdc1d789070ae6 0x1fac2158fa695d7 0x27d47fd8aeb0a22 0x272c5ee88e513aa))))) (q (q (q (q (w 0x241c2b989e70af6 0x26243c18567075e 0x18924eacff701ee 0x36ac28885830866) (w 0x2bae3f586971002 0x256a6d5c0590269 0x4e41f1819f17e6 0x18942f489a69f4f)) (q (w 0x160c28887eb087e 0x249473183a49ff3 0x2c344e543a58202 0xebc483819f074a) (w 0x3fdc4ea83ad1282 0x28f42ae43a587ce 0x3f9424185e90792 0x10fc69a8ff9134e))) (q (q (w 0x23941f3857d074a 0x1fac7fb83af01ee 0x53449243a586be 0x41c598819d0352) (w 0xa5412c8afb0272 0x272c4438cd300b2 0x3fe44ad831f134e 0x26e44728bf3087e)) (q (w 0x25041d7890713b6 0x2d442e68aeb0fd6 0x2f741d287c70df2 0x3dc4c4878313aa) (w 0x3fdc1d68aab13ea 0x272c02c8fa68353 0x16c436d8be295d7 0x14445ed873b19a7)))) (q (q (q (w 0x10cc0e9892515d6 0x25041d789070352 0x2d442e687eb075a 0x2f741d287c70df2) (w 0x3dc4c4878313aa 0x6a67fb8aab13ea 0x26045088cd31775 0x173437c81a90856)) (q (w 0x27d41d28b510f8e 0x1e0c4728bdd1556 0x1fac7fb80f71312 0x14442c48ec48353) (w 0x40427a8924874b 0x238c4ea81a913ce 0xebc48389db1372 0x26247fb83ad1282))) (q (q (w 0x2f647f641a981ee 0x24940ac83e312b6 0x3fd41af8e5b0792 0x1e7e36d87bb0f3e) (w 0x27561af815314c1 0x1e7c508c5b91fd5 0x1e7e39681a913da 0x2f8c7fa8bbd13e9)) (q (w 0x298636d85b90f76 0x3faa555c35f1735 0x6a44f6879f14c2 0x28465088be28f3f) (w 0x24941f186f312b5 0x279a3cfc79f0202 0x10043ee8793198e 0x77a530c5cd0f5e)))))) (q (q (q (q (q (w 0x1cec38a809b0146 0x1c52575c343087e 0x2bac5ddc73b07fa 0x29841f1895b0686) (w 0x16e46bd860b09fa 0x27b42bc8925035a 0x3fdc1d789070352 0x12dc3cf80f71312)) (q (w 0x2eee2148bba977b 0x3ea416e8e2118f9 0x2ef25edc5790dc2 0x2e243044bbd8202) (w 0x1f7c2e684fd0e66 0x2af438787370e76 0x5344d34733887e 0x3fdc47284290792))) (q (q (w 0x2f765de8fe506be 0x313c33282010521 0x1ddc31c849308ae 0x272c3608059092a) (w 0x1cec34b84fd0a2a 0x3a5c2ec86f90e6e 0x27d40558b510f8e 0xf9c7fa84011302)) (q (w 0x23947348abd087e 0x27b42bc83ad1282 0x1e0c1d789070352 0x1e7c07b89891fee) (w 0x2f745de8fe506be 0x272c7d480288523 0x16c45f1873b0a2a 0x17344f3852b1c92)))) (q (q (q (w 0x26046268b511d2e 0x396c1e689f507ce 0xa44396815313aa 0x5741af8fe517ba) (w 0x27b41d6894111ca 0x1e0c1d789070352 0x1e7c07b89891fee 0x2eec5754029977a)) (q (w 0x13f43de83e312b6 0x241c2bc81ad0c16 0xa464f689250b72 0x35ec1488a6113e9) (w 0x27b44838579124a 0x100436a87de8523 0x2dd439d452b9736 0xb1c1e383e70852))) (q (q (w 0x27d43d083e312b6 0xd7c7f282910a56 0x35ec30585cd09fa 0xa449281ad0b72) (w 0x26243c1879f177a 0x6a44f6857901ee 0xa67fb83af120e 0xb344ad83e31a09)) (q (w 0xd7c7f283c7058e 0x3fdc25b8029085a 0x1e942d987ba8523 0xbc07788a48dab) (w 0x2a5c4f8823f05ee 0x1e7e7fb8029086a 0x14c05d8cef0f8d 0x1e7c36e8ff10a02))))) (q (q (q (q (w 0x17442ec8bdb12b6 0x238c30586050996 0xeb44a089db1372 0x1f9c4fa86db0f42) (w 0x6a44f685790052 0x3fdc3c183af120e 0x21fa3cfc0f71312 0xf9426286e11f52)) (q (w 0x203c72d88450e5a 0x6b40da81a5124a 0x276c4dc88e30f3e 0xeb44a0841d06de) (w 0x27d41af8291085a 0x27b42bc80290fce 0x3fdc1d789070352 0x232c0988f148dc3))) (q (q (w 0x4241ac8ca9052a 0xe142e886c305fa 0x96473987c70706 0x26e447186e107e6) (w 0x1e841d6894113b6 0x15e401487e713ea 0xebc48381a913da 0x3dc4c48ff70f06)) (q (w 0x1d9c2328fe481ef 0x6b40a989248dc3 0x13f4284860b0e5a 0xf1c1e48c4d0e72) (w 0x20044f88f830dc2 0xdbc07b86970d4e 0x10d421683ad1282 0x15e401487e70522)))) (q (q (q (w 0xebc48381a913da 0x1ee436d835f1fee 0x27d40d489ed1422 0x2ada014c0290fce) (w 0xa44ce40f78d72 0x6a61f383868053 0xa463f383430e65 0x380a21ac2691f21)) (q (w 0x39dc4e1450980c6 0x30343ca8ae91bb2 0x1b861d383490fce 0x1afc39e86cd1f01) (w 0x3612366c5150136 0x2602396c79313b2 0x1cce21e8443069a 0x73c55e89811f19))) (q (q (w 0x8547f0479f8e66 0x1e6c1d38a9a914b 0x241e0b28e5e91c7 0x249653d8de9196d) (w 0x250603783b3056d 0x29a24adc58d1d9d 0xf1a0a0cdd90282 0x25ca4c4c3fb06ca)) (q (w 0x10fa014c0291fc6 0x290c1e449738692 0x26e600c836b133b 0xf1c1e2836d1485) (w 0x1f6c3ee89b916ba 0x17c77d49b98f5e 0x15745fa88e880bf 0x2cac46c857d1812))))))) (q (q (q (q (q (q (w 0x272e3c18049008a 0x17241ef8aa71119 0x275600b800d002a 0xf7c4468cc5154d) (w 0x35ec451824f13aa 0x3400a83a11172 0x17542b5875f002e 0x11402389dd11d2)) (q (w 0x275645e879b11b2 0x31f44edcda10271 0x182427d86fb0b66 0x231c4698e130ada) (w 0x23140db85d50ad6 0x275400b8015001a 0xa43bd8591090e 0x27744748bc70f32))) (q (q (w 0x5400f8045008e 0x1e6c46c8017001a 0x34f24eac12f117a 0x18ac5ef8e350416) (w 0x23344708fa11f66 0x1724231846f08ae 0x396c2618e8b098a 0xf7c4468bc5144e)) (q (w 0x1bec45181011172 0x1e847098e731af6 0x231c469803913aa 0x1dec3b1875506ca) (w 0x17542b587990052 0x5c0068015003e 0x11402389dd11d2 0x275645e879b11b2)))) (q (q (q (w 0x22a645483a91de5 0x275645e8bc713aa 0x3a22454c8a9178d 0x40400b800d002a) (w 0x27b64628fd713cf 0x27c600b800d002a 0x16424984fd17dd 0x32ea4fac1d308ee)) (q (w 0x15cc4fa88cd0fd6 0x22c435088d91152 0x1e640148bc7074e 0x277460b85f703a6) (w 0x27c43cd8045008e 0x171404f89d5117a 0xf8445148a993aa 0xe8445c88a913ab))) (q (q (w 0x3400a8bc713e2 0x22e2454c8bd002e 0x3a241ea89dd8202 0x27c600b800d002a) (w 0x22a44f6c3fb13d9 0x22f400b800d002a 0xd944f6839e9153 0x11c00b8015001a)) (q (w 0x22a645e88a9008a 0x275245ec1011145 0x5c006801501ea 0x27d607d88b913db) (w 0x23824cec1011339 0xe9445c88b1165e 0x2d441f3899d14aa 0x1d7c3c985cd11d2))))) (q (q (q (q (w 0x28fc2ae88cd0eca 0x27d47b38c310af6 0x5c0068045002a 0x22a43c180490086) (w 0xf8445c499d8ace 0x30b407a80fb1146 0x5c0068015133a 0x4340d28132933b)) (q (w 0x8c0f18c449423 0xc0408088b914f6 0x27fc3a8851f0712 0x228c05885ff0a96) (w 0x331c0bd81350266 0x5c00680150222 0x289a52ac8a90f06 0x23a45618b5107ce))) (q (q (w 0x15742e68a3f0f26 0x1f72530c049008a 0x295446c4aa78fce 0x3400a801f14c2) (w 0x267400b89f51ece 0x238252ac8a90f06 0x391c2448ac50d5a 0x19cc472850118e2)) (q (w 0x1d2428e8d170df2 0x15b4301854b036a 0xe42ea8fbd07ea 0xd4c1c48301118e) (w 0x1e0c4ce8e930222 0x11451f44899152 0x298446c4ac58092 0x5400f88e90912)))) (q (q (q (w 0x5c4fa8f67001a 0x122652a88a90f06 0x2e8a530c7931589 0x4cc18080b1036e) (w 0x5ec7498389026a 0x1ef453088d90222 0xe445c83530912 0x3400a801f11a6)) (q (w 0x267400b89f51ece 0x22f2244c8a90f06 0x5c0068015198e 0x6b445e4a619152) (w 0x15742e68605158b 0x1142448a6111b2 0x3400a801f0092 0x267400b89f51ece))) (q (q (w 0x19cc1c4448994aa 0x39c435b88b093eb 0x1be44728c711c8e 0x1d241c48d170ce6) (w 0x152c1f983f50ea2 0x4442ea8d611f7a 0x194252ac4871152 0x3c22530cacf004e)) (q (w 0x9746384ae9836a 0x1e0c59583890602 0x3eb41c44aeb8222 0x40445c83531d26) (w 0x4cc45181b5036e 0x164452a8cc702f6 0x234c01c853f0222 0x12240068015003e)))))) (q (q (q (q (q (w 0x1e0c4ce80171ece 0x15fc2444a559152 0x7a5ddca5511b2 0x3400a8017158a) (w 0x2f1e3de8ba2977b 0x267400b81351ecd 0x234c01c8bc697b7 0x22341638db0978f)) (q (w 0x1d7c1e38e5b07be 0x5c00680150eca 0x116437184d297bb 0x1bec52084ff0b6e) (w 0x1d416882211c26 0x13042c98173059e 0x2b0c2fa8535078a 0x23a45ee85650b9a))) (q (q (w 0x8040f18efd178e 0x22c45ed804f14f6 0x14945de88b91b56 0x209c4198bbb119a) (w 0xf9c180880d012a 0xe402283870712 0x27c02488c711a6 0x1e0c4ce84890142)) (q (w 0x67c52a88d91152 0x228c0db81a5036a 0x5c00f8f67035a 0x26ea050c00d002a) (w 0xf14043876f05d2 0x12d42d381730792 0x17d447085350a6e 0x1ffc5e38db91586)))) (q (q (q (w 0x231c4698039001a 0xf9c100809f012e 0x209e19d8bfc859f 0x209c4588b690529) (w 0xfcc44d83df111a 0xf9c1c082cf05f6 0x424460800d002a 0x22a400b8f6714f6)) (q (w 0x122452a88d90afe 0x234c1098c52859f 0x2392413c8a9118e 0x23846a58a3b0d6a) (w 0x22a446388d30d76 0x23941a482b091cb 0xb3c53a88271162 0x6d40cf80470086))) (q (q (w 0x228c0db88c1034a 0x3400a801f035a 0x28453d82010262 0x22a43c180171ece) (w 0x12443008ed2859f 0x29d451d8027092a 0x6d445488c711a6 0x35dc5ee88b0904f)) (q (w 0x1a7c41383e707e6 0x1e5c3c9802911d2 0x15fc46682cf0aca 0x231c46980450a4a) (w 0x295446c84890092 0x7c0d688a3036a 0x804098800d002a 0x5c7b380a114f6))))) (q (q (q (q (w 0x27744548783133a 0x5400f81ad1146 0x28600b8f67001a 0xf9c35a8f7b0051) (w 0xeb41a48439056a 0x234c6ea81391162 0x2840238043118e 0x2364244857f119a)) (q (w 0x1e0c4ce8f6714aa 0x3400a801f1152 0x4040ef42cf802e 0x27e04f8097059e) (w 0x22f2167c05917d9 0x209e2b285cd1af6 0x7c02480450f2e 0x149400b800d002a))) (q (q (w 0x23a41f68f7e917b 0x22a446388d30f26 0x11445e8029104e 0x3400a801f0092) (w 0x26747b38525002e 0x233405088a90f06 0x295446c84890afe 0x5c00a800d118a)) (q (w 0x2d5c45c409f813e 0xbba45ec8a9013e 0x130c37582c70686 0x130a472c5c10b92) (w 0xd0c57f82ef058e 0x18142e68ba513bb 0x1bec0144ac391ca 0xfd437c8a410d2a)))) (q (q (q (w 0x2d447098e730ede 0x18244748e5b0a06 0x17342a985ed13a2 0x231c4698039174a) (w 0x23344548049008e 0x277457fc0970afe 0x2b0c2db85b30f6e 0x295446c848911ca)) (q (w 0x7c4548783133a 0x277600b800d002a 0x181427d87b715fd 0x1bcc2618ba50b9a) (w 0x277436d86d50dd6 0x3f5c1ef888d11ca 0x12244548783133a 0xf844518a5511b2))) (q (q (w 0x5400b801f1172 0x22f4050809f001a 0x1f1c37f8c44813f 0x4e41be804f00aa) (w 0x5c00680150266 0x22a41ad83590e96 0x23343cb8029158a 0x1764292857f0aca)) (q (w 0x7c02480450b9a 0x3d9c244800d002a 0x23643c1899d002e 0x27c1a988b914aa) (w 0x15fc46640a19152 0x2ba46228135009e 0x39cc3e483f506fa 0x3400a801f0142)))))))) (q (q (q (q (q (q (q (w 0x267400b8f670912 0x1d2c52a88d90f06 0x22a404f835b06b2 0x11429288268143) (w 0x295446c889b0f26 0x7c7b380a10092 0x267400b800d002a 0x22a404f83531172)) (q (w 0x27a050c0fb013f 0x27e05088b913da 0x28614780b30525 0x15742e68d1b1151) (w 0x1e4c4748049008a 0x27c2be8525176a 0x23044e88a268167 0x1e4c2e68a430166))) (q (q (w 0x14942be8bb50aba 0x12402280150202 0x25c04f88a90f06 0x3d9c6aa88b0808b) (w 0x22a400b83af075a 0x364c18286768093 0x974350838f0e9e 0x13d409a817b0092)) (q (w 0x231c46980391dca 0x3d9c088899d0f06 0x2364454801701f6 0x11c52d88b1008a) (w 0x5ec7e440498086 0xe427a8097826a 0x26743c188c711a6 0x22c447088a90222)))) (q (q (q (w 0xf8c4468a5b0092 0x3d9c02288d9008e 0x5c451804301f6 0x404460800d002a) (w 0x10e0808e888073 0xeda01cc9e70071 0x11621f843d0676 0x3d9c4e583e717e5)) (q (w 0x74c1ef888d01ea 0x27c00b800d002a 0x22a401c88b906a6 0x3400a89d51182) (w 0x27c401c88b9002e 0xd2435d873e801b 0x5e1af8aa2802b 0xe620087af1fd1))) (q (q (w 0xa2023c6690f39 0x281c01440498d5a 0x2ce3348482813f 0x1c5213dc66904f5) (w 0x19a424244838cd2 0x122631b8028890b 0x190a261c63d0051 0x1a14014455d8cd2)) (q (w 0x18f634380288c6f 0xa2321c70b0051 0x1a4401446858d16 0x1a2e34680288d0f) (w 0xa2346c68f0051 0x19a413f468f8d2a 0x9e6334827884ff 0xa2348c6691191))))) (q (q (q (q (w 0x1abc01446958d66 0x1abe3cc80288d5b 0xa2359c6690d81 0x1ad401446b78d6e) (w 0x1b063cb80288d6b 0xa2385c7910051 0x9c4014467f8cfe 0x18fe31f802884e3)) (q (w 0xa2341c6830051 0x1c3401447058e0a 0x11fe23f80288e1b 0xa2139c2730051) (w 0x1a24014426b84d6 0x9be13780288d13 0xa213ac2750051 0x2be401447159512))) (q (q (w 0x1e4656580288e97 0xa23cbcae30051 0x2e2c01447999692 0x200633488008f3b) (w 0xa2413cbf70051 0x322401448a996aa 0x22e667580289163 0xa245ecced0051)) (q (w 0x322c01448c19756 0x23266848028918f 0xa2466caad0051 0x368c01448d396c6) (w 0x238658b802891b3 0xa2472cdb30051 0xf2c01448e99b6e 0x267660280288797)))) (q (q (q (w 0xa24e5cad30051 0x340c01449d19b52 0x1c4e389802893ab 0xa24eecb590051) (w 0x25ac01446678cce 0x254e4a9802892d7 0xa24f3c6691c81 0x1cc401449ed9666)) (q (w 0x27c661c80288e63 0xa2503ca8d0051 0x19a45b845638ac6 0x296e6ce802894ab) (w 0xa2544cdfb0051 0x18401446d38da6 0x65e0cb802880c3 0xa21cec39d0051))) (q (q (w 0x34ac0144a8d9bb6 0x2ab63348e949547 0xa2561c6691d55 0x3cec0144ac59c3e) (w 0x9f6334827c9597 0xa2569cd310051 0x3d840144ae39daa 0x2bfe3348ea295f3)) (q (w 0xa258bcc430051 0x3ee40144b3396f2 0x2d567cf80289693 0x3f4a58dcb1b0051) (w 0x35940144b598cd2 0x2da67df802896c7 0x1b5a014c6b10051 0x19a436646b18cd2)))))) (q (q (q (q (q (w 0x1c3c20487de8cd3 0x1b5e5a285608d9b 0x1ad435782710d0d 0x1afc28a8f7c968b) (w 0xf5402188b48a2b 0x2dc62bf855a8087 0x2de62ec8c970c09 0x2b325c5cc2712ed)) (q (w 0xb40544acd807a 0x282416083c30782 0x53454288ff05ee 0x3426b84e30102) (w 0xf0e23c8ca28783 0x2a2502c00d1409 0x3452740a9801a 0x260600689809413))) (q (q (w 0x269a4cac00d1329 0x3418749a7801a 0xcce0068332861f 0x2762499c00d1265) (w 0x343fa49d9801a 0xc36006830c8feb 0x287a4f0c00d13c1 0x3460e4a1f801a)) (q (w 0x26de00689b6949f 0x29ba259c00d0965 0x343494a6f801a 0x114e00684528d27) (w 0x29da25fc00d097d 0x3425e4a77801a 0x11560068454897b 0x2a12227c00d089d)))) (q (q (q (w 0x3460c4a85801a 0x26a600689a89757 0x2a7a54cc00d1531 0x344664a9f801a) (w 0x2ed60068d50919b 0x2af25ddc00d1a4d 0x344e54abd801a 0x2b560068ad49397)) (q (w 0x2c425dec00d1bf1 0x3459a4b11801a 0x29960068a64966b 0x2c2a554c00d1551) (w 0x346ec4b0b801a 0xe76006839c978f 0x3bc25edc00d1d5d 0x346f24bdd801a))) (q (q (w 0x2fb60068f4a97bf 0x35f2565c00d1595 0x3479e4bef801a 0x2be60068af897e7) (w 0x3d1a5fac00d1ed9 0x340bf4bf7801a 0x2ff60068fdc82ff 0x2f2a602c00d1e71)) (q (w 0x345b44bcb801a 0x30260068fa496d3 0x3eda606c00d1be5 0x347f34c19801a) (w 0x14ce0068532983b 0x1b82148c00d0521 0x3439646e1801a 0x1cce00687328e5b))))) (q (q (q (q (w 0x241a3cfc00d0f3d 0x340a04907801a 0x360068fee8283 0x260405488dd0871) (w 0x14943608772985b 0x30e6357839e9863 0x146c24385910a79 0x153c2a58ae918e2)) (q (w 0x358408883f307ea 0x3ba2621c5d50bf2 0x311600c82c3077e 0x313614982d50529) (w 0x99a627c33b16b5 0x2a12133c36b0592 0x314e68a8bfd038a 0xc2c0c580cb0151))) (q (q (w 0xcc08240cb887a 0x322e08581349913 0xe525a3c36b168d 0x10bc5328ca3823e) (w 0x27643ee442f8766 0xb961d482e49977 0x2782370c4070dc1 0x2f1a662cb1b00d2)) (q (w 0x100e172843b0806 0x31ea675c9810791 0x1b4c04f839b0096 0x303a1cdc2710d5e) (w 0x3d32358cbad0d62 0xd9c3b946d3877e 0x51a63dc63f0d5e 0x15fc38a4ced978e)))) (q (q (q (w 0x341635a868c9a07 0x14b2684c6430fb1 0x7144d34d1b88fe 0x2d52201c4031a4f) (w 0x4044904b5581de 0x3d6a698c3e31a57 0x53460e4d3598ba 0x29be5378a8505c6)) (q (w 0x354638586430fb5 0x355602484891665 0x11525a5c3b31695 0x2af44994d658c76) (w 0x35f61ef89569aef 0x255a0eac1d51199 0x23366be896f1a62 0x272a4abc30b04ed))) (q (q (w 0x272e6fa88d9134e 0x156c3ef80b30c85 0x1c2c1398cc09a63 0x18fc1358b489983) (w 0x9ac35a8db49693 0x1ae45404d7d844e 0x3a146bb89b89b0b 0x1abc7164d778fce)) (q (w 0x368e24480f69b3b 0x23341df80ed003d 0x36ae7228da981fe 0x1cda6d8c6bf1bcd) (w 0x1bc435d82ef062a 0x11fc6b94db3846a 0xf844904db58d82 0x2a1a6eccda91b6f))))))) (q (q (q (q (q (q (w 0x25ba543c18b0312 0x110a6edcdd91eb6 0x25bc1d68a830e4a 0x29c406080bf07c2) (w 0x313c11282c305de 0x266419d8ddb0022 0x36a449088cd1b56 0x1cb66fa872c9507)) (q (w 0x2a267c08f2f1511 0x29a204fccc5013d 0x2c1e5e3826d160e 0xcf619e832f0151) (w 0x313e46683bf1d71 0x2af454283fd0875 0x1a1a662cd150382 0x2ed47824da988ea))) (q (q (w 0x44404b4bb59f6a 0x274c4d889e31856 0x240c3bf8a83127a 0x36ae6d58998812f) (w 0x1b4e1f086d31241 0x376e00c80110209 0x37c1cf8f2d0ac1 0x25ba6f2c79b01b6)) (q (w 0xe8469a4de79bb2 0x391269ac8cd0ef2 0x122c6374de98202 0x313c6db4aef95de) (w 0x3d5c1e34c4f92de 0x2e641f38b470586 0x1dd46668a83127a 0x3be4466822d0de2)))) (q (q (q (w 0x7e07c80e9003e 0x379a5a3c5371375 0x233435c84691a22 0x2cc6e38c209b6f) (w 0x32cc6f489989be7 0x1b4c4b74de98ef2 0x3daa369c8cd1bd2 0x25bc1f08921077e)) (q (w 0x3d6a6f4ca83119a 0x1b4c6f48df98456 0x286a369cdb7119a 0x85c10387f31a46) (w 0x133c026845e9437 0x286c5298acf0526 0x31bc23c886510ba 0x240c369898504ba))) (q (q (w 0x1a843bf89b111b6 0x36dc4f584870a7e 0x313a369ca83127a 0x26143cd81231a5e) (w 0x1dfc33c8c6f04a2 0x36dc4f5862b0d42 0x313e3698a83127a 0x371c4c28b2f1df1)) (q (w 0x27ac3698c4f08ea 0x1b4e541893d1b6e 0xcaa577caef14a5 0x363c6dd883b19ba) (w 0x308402c8f311436 0x8544b780fb1206 0x26c446d862b15de 0x1dfc46682d113a6))))) (q (q (q (q (w 0x97436989c70d42 0x286e541893d130a 0xc7c627ca971eb5 0x9744e389031e62) (w 0x2334541893d130a 0x233437886d301f6 0x27aa697ca1b13d6 0x7e4c28a1b003e)) (q (w 0x81417d8cdd188d 0xb3c79881090426 0x7c4818c2100b2 0x29d41a983890302) (w 0x261412e8d2f12de 0x2a0c49e86a10efe 0xcaa00fc6d3138e 0x286e05b883d0346))) (q (q (w 0x240c02c8df30271 0x2a0c49e80b31b8e 0x271e00f86d3138e 0x34d44cc810118f1) (w 0x7c6e38903138e 0x7e6f386d30166 0x23343788343189d 0x1b4e4f58dd912de)) (q (w 0x32cc07d80971309 0x37644b78779003e 0x37e41ed89990da6 0x34ac6ec896f119a) (w 0x2f3200fcdd912de 0x25e46686eb0de6 0x30c44f18c2b09e9 0x24844c280970f66)))) (q (q (q (w 0x34d4481863f152e 0x3ec7ad810106be 0xd0c6ec896f0ef2 0x274c4d888db1b56) (w 0x7c541893d119a 0x25e2a18752803f 0x182a27accaf1bdd 0x2fda369c4ff0b6e)) (q (w 0x2eca466c3bf17ba 0x16dc6c448db80ba 0x19d2481cc9d1b7a 0x13da490c4ef09e6) (w 0x15ec66c493d8ade 0x1ae45048ab692df 0x155c3508920930b 0xbac30d8af49333))) (q (q (w 0x11a41d28adb090a 0x35b4242461b8eea 0x11a41d285890b86 0x25021d2c7750c36) (w 0x264c1a48a5f0cb6 0x163c0378d3b07aa 0xd245a5461b8d76 0xf461e889508cb7)) (q (w 0xf424a0c06f14ae 0x196c4c98941067e 0x15e47b943d18d76 0x6b4499891a9283) (w 0x26c62768609033e 0x277c47e801f09e2 0x23f42bc89411326 0xe921e8c01f07a2)))))) (q (q (q (q (q (w 0x1aec1b783d10c36 0x1a7c12889c11926 0x13bc2ab89210cfa 0xe964cc893709e6) (w 0xe944eb86991241 0x155c64943a58aae 0x264c0e9893287a3 0xf8448d461b87aa)) (q (w 0x186e1e889df0c36 0x3dc37883df12a1 0xe9431589d70c52 0x1641ef82208cfb) (w 0x160441788fd06e6 0x11843ba8d6d10c2 0x13c427686030b62 0x115c2ba89d7094a))) (q (q (w 0x273c2478493004a 0x270434f893d0aea 0x18cc30d801f0cfa 0xe943a7874d0c56) (w 0x13c427784ed0aae 0x15243a689208443 0x186e6ac8460874b 0x277a33ec6ab12dd)) (q (w 0x1f94698482f9926 0x25fc4d583e70bce 0x179c52781070246 0x8844e785250d82) (w 0x15bc00f882f12df 0x23f424385670aea 0x155c27684ef0cfa 0x16e407a891a9333)))) (q (q (q (w 0x13c42768603138f 0x854102861a93a7 0x15243a8851f06e6 0x274c00f858b12de) (w 0x13c427783d113be 0x155c4d284a5119e 0x2664249848f00a2 0x13b4355867d11fa)) (q (w 0x23f230dc48709de 0x24cc4c9894113a6 0x180c4ef81611236 0x32740cf84f109da) (w 0x5862ab8c930aea 0x2a2388c7e50e21 0x1a343b3826f11b2 0x1c9c38884810f32))) (q (q (w 0xf444ef86430fca 0x24dc24382210d6a 0x5860b0801f0c36 0xa63ba82350051) (w 0xf46360847f0d0d 0x7400d80131105 0x1c3c01c8f748c37 0x37d43b281cf19d6)) (q (w 0x1f9c55e86cd0f5e 0x26da388c93303a6 0x7a393c0a30132 0x74c00f45898b12) (w 0x1e663f4801e83a7 0x7a2c5c58b003d 0x183400f47e98fd6 0x7460e8801e8c1b))))) (q (q (q (q (w 0x7a0e6c1cd003d 0x1f9400f45c58b8a 0x171e2e3801e8fcb 0x7a2e1c5c3003d) (w 0x179c00f450d8a1a 0x178e2f1801e8bcf 0x7a2f2c5e5003d 0x17a400f45eb8bd6)) (q (w 0x183e307801e8bd3 0x7a308c611003d 0x144c00f45118a22 0x185e30b801e8a27) (w 0x7a28bc517003d 0x186400f46138c26 0x163e2c7801e8c33 0x7a2c1c583003d))) (q (q (w 0x15f400f45858b0a 0x185630a801e8afb 0x7a0ecc1d9003d 0x16fc00f45bd8b7a) (w 0x17862f0801e8b7f 0x7a0e4c1c9003d 0x70c00f41c7838e 0x76e0ed801e8387)) (q (w 0x7a0ebc1d7003d 0x187400f46278c4e 0x1886310801e8c3b 0x7a311c623003d) (w 0x189400f461f8c3e 0x17ce2fc85f2803f 0x14622fac5f90be9 0x17e42c845198bf2)))) (q (q (q (w 0x172e2fc85ca8b23 0x1fb20efc5f903bd 0x1aec5d345f98bf2 0x1fae2e08ba48c4b) (w 0x32366c7e70d99 0x161c68d400d874e 0x233e0c68a868fdb 0x3f3232dc6bf0cb5)) (q (w 0x1e1c7de45778aee 0x13de3c584f68f0f 0x35da201c3a90805 0xecc04f49338802) (w 0x25be1d98b06813f 0x3d720bec78902f9 0x1a8c1674999896a 0x26963c5893c859f))) (q (q (w 0x2bfa0bbc17902ed 0x15c4673417994aa 0x274e3c78faa936f 0x28ea04ec7850139) (w 0x1ad41cd49e38f1a 0x27ae3c68fc88737 0x28262c781d90c4d 0x2a44d3870d0e79)) (q (w 0x189c0c781db1477 0x179c46b4a558c3a 0x297e288873e94af 0x1e2c27884ef0749) (w 0x1884066861c874b 0x2a1e23f8b709507 0x58411089c10d82 0xd845b14af58a4a))))))))) (q (q (q (q (q (q (q (q (w 0x170c2de88830c36 0x2bfe29e810301de 0x8e412180fb1c75 0x11a43cb849f0932) (w 0x2c1e356858916aa 0x20ba57fc45715fd 0xe925a5c78111a6 0xe925a5cb4b0d3e)) (q (w 0x2c5c49b4b638d4a 0x4444ef805912fe 0x2d8c2a78c930926 0x1e045a589d70d4a) (w 0x273c47e89c10902 0x159c2be858b0b12 0x2d2e27884ef09da 0x123c28d8aff13bd))) (q (q (w 0x13bc27685491926 0x5844b4877909e2 0x2d2c3528aff8ade 0x14342e1861c974b) (w 0x186c67a882e974f 0x235c3608d370b7a 0x24c048808f174a 0x2e9c25584a9094a)) (q (w 0x2d2c0b089690ef2 0x186a5d2c9c113ae 0x235c67a8643164e 0x1dec3be878113be) (w 0x24c048808f174a 0x2e9c25584a9094a 0x1e044174b279696 0x1c1418689cf0fbe)))) (q (q (q (w 0x16f430d8b6b11d2 0x1a54288861d003e 0x2c9e5a58ba7164e 0x1a64315877f1241) (w 0x2c9e4eb8b27174b 0x186a5e6c77d1925 0x1ae430e8adb0b7a 0x2d2c5d3851108d2)) (q (w 0x2e6a5eecb270eea 0x6240ee80a90592 0x16bc1b080fb0202 0x16f43108bed1506) (w 0xe92610c7ad0a4e 0x1e4c34f89cf0ade 0x308430d8cf50e16 0x1dd45d38bcd13be))) (q (q (w 0x2f744e08b4b164e 0x2f744e0816112d2 0x1dfc34f867a964f 0xacc441825104d6) (w 0x13bc08180fb01de 0x25a411c848709e6 0x30bc31242b382c2 0x324c4ef85e314ba)) (q (w 0xeb44bf89930f06 0x8e47308b270746 0x1dd435d816112d2 0x277a159c6bb0566) (w 0x23c3be878114ae 0x12a425280930122 0x13b433e4a578956 0xe944694b4b89de))))) (q (q (q (q (w 0x179c4e784810ade 0x121c52b8c9313be 0x2c9c15989370d56 0x16742d2853c8567) (w 0x170c5288464874b 0x1ae456d83a50c36 0x29463ba858908d2 0x2c9c52882b31381)) (q (w 0x248631589208567 0x24dc4a882111161 0xc7c54f83330db6 0x1e744f8870b0c86) (w 0x277c2f589210d2a 0xacc4eb85111926 0x2bfa458cb2714ae 0x275c45889c1174a))) (q (q (w 0x273c5938a570566 0x277c58b897e9163 0x24dc2a78c930222 0x23f44e08b631696) (w 0x159c2c585890aa2 0x13c427789cf1162 0x2c9c52b82b313ae 0x15442f3882e8aa3)) (q (w 0x12622a8cb2714ae 0x178423f88e91796 0x1a32458c5110b12 0x186a4a8c73d053e) (w 0x1c3438280a90bca 0x1264250846312a2 0x14442c48b27173a 0x186c2e1862692a3)))) (q (q (q (w 0x125c05483a5031e 0x125e2c48b2700da 0x1dcc5f6837517e5 0x169c2ce85a50bca) (w 0x1a0c24b84a31796 0x1de459386370e1a 0xdd64a885110b12 0x179424b8bcb0945)) (q (w 0xdd439e8a9f066e 0x14442c48779164e 0x17ac417433792a2 0xcdc382873d153e) (w 0x1a6449b89c10a22 0x154434b86a70d4a 0x2c9c52b82b313ae 0x269c19984668567))) (q (q (w 0x324c4ef85eb0f3a 0x2704288822114ae 0x2c9c159896902c2 0x2f343f289de8567) (w 0x40448d42b38566 0x13c427686030b72 0x3ec47e43378566 0xcdc1bac2b30af2)) (q (w 0x154666b82b2892f 0x15244bf851b181d 0x16c417589cf14f6 0x1dd427884ef0aa2) (w 0x8843cb82010912 0x125c4b481611382 0x27b40308d1289df 0x235c47e83d1133a)))))) (q (q (q (q (q (w 0x23c277856b0af2 0x12a425280930122 0x1ab424482b30956 0x270423482210f2e) (w 0x18624b896902c2 0x13cc0308e1313bd 0x271c159406189e2 0x127c090806a89df)) (q (w 0x267423f87150632 0x2482035c69507a2 0x15e44d8449f8d32 0xacc4a0899309e2) (w 0x25a22d3cc9313be 0x13bc2a8461b866e 0x25a2277c5a711fa 0x1494035822106ea))) (q (q (w 0x23c277856b11ae 0x12a425280930122 0x23f42c682b30956 0x15d430d406b8b4e) (w 0x1ac1bac9c102c2 0x3b4441406b8566 0x277c2dc8b491236 0x13cc2768e130c06)) (q (w 0x270423582b309e2 0x180a0b0c22102c2 0x24dc3538d810f72 0x13b419b896902c2) (w 0x1844eb82b309e2 0x277a035c06b08ae 0x1a544ce8c930c86 0x167c5e541618442)))) (q (q (q (w 0x1b0423f88e909db 0x58407d896889df 0x15d44e0857911fa 0xacc035856b11ae) (w 0x24c04884a50952 0x2be2035c4ab011e 0x127c2bf875909de 0x186035806113ae)) (q (w 0x11fc38a84ed1c45 0x25a4110863f0986 0x1ac3b6876100c2 0x36c0bf40618afe) (w 0x1c5434a83a509ba 0x88457a84c308fe 0x14f43b787670ec2 0x5863ac857f0eda))) (q (q (w 0x1840b0849712d1 0x15ac19b406180d6 0x1861598061139e 0x23f407c80e91105) (w 0x25a4110863f0b4e 0xacc1ba806b00c2 0x16e42ba8cd680c3 0xf6c00b899280d7)) (q (w 0x11fc4648b711486 0x33c403589c10afe 0x235c4bf85250202 0x1e043c1896913be) (w 0x1dec2ab877d0efe 0x24c048808f00c2 0xacc25584a9094a 0x1ae288801e80c3))))) (q (q (q (q (w 0x23e28981db003d 0x330a048c1c90151 0x1aec687409384a2 0x16ac2d6877282c3) (w 0x8862d286f682ff 0x10f422184051509 0x1d3c1bf86788567 0xb9620182e4866f)) (q (w 0x9121bac01d18a9 0x189a1bfc00f0032 0x7bc13c43a58a1a 0x125e0308a148807) (w 0x319a24fc0611661 0x1843ff44a580c2 0x12ae03088708953 0x25226ec0611019))) (q (q (w 0x184407409580c2 0x13be030881289db 0x21da278c0611005 0x18444044f380c2) (w 0x169603087fc8aa3 0x12ba2d3c0610fe1 0x1842dd44af80c2 0x186e030886c8b77)) (q (w 0x32da31bc0611481 0x184668468380c2 0x1dee0308cb88def 0x205a3f8c0611929) (w 0x18469247fd80c2 0x200e0308ba28fff 0x1fe2406c0611a59 0x1846f847f980c2)))) (q (q (q (w 0x204e0308e16901f 0x363a40bc0611b91 0x1846c9482f80c2 0x6ee03081ba90db) (w 0x69a42ac06110a9 0x18467941a780c2 0x21de0308d6a90e3 0x68a194c0610651)) (q (w 0x18469441a380c2 0x220e0308d7e9103 0x3dba464c06113c5 0x18428348d780c2) (w 0x232e03088ca8a0f 0x27aa474c06118f9 0x18479148fd80c2 0x24860308d3c9237))) (q (q (w 0x2a49bc0611b3d 0x184492400b80c2 0x1860308a1a924b 0x12a2058c0b10fe1) (w 0x16f463b49418fee 0x217422f49518b86 0x25a657c8b6890bb 0x117c4bfc85f0955)) (q (w 0x1b042928a869327 0x27063858d089363 0x271e0ed834d087d 0x22c2434c8691111) (w 0x1b0423f8b710d2a 0x16f471948b18a4a 0xbac56d89cf8b86 0x16f44fc49d788d2))))))) (q (q (q (q (q (q (w 0x398458e49df8a4e 0x72451d49e38eea 0x17d24f5c7e903b6 0x2b6c1ba49f18b52) (w 0x1e5c583896b08ca 0x12243ba846913be 0xf541ed8cce942b 0x7c46024a1b87b2)) (q (w 0x1ec436c866706fe 0x1c147308adb0dd2 0x226438046d98912 0x10ec0ed89809133) (w 0x1b41584a3b9a2a 0x1e4c2f387dc9483 0x295e35f8a5e94a3 0x146252fc1d3087d))) (q (q (w 0xc9424f4a878136 0x3cc4628820f0642 0x2bd612e8059059e 0x2a257cc517003d) (w 0x1cea57fc1c903b6 0x1df45a84b178666 0x1a840888a2e963b 0x1be458b4b2784ba)) (q (w 0xffc4c087c70a2e 0x1be47604b3187ce 0x2cc43e381ad0af2 0x2cc42dc834307ce) (w 0x50c2214b498f42 0x1b0423f859e8287 0x2d2e2f3855a8b3f 0x2c125b1c4fd1ae1)))) (q (q (q (w 0xcfc1574b05867e 0x8c41d182710d6a 0x10f40e48a6496d3 0x325b8c3ad0876) (w 0x2dc25cec9e103b6 0x298c1704b718802 0x1d5c3d883c5142e 0x10f453288dd0312)) (q (w 0xb861d6835f0876 0x23762b785d50139 0x2e8e1f380ab1191 0x2e9635f834916d5) (w 0x10ea55fc6bf157d 0xd2c3344bcd93c2 0x1b34048801e8697 0x24628885e7011e))) (q (q (w 0x19a60e485e9003d 0x2f760e083ff087d 0x1f1c5a882591b0d 0x2fce3d0877d070a) (w 0x2702607cc690c6d 0x145c39e4c2b8bc6 0x313e4c083c6988f 0x2a646fb88cf134d)) (q (w 0x29e45054a998742 0x160c0484a0b8fbe 0x29e60e880a88123 0x345262ac69f1ab5) (w 0x5346754c678fd2 0x399263cca65068e 0x324e4cf8c7d8202 0x3bc53181031135))))) (q (q (q (q (w 0x115c6b74c958ef2 0x324c1d68c94993b 0x27845bd8ad49927 0x1b0c62a4ad58f36) (w 0x1af45404b7b8d8a 0x93c25884b8992b 0x172471944b187f6 0x32be4cf8c1d0b82)) (q (w 0x209a60cc6eb1831 0x273c3134cb78e1a 0x12243454cb98b12 0x319610b8c64999f) (w 0xefc0a883c11135 0x32ba1e0c1531c66 0x5c61e0841d02e2 0xb0426c80d10151))) (q (q (w 0xcc47f802b05ee 0x5cc0a8814d1136 0x33aa1e0c3bf0106 0x1f404084d99756) (w 0x38cc3d98153183a 0x5c453789070782 0x226c0408c1882e3 0x5c425b84c11dce)) (q (w 0x2d5c1564171877e 0xecc0348a7504a2 0x42412a87f28783 0x23fe6918f35070a) (w 0x12a424f88670785 0x29ea1e1c111021a 0x5c449349078426 0x36720b8c3e11272)))) (q (q (q (w 0x292a49cc3a704e2 0x3bc7a44a4b8fd2 0x4cc058813494df 0x1b0c1818c6a8163) (w 0x2d443e383850156 0x2e7260cc3e71302 0x1fa421d4b9d8fd2 0x2e761d38349173a)) (q (w 0x29ba60ec3271a39 0x32aa657c77918ba 0x3ec47580550af6 0x334607788a29957) (w 0x335e07781030965 0x32ae4898cab1d91 0x110266cc5d51d85 0x3e5a673c7e903b2))) (q (q (w 0x1d243a68aa50702 0x14fc24389a502f2 0x10e20bcc5d50ade 0x1ad4346826f178e) (w 0x33ce37c83b30692 0x33d62ea8cd91d95 0xa541498e2b0655 0x12a43048839091a)) (q (w 0x1aac67a81bb09ba 0x44c1c08cf31216 0x107449e85490a96 0x14fc240856f025e) (w 0x39cc4558915090e 0xf9c68b877d0baa 0xcaa679caa507ea 0xf92684c295189a)))))) (q (q (q (q (q (w 0x1fdc0f682031ca2 0x1d343648d0900a2 0x21dc68b8cf30e02 0x13ec4248839113a) (w 0x13bc26e80950952 0xe044758cf50376 0x1754088811306fa 0x22ac48a89370d56)) (q (w 0x244c1f983f50ad6 0x85c49141ed87da 0x80e1958049052e 0x80c0248d011245) (w 0x1fe441c889d0e02 0x220445584dd012a 0x27f41f24203922a 0x211c4308461042a))) (q (q (w 0x133401387f708ba 0x33642b48495052e 0x1be434682030a06 0x345c12882551102) (w 0x1d243a6851f0712 0xfcc0f6854b0ea2 0x17543c183ed07ea 0x22ac48a89370d56)) (q (w 0x14fc24384810ad6 0x80e5eb849483db 0xc0c44085010c06 0x1e9c08a8113070a) (w 0x27fc3e58ac10f52 0x1aac49b81ed154a 0x15ac3c188ab122a 0x219c44c41ed8baa)))) (q (q (q (w 0x1d243d3854908f6 0x17542b58aa50f96 0x15a605c8602852f 0x2b605680af0c11) (w 0x1a5c14b8da10405 0x94437c84750d1a 0x152433985010c06 0x2b041c283030e92)) (q (w 0x1f2c3d389ff022a 0x1ea4768853f1d36 0x17543c1856b154a 0x16c0018264815f) (w 0x20cc26684951102 0x2544e98877100a 0x1a5c30180af09ba 0x11d4339868d0a02))) (q (q (w 0xe142a482510606 0x1d243d487a70df2 0x1f2c56081150226 0x3b4474d89ff154a) (w 0x17542b5853f0f06 0x256c4b8405b9ac2 0x2be478892b12ce 0x4563a3866f1a2d)) (q (w 0x1522101c9b30f81 0xa5e2ea874d022a 0x152a101c2030711 0x3a921bec75106fa) (w 0x14062ea856b19b2 0xcac1078c510fe5 0x1b0c38045498516 0x1d26244865e8cdf))))) (q (q (q (q (w 0x9441c08d5d0d19 0x15a62b486048f53 0x291c47a83ad11d9 0x37e06f8fc68f83) (w 0x27e2402c02f02e5 0x310c47848778b1a 0x2f8c2dc890f01ea 0x12243568ab70db6)) (q (w 0x1dd42b5853f0f06 0xdf4101489988d2 0x1e0c12e86a1052e 0x26ce02d85d50ad6) (w 0xdf42a789f51a2d 0x12144d980af0222 0x17542b5853f0f06 0x2ada057c7a100b6))) (q (q (w 0x1224356889919a6 0x2be3228487015e 0x2f8c2b486e310fd 0x4440dd48999e32) (w 0x141423d86090f0e 0x18dc43c886b0df6 0x274e2ea84dd09e2 0x4444fac0f511e1)) (q (w 0x1bec34a87a90712 0x153a560c6f906fa 0x1a6410183810ce6 0x175402d837d052e) (w 0x1f825ebc7830ad6 0x2f5c4b183f31582 0x16e42d985b7121e 0x15ac3c18d171132)))) (q (q (q (w 0x16c1f983f50baa 0x121c05789710f42 0x2f1a057c963116e 0x166c31b4335866a) (w 0x180c0af86c309fe 0x16e45128e1b17c6 0x57e3d085d50ad6 0x13fc0888f450c6d)) (q (w 0x15a430186c30376 0x15ac3c18be30c0a 0xfcc1fa83ed0baa 0x1aa44b8459b80b6) (w 0xf9435a80491256 0x1b1c37d83890f52 0x6ec31b88450222 0xfcc1fa83ed0d06))) (q (q (w 0x1be41be88b712c6 0x1aa40da89f48d53 0x16dc2d9890f0baa 0xfd41f9815f0b36) (w 0x15ac3d08d1700b6 0x22dc05789670f06 0x2c8c478459b92c6 0x57c487859b01ea)) (q (w 0x345c02d83f507e6 0x2bc4b3856b0f42 0x242a057c963116e 0x404485459b85c2) (w 0x1f861a484388d53 0x16c1f681011225 0x2b060f6890a93eb 0x27d64fa83ad0202)))))))) (q (q (q (q (q (q (w 0x310e0778f1f142d 0x4040f68ac10ef2 0x57c70941ed93ea 0x175474e853f1d36) (w 0xfd43c181ed0ad6 0x80a0afc05b07e6 0x31c414b866b0ce6 0x17541be83f307ea)) (q (w 0x14142658be283db 0x137443c860302be 0x2bc74e83f30ad2 0xfd42b585d50f06) (w 0x153a335c5b900b6 0x17540888ae903da 0x99410787f290f3 0x1b0c1f282df03c6))) (q (q (w 0x21142a888350d92 0x19cc23d886510d6 0x3a742a583890a3e 0x1b2643384aa841f) (w 0x1d4c08a86c708f6 0x16dc2d9820f0a8a 0x7b42b480ad19b2 0x2bc0af83f307da)) (q (w 0x14fc74d87a10cd6 0x15ac709805b06fa 0x244a056c7830baa 0x2b43c3411594fe) (w 0x15ac07d8fbb0222 0x1fca056c66b015e 0x21e409a8683009e 0x17542a5851f15d2)))) (q (q (q (w 0x23ac7e08c4a82bf 0x57c0f18b42841f 0x29ec1ef820f0222 0xd4c57b8c9100b6) (w 0x1e0c2ea8e1306f6 0x57e056856b07c2 0x6ec5a984fb13a5 0xfd41f685d503da)) (q (w 0xecc3f041bb87e6 0x11ee07a815e83db 0x26bc48c89b312d5 0x2434560890b09f7) (w 0x57c1ef81ed08f6 0x16c1f380ad07c2 0x1a543d4828c88f7 0x24644d98da119b2))) (q (q (w 0x16c560890b0376 0xdec1a98af71922 0x1be41f0815f025e 0x15ac05685d51c26) (w 0x11ec53d41bb8f06 0x3384489428d815a 0xf8402d83ed051a 0x452146c0ad02be)) (q (w 0x16c1f680ad07c2 0x24644ad892288f7 0x209c242817917ae 0xce437c83e70a7e) (w 0xf7c4868bc70582 0x72c3c185d51c26 0x16c0af828d08f6 0x6ea02dc0ad07c2))))) (q (q (q (q (w 0x16c560890b09f6 0xa3423d81cb121a 0x2b40af83e107be 0xa043568a1480b7) (w 0x1d7c5c0838482f3 0x1a14128816b0eca 0x1e0c1bd80490d1a 0x122437c828106a6)) (q (w 0x162c0bc853f0902 0x2cbc49141bb80b6 0x11ee3d38d06851b 0x3b120ddc1bb0519) (w 0x248c27dc58f0a22 0x80c743862b1232 0x1214350825d143a 0x16c29f87830376))) (q (q (w 0x151c3e241bb86a6 0x19ec33b8a2f0e8e 0x80e3c186a104ba 0x188436c85bd1239) (w 0x7643f48049174e 0x1f141f685cd1226 0xa041b787830f8e 0xa340dd87750406)) (q (w 0x15163a3805b0b16 0x124c27e8c03003d 0x150c0ec8b431102 0x1734489851f0a82) (w 0x1f141f683f50ea6 0x1aac3d087c70a8a 0x80c0bc89190ade 0x16c3c1858b051a)))) (q (q (q (w 0x5e60dd8353122a 0x31041f383c11301 0x7641ef890d0676 0x16c0bc890b11aa) (w 0x5e407d890e82f3 0x6ee6d3843e82f3 0x1b6c3f48b310686 0x80e08889130f42)) (q (w 0x18b42d285db0a95 0xa363298ed70e9a 0x85c3fb835b1b31 0x1e0c3538cb5051a) (w 0x6fa146c5730222 0x4d4099817b00a6 0xd7c0888b191216 0xeb46a141bf9226))) (q (q (w 0x6fc491828d1216 0x211c424884b104a 0xb441018be307ca 0x22ac48a805b0f06) (w 0x23ac489836f0ae6 0xeb462141bf82f2 0x176c2dd42039216 0x340476b874d0a96)) (q (w 0x80c353821113fa 0x16c3c186e517c6 0x4444898573122a 0x6fc486817911d6) (w 0xc943f881368407 0xa3678d80590642 0x21b414183f30705 0x1c2141c1351b32)))))) (q (q (q (q (q (w 0x162424280718d72 0xa0c1464321960e 0x246402c813702ee 0x248c58c890b0642) (w 0x244c0df890d0406 0x245402d853f0f06 0x4441af85731156 0x10a0dfc17911d6)) (q (w 0x40c07783b913ba 0x19cc1ec890d195e 0xfb46c88c9f0706 0x15cc1bd81bf083a) (w 0x1de40bc88eb0222 0x80e3f48972837f 0x26ac1fa83f30161 0x15cc0df890f1a8a))) (q (q (w 0x22ac0bc88eb0222 0x11c35a417980b6 0x7f40fb82210562 0x12f45d584bb079a) (w 0x3b407f807d017e 0x3e14260815302e6 0x260428b86230bee 0x74c1a4820317ba)) (q (w 0x39ea0dfc5c50fd2 0x7de3f4879f0202 0x260428b85390c4d 0x74c0fb8203037e) (w 0x16c0dfc5c50fd2 0x7de1bd87bd0a7e 0x7f62c485110c4d 0x2a2141c5171301)))) (q (q (q (w 0x1b04667418d831a 0x94434b86f90cda 0x18fc13583d0851b 0xc8628980a884d7) (w 0x2a2192c52908a5 0x123a0e3c1d7038e 0x2d2a1e0c4cf0996 0x114e2be85250f26)) (q (w 0x2eea04fc39d013d 0x237444d439d806a 0x371c07488ad1116 0xfec0f645398166) (w 0x278421c41418282 0xab42a1c0690a83 0x10be1d5842f12de 0xadc017872f1565))) (q (q (w 0x4f453280a9115a 0xeac08d811f0246 0x10bc1368bc704d2 0x1a414f85408a8b) (w 0xeac2a28147828e 0x504217826d178e 0xeac0a08146853f 0x506217826d178e)) (q (w 0x121422785151115 0x9a404f80f90a7e 0x47c054811b053e 0x46e217826d0282) (w 0x46c23b856f19ed 0x4f453282b70d2e 0xa7c0a08107023e 0x1dfc21782510756))))) (q (q (q (q (w 0x1dfc67b411b813e 0x15bc23b869f0283 0x3419a896e828f 0x1d1c33b411b8236) (w 0xcd635d8970853f 0xa6403489e10729 0x3f4214cc11b0756 0x12fc25e84b30b96)) (q (w 0x12fe5348cec885f 0x3a444582251445 0x14564b3811b0066 0x14522a0c11b044e) (w 0x3a42a0888b046e 0xf7c4aa42378236 0x1506019811a8a2b 0x151604f83ab11b9))) (q (q (w 0x278428b80890c4d 0xeac1128ce70fd2 0x2260ec811b054a 0x339c3f48af913c1) (w 0x22425e85f703b2 0x7642c58dbf01ea 0x46c15283ab0a8a 0x3a404f80b31b8e)) (q (w 0x89428a40898f7a 0x2244568eb712da 0x2cc6e382370236 0x2262a080e9013e) (w 0x25744f9816912e9 0x89411482270dc2 0x226a0b4c09f0236 0x150404481690dc2)))) (q (q (q (w 0x12fa044c23701d2 0x1afc04441698756 0x29dc5328a9c8113 0xeac2c68ad91b7e) (w 0x12140748a67178e 0x51a113c09f13de 0xad444588ad04a2 0x36fc0838a65153a)) (q (w 0x299c5e383ab02d2 0x89c074809f13de 0xeac3708538828f 0x89c0a3858b013e) (w 0x51e2028ca2813f 0xeac0f78a9d14ca 0xcc04f41698236 0x22604481690236))) (q (q (w 0x27e5e384310639 0xeac14c813f0a85 0x22608d80890546 0x2a7c08f840f0729) (w 0x46e1d58269086a 0x3aea09fc0631c11 0xf4c4cb4169865e 0x3ec4b642278112)) (w 0x89e7588227046f 0x89c4b680890b2d 0x44f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,9866284677846362649636611053864856330289438392326),(6,1153027619761234080),(9,128657491853445),(10,9445795941159391469737),(11,140200686035098),(13,128657491853459),(14,128657491853475),(15,9445732883617782431840),(20,1062975417752035430),(22,41542594117089027226949866251921531013),(24,125357748953229),(28,1153061708313059521),(33,89070240825409),(34,633883637795493608715499864216),(35,1144050109400924263),(36,15638241382),(45,69825498636343),(46,9740205152083120300036),(47,70124191570778093304029317),(48,119685464129957286161620998),(53,9445732883617312669792),(56,8449581673792694190232),(57,900803498022609028),(68,106115154387097),(71,77379443782593027605930080),(72,9445881501855260352608),(73,1148524020133961767),(74,1823983139865886726),(75,36876591371252581406228503),(78,455617247499204227614418591817),(79,636373118400188471189978751129),(80,468396903785332753),(82,1062946280693899397),(83,9076798001593970114583),(84,11678236816),(86,572010484828921908),(87,6641399877020267503668),(88,1947329218741984937039550105174022),(89,13423403111),(101,77378373754333815217905815),(103,9445804952208547651729),(111,16778772627),(114,1253441),(123,129757741859017),(138,12885426204),(139,688330328327437770552456183826),(140,10256777044239291965458),(141,8560320675132556468377),(149,819742003801809042),(150,963857191877664914),(157,12215132311),(159,70124486732196270763614341),(160,31435871735624143372337174),(161,9445633791779986079881),(163,7121271975399778410649),(165,1270067323734286354),(175,684616968858951735),(176,1031423832081375395),(180,55617339998828973620756616),(181,100067035119783),(183,77380661420835825108852808),(184,139650929770549),(187,572022027553349663),(188,702631366697082908),(189,396364599655653401),(190,571991241227755547),(191,9076897086833690034331),(198,105015038714000),(203,7896035226495378194534),(208,396347005858979865),(209,14610114065644726198278),(211,15089873537195483340806),(212,860252403705200662),(215,292768063391244305),(220,3579082729848245305361),(221,77378373754329411197542422),(222,237708969987889299084955287558),(223,9371909865879796686944),(225,88521357631584),(227,95668317397088),(228,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,7121267469051036377190),(235,88520954880096),(236,106113677860960),(237,106113677795424),(239,5940563246247708852321),(246,869299193029853337),(249,9076653869361651818659),(251,869281048268824631),(253,1067481769849749549),(254,1153042464376094816),(257,869299193029853280),(263,83565836730392),(272,9076897086833958805682),(273,2028404384168011847711556643110916),(275,963870936913879126),(283,117658012532788),(285,70126147015730145602445445),(286,815242252061605928),(291,12886253632),(295,137451906982042),(305,10846928735012546469922),(306,10847144907794660253730),(307,1017909734395904163),(309,8560257634633377931366),(311,96218610196582),(312,100616656707686),(313,100616522457190),(314,100617059360870),(315,819750800968704165),(316,783718705347706983),(317,819747502366670951),(318,5071186779644190955904848104808551),(319,819750800901554279),(321,114911918678112),(326,1031442519617773607),(328,631420753780200194819241025624),(331,38387748668291065706119255),(335,4538430527368699109414),(340,8597047531194147020952),(341,1108007568621101254),(345,9445602261634725028000),(350,6044420535703748113821091779346467),(354,1058471818326024355),(359,3800358072196287201305),(368,1153027620231094441),(370,140750441865369),(371,3726467505962992566307),(373,125908847091913),(390,12819243169),(391,131403519107230),(392,12013568054),(395,7932955736791659724953),(400,941362834717261920),(402,14161297540),(404,14811038588914364519153670),(409,11879686302),(410,1049437680566042676),(411,35667149065308140458106903),(414,97318390276254),(421,9445876990556903710823),(442,70730204146705235658997925),(446,35666780062882018242256947),(447,810742502202318995),(449,34088551759894),(453,3837377660033761067016),(455,463904850170945558),(458,855785096552431766),(461,55617340003330369727954969),(462,13221945523),(466,9445723876418326364256),(472,864790645600100416),(478,3800484190580187258921),(479,11611168925),(480,4021858630813608386630),(481,10779734354274032176319467837779868041422905065476),(482,12752076954),(485,9445881511200907837542),(487,1067482317055213722),(488,8560307181928007909478),(491,98967590502465),(513,783718705347731559),(523,9408668240540568248489),(525,486445941139087401),(535,73752444719601133523337313),(538,70126146975197199670255779),(546,89070240825411),(551,108312768168068),(552,109412279795844),(553,140202162569312),(554,124805442584708),(558,15089733908562725355524),(559,1459208065542299652),(560,1459221259950268420),(562,1099004218328064201),(563,12886310965),(569,8449428540408032542774),(572,179226167279687),(573,4686004480508332490802),(574,179227241136199),(575,118210990497894),(576,14362935495),(577,1144045712696524903),(578,14362927207),(580,15369789542),(587,21762362033678585266511876),(591,163424709612943488351884935172),(594,1785015469830959972325855796076548),(596,1783450743219552262),(597,1783483732595408962),(599,1824016129241743426),(600,619028357102712619032512872605),(601,112710814679172),(604,57430765657770610398552216),(605,75566497671433415650746522),(606,120407396073604),(609,15772442726),(620,9224358431286377971844),(622,1751925545827958790),(629,9261373532570748764310),(630,1765436344710070278),(631,1805968741356404742),(632,1841997538375368710),(633,1837526928123854914),(634,38387896309796549677015065),(635,3800452665933491224649),(636,4056937535863762914958918949142660),(637,1031434828875243616),(640,38387232132428803246161937),(642,1513254010118275088),(643,29017208385589903601303558),(644,70126146975193350909665413),(646,14027432032),(648,14027399264),(649,114912455172192),(651,14026940512),(652,941364485729419361),(657,1787978535861379090),(661,9445881512851785916594),(662,9076770979995400216723),(663,1126021967399051411),(665,1031440324755751044),(676,35901523821778911651381551338553311685889191182342),(680,1769972933713297474),(682,67405547480326508163293320),(683,974901),(686,1053967672365301863),(689,1153061708111528038),(692,436900847076179985),(694,4685909894469454659609),(699,436889297707253777),(702,14564384864),(705,119311441666144),(706,119311441272928),(708,14564270176),(709,14563876960),(711,119310501748832),(712,977398780306587745),(715,117660629778485),(716,14698250387),(717,77378373754332164540137500),(719,8154447287659701805158),(722,1806001730732261442),(723,1751958535203815490),(730,4685909893919765954589),(733,32040076413534073833144348),(734,14832853088),(735,121510732996704),(737,14832738400),(738,14832345184),(739,121509793472608),(741,995415378107793505),(751,7099155351487940967603626408411166),(752,122610245099616),(753,140202699612256),(754,122610244640864),(755,140202699579488),(756,122609976205408),(757,140202699120736),(761,1004422578033639521),(762,1144036915529629793),(763,1144036915530088606),(764,141304291393633),(774,122610379333728),(775,122610379268192),(776,122610378874976),(777,122610110832736),(778,122610110439520),(779,122609573568608),(780,141302076940384),(781,32947139744651717296799788),(782,9445732885817342951520),(783,8191345279406278180960),(784,9445732885817342558304),(785,9445732885816805687392),(786,125907236135081),(787,9445723876418527690848),(794,15053020601789300105250),(795,262470491963644309505084358662),(798,135805726416998),(799,15235047526),(801,17114718310),(813,905329639316308121),(816,1062977070777794724),(819,15772000358),(820,77379222417164391754752096),(823,1648378493828644910),(830,360328107062009881),(831,135805323763814),(832,128106528039079),(833,14462819345579271913478),(834,9076870068534930620518),(835,9076843043636752203878),(836,131404995551334),(837,9076870068534930358374),(838,1071984267951915110),(839,9076870065234516426854),(840,100067035111527),(841,121510733103236),(842,15638012006),(846,495452590638030889),(852,99517076930588),(854,128108474212454),(855,16577388646),(856,9408938481259369652327),(857,1049464070926041191),(858,15637749862),(859,128106594902118),(864,16577650790),(868,1472735358306844738),(870,140202632290479),(873,436897547534540832),(874,7248552027),(875,609131789255712101706524459154),(876,73753146011168042858643558),(891,2393487760056462351299445629517828),(896,1648378493627318318),(897,1648386740300103726),(898,16040943718),(901,17114783846),(902,16040452198),(904,17114341533),(905,9445881521096176820326),(906,7969961829224621981798),(915,106114281889949),(918,77380661420849020255346832),(920,1044943977483362406),(921,140750441873568),(928,4686026994657910317094),(932,9003074085041038721126),(933,1031442525658071142),(957,4371118938472626196593694367759398139850702852),(968,70125667499472766603804774),(971,125907571605606),(972,141304358510688),(974,9445881498006969516134),(991,1031419433027993733),(992,833265441161150488),(997,69826371108926),(998,3837319124235667931153),(1001,117661167190105),(1007,1153061708313116862),(1008,869299194036560032),(1010,17249067104),(1012,17248559200),(1013,14899962013),(1014,9076766468696171503718),(1015,2028404381750012634529708617285636),(1016,237703832053155936910962720774),(1017,14499438098204019703812),(1018,17114325136),(1019,14647012050793696116740),(1020,163424709428498568361369796612),(1021,14794586003383372529668),(1022,160631556181250641397687499302824799502342),(1023,215421515808933400127878594564),(1024,109962437927015),(1025,38083524784854321131028486),(1026,990879889489084549),(1027,3350793),(1029,3219725),(1030,32039744327097051387052036),(1031,970583378695953333385852747782),(1032,1801489334743490578),(1033,262473817026188621641226010630),(1034,1837518131762454546),(1035,544517586435451098012144985769526446931986),(1038,3350807),(1039,3219739),(1041,74356059205296692592320662),(1044,3252517),(1045,3285285),(1046,8560230603689764896913),(1047,2089338275129389171431023705268230),(1048,3252519),(1050,3350823),(1051,3219755),(1056,3350833),(1058,3219773),(1062,3350845),(1063,3187007),(1066,19345137646807024857645062),(1067,3350847),(1068,89070240825351),(1070,1769956439830863876),(1071,3252549),(1073,3187015),(1075,3252551),(1076,2875719),(1079,1004372544080232510),(1080,30529029805961730265759748),(1081,31435318265738591692202009),(1082,3187055),(1083,1031445275041407129),(1086,3318097),(1087,1416241615949024695872086655212401595296907270),(1089,2576128490155725788161253572739078),(1090,1098999269854691461),(1091,3837138964855463813125),(1093,900808995714924616),(1094,774708206148550700),(1098,756693807639068712),(1100,172880225866910016092428196142942741839878),(1101,1144003375592931454),(1104,1026909785281298532),(1105,729668911339962396),(1106,59380406329385),(1108,134701919838310),(1110,963859390498111574),(1112,118210989703264),(1114,810737003167514676),(1116,1071984266945257574),(1118,1071967224515027046),(1120,9408902454660233035878),(1122,864780198695960640),(1123,9003074083390160969830),(1124,255035597656455968619560566788),(1125,262470491963644302907209203716),(1126,1098999269854388381),(1127,101167351996575),(1128,8560081978854747717765),(1129,140203102093414),(1130,12886179893),(1131,2109620689871344523598971118075908),(1132,1153061709117907046),(1133,5354774034573944441828098336489476),(1134,55617339782617703767531593),(1136,1099008066819752038),(1137,968380035039043734),(1138,1108014716520022118),(1140,32039854998554296940249104),(1148,729666712316706840),(1150,2089338273013363050635665013391369),(1151,7971279148033941493983188487290884),(1153,8032096675654088038385333802631174),(1155,30240126869509),(1163,819744202422255670),(1165,1360506088001935259430858445435426592386203654),(1166,1053962173263609884),(1168,17614380564842424918034215736241602564),(1170,21103543119882636097770431235496132612),(1177,140204242903212),(1179,2089328376143321511229624991162374),(1180,106115154387046),(1182,4353895523839958990921),(1184,163421989087109479419942584324),(1190,8043699256026075586624),(1192,1053963821054165046),(1193,1148552059492261990),(1195,819752450236145829),(1202,139652339499127),(1204,75566866727932973387522150),(1205,125907571679334),(1213,108312365498509),(1215,1463728159052103746),(1216,12953575568),(1218,1062975419630952580),(1220,137451906982058),(1223,99517345398812),(1225,32039854976034099578814468),(1226,1125997774183284880),(1228,9003065077841784488141),(1230,8781695138458540515430),(1233,1098996520337350813),(1234,463922444504809545),(1235,12953460894),(1236,120407396147332),(1237,34088551882774),(1239,8412471988114417819676),(1240,122060220735590),(1243,77380660758732454326886425),(1244,9445881518896952213660),(1245,1062975421309026468),(1247,1416263397510015110796392331513835558891732996),(1248,1153061709118423142),(1249,9408663734191557648528),(1251,1153027620230799456),(1253,77380661420849019315822694),(1255,1144042963044647008),(1256,125905692598374),(1258,125906229502054),(1259,628947292992290364755301875808),(1260,140200686117008),(1261,3579091737045285150737),(1262,95119098536038),(1263,1031444725688246368),(1264,106115691372688),(1265,1044961022799724708),(1267,94019519832167),(1269,8560226105037402456160),(1270,7933005282983690838118),(1271,118209782292633),(1272,1144036911503073377),(1275,9445777926758532939921),(1276,1031445275444134089),(1277,117657945514073),(1278,468429893160771625),(1279,3468384250457521315862),(1280,486445391383207977),(1281,4058752127206357917737),(1282,6420241650806150021252),(1283,9003074085041038983270),(1284,77379369959587935748825184),(1285,42540468483750197474528594119073538086),(1286,609140252142318296232056881204),(1287,109963242963009),(1288,436897546057801753),(1289,35667370430758769427669033),(1290,70126147119322282813341792),(1291,134152768102564),(1292,1044961022799421613),(1293,1044961021993336897),(1294,463904850171019305),(1295,869295345007591577),(1296,1153027620231028896),(1298,436900846807285789),(1299,16577446042),(1300,109964048269365),(1301,75566055071195379099230367),(1302,1108007568621101206),(1303,4058752127205888016406),(1304,8707732492637753811089),(1305,14832058476),(1306,47832447057945),(1307,617041529609068566),(1308,1004372544080232558),(1309,9445602261634255265888),(1310,100065961246871),(1311,1108004270018969750),(1312,70125113921492577663877265),(1313,122606016749714),(1314,9445804950007913652393),(1315,833265447134036008),(1316,1049449226176331828),(1317,8781713156154108223584),(1318,8412440461270913384512),(1319,8191327264458147430550),(1320,9445881521097653338208),(1321,56631627382820),(1322,633895425929192633554361434208),(1323,9445795925764081000544),(1324,97318120980524),(1325,9445804952204587901030),(1326,1409089),(1327,9445602264932790018144),(1328,3984965150914137309189),(1329,1098979476296245411),(1330,106114751733918),(1332,869295345141883030),(1333,7010591510957722460310),(1334,137451705639066),(1335,99516675227676),(1336,53199119402195294268555396),(1337,824253850907336857),(1338,34088551882790),(1339,70125667436400930001584260),(1340,783714856452989024),(1341,3691421732),(1342,574459795051730762488013561893),(1344,1044961022799585444),(1345,9445732885817342435424),(1346,106114751766686),(1347,941364485729673313),(1348,633902376551498977442360238116),(1349,4686022498755333857335),(1350,828762947690086502),(1351,1148536666665304214),(1352,981896881704902803),(1353,137450900111423),(1354,1031425481348817032),(1355,1062949029674328227),(1356,140750441865397),(1357,1107991623554752662),(1358,8560118009301034098824),(1359,11879653534),(1360,56631627194404),(1361,968384433085423718),(1362,572024229395619902),(1363,9408965512753543913662),(1364,923333042776555660),(1365,140200686035114),(1366,75566940379783134308384871),(1367,8191210140627843129494),(1368,137451235827885),(1369,62870636635070970534658181),(1370,1062977070777671843),(1371,1062977070778040521),(1372,70124745022643749386526856),(1373,137451235696797),(1374,106114550341789),(1375,9445881498006969508009),(1377,75566940379783685070979175),(1378,9076870068531105128550),(1379,10846928735012479344649),(1380,35738288791561),(1381,73753182891128349166551142),(1382,212945636025510547506212257796),(1383,59380540940324),(1384,8781713156152967176329),(1385,7010587004609315913830),(1386,64986884076261718724255888),(1387,1062975419631304868),(1389,1099007517265797316),(1390,74356059178275094559613072),(1391,1107991623487529117),(1392,1044961022799323269),(1393,574464024742419781414476505113),(1394,9003042553245705322701),(1395,1031430429687971993),(1396,3579091737044815364113),(1397,1764747920343815086853295607848976),(1398,14832353435),(1399,3800484182882397790244),(1400,981870491076845714),(1401,7010564482212260143250),(1402,2109625636493197938334576721207319),(1403,100063477383175),(1404,9445732883614561083488),(1405,40134926082070),(1406,1130524467179135177),(1407,106114550341728),(1408,6161744002556537618502),(1409,125907840114851),(1410,9445795929614049452201),(1411,1031434827733975136),(1412,11073396786),(1413,1126035158921003170),(1414,396356902134743065),(1415,436889298781052953),(1416,7121298997547969659037),(1417,3579096243397449687062),(1418,968374536071487634),(1419,9445804952206936744094),(1420,1031430429688086697),(1421,7010591510958192271462),(1422,8523595838),(1423,531485236082286662),(1424,139650124464156),(1425,396364599655661593),(1426,1153051260939010159),(1427,4058747614810167648281),(1428,463926292795432998),(1429,391847256133091353),(1430,74356833937021490886369432),(1431,55529028624425),(1433,1148545463496261734),(1434,140200686059680),(1435,9261121310098747441318),(1436,531454995149824019),(1437,73752924587170621149184163),(1438,139650862661685),(1439,31435650374687562276347921),(1440,135804451750084),(1441,30240126844950),(1442,1017922379719188582),(1443,1062975421309198500),(1444,5192881224571088559854825886687257),(1446,396364599655604232),(1447,22972247214591635689095172),(1448,69826907979838),(1450,1031434828942581862),(1451,11073413173),(1452,68915856024422285364953133),(1453,792728653515743372),(1454,131403183644834),(1455,1144045712361414830),(1456,4990007617582793217391283436707893),(1457,1004417622379003936),(1458,941305654743334944),(1459,8449496083956478656540),(1460,824258249222332518),(1461,633895425966095133300089233584),(1462,1026915284315185189),(1463,860244157367992361),(1464,9445881489759290073184),(1465,1076482915011870838),(1466,1076430138118160446),(1467,1076465322825826422),(1468,38387896309796549945917471),(1469,4353922552585622577225),(1470,74357129233564152391721113),(1471,9076798002144061104275),(1473,8560262142083443769353),(1474,9445602257235738886297),(1475,9224335911640584355991),(1476,1153027620231053345),(1477,100059853537308),(1478,1153061705292841120),(1479,94568469405740),(1480,1153027619291398207),(1481,1153052360249286801),(1482,31435502800738821360656454),(1483,121510733267122),(1484,463904850171043881),(1485,140200686010538),(1486,106115154387040),(1487,15905800284),(1488,4685936913316762279977),(1489,472936922368302842318548049924),(1490,633892101309401717029830402217),(1491,1153043564894724192),(1492,83018027180057),(1493,14698307716),(1494,17114259626),(1495,2576128491667288936085706539925510),(1496,633883637500336694137533497496),(1497,396351403905458184),(1498,1099007517265797293),(1499,16577446058),(1500,75566940623001156505100451),(1502,8117540285412583686276),(1503,125907571679401),(1504,1153061708850094270),(1505,129205368406189),(1506,129205368447149),(1507,106114550341785),(1508,1053962173263577112),(1509,128657491828933),(1510,9445602261634725052560),(1511,995408229403304106),(1512,7932955736791659724959),(1513,9445602264933259804825),(1514,71032730632416633300484259),(1516,137451705573539),(1517,1031419433430794380),(1519,7416419880579332604062),(1520,9076766462650938220691),(1521,8523710556),(1522,486445941139071012),(1523,1053962173263970376),(1524,1012665479947595263106229518340),(1525,8449410519962276364451),(1526,9003002018649632841890),(1527,7416419875631530279070),(1528,6789181034780523896965),(1529,21103644621071404903138862566130204713),(1530,7416415375880193605790),(1531,9003002018649632686237),(1532,1112518865702125732),(1533,4353823444802960932889),(1534,1153027619828400281),(1535,73753109063630655013404873),(1536,7084410011900531949695),(1538,108312969625746),(1539,38085258972452033805811718),(1540,1031440325292630162),(1541,4353927054535982620710),(1542,9445881521099733614736),(1543,144295842289561565361020107379119323553798),(1544,8375677594010597507222),(1545,120409476751519),(1546,14647012061241271173124),(1547,120409476751517),(1548,2152281908490501909388263896595207082960371718),(1549,1108014716319056050),(1550,31435871632023757810442248),(1551,109961364119641),(1552,633902378138126160856796799072),(1553,77682191642742458437296268),(1554,1144024266716463193),(1555,106115086336028),(1556,999920078253867162),(1557,9445881521097921052768),(1558,75564984997886975089688720),(1559,128658230165701),(1560,9224471039423098011750),(1561,134702926545050),(1562,990910678432202899),(1563,680091924392255496),(1564,7010587004609114587238),(1565,1044961021390069924),(1566,75566940623002805772632227),(1567,539807147055730798064091488402),(1570,1126019765556846755),(1571,9445804950005765775456),(1572,999917878962077879),(1574,468399103009931272),(1575,1126006021661474960),(1577,1153027619828375705),(1578,4353927053985891147849),(1579,1053962173263740972),(1580,999917878961684551),(1581,609133602681357536392912265368),(1582,1098979476296278179),(1583,33551602663442038795665414),(1584,1053962173263904832),(1585,1053962173263806516),(1586,3837377653436489867269),(1587,869295894763405408),(1588,436897545118228497),(1589,2576128492272046993798200480104454),(1590,4353895527687310065702),(1591,463926291654434857),(1593,2576128492272047016320048250077190),(1594,9445881518898898723006),(1595,1053962173263822902),(1596,9224241329451272839325),(1597,9224471030624857383014),(1598,139650124464193),(1599,486445391383273513),(1600,5905784839),(1601,125357748199465),(1602,743151115872550920),(1603,9076653868811559428119),(1604,810738653106208914),(1605,396364597642289160),(1606,1053962173935091798),(1607,1053962173263708200),(1608,69826907758642),(1609,139650124816510),(1610,1031448572972048548),(1611,572024230804463647),(1612,292768063391211537),(1613,3837233542096906035205),(1614,1098997070763368517),(1616,48380659310599),(1618,3837251552646923583513),(1619,10201079832),(1620,468400752277372933),(1621,864776895261278225),(1622,396352504088174609),(1623,828761848849596444),(1624,609133602644441523643977244680),(1625,1098984424232886436),(1626,486445941138989091),(1627,7010555477762724143206),(1628,633902075537673315431165706336),(1629,77380661420849020725108880),(1630,396339309143334929),(1631,3837125451857222836232),(1632,9408708772937415811174),(1633,1148524020133961894),(1634,1153027619828375709),(1635,436896996301971481),(1636,468400752277348360),(1637,3837377657284981891077),(1638,9003074083389556687011),(1640,815240603465973788),(1641,15906611327),(1642,425883413369146834369548369936),(1643,13758800034),(1645,3579064697305511960584),(1646,396343706921345032),(1647,14905257468874591666192),(1649,4501537032620585705491),(1650,5638727773255976118991888419274760),(1651,7121298997547969486944),(1652,1031425481885761709),(1653,1126006021661343888),(1655,2109588495269298967992738181750792),(1656,386269332112014665571836854288),(1659,292185285143085369019565654038),(1660,486447590608248900),(1661,33551602663466231138893873),(1662,499956736397221924),(1663,436899747295649815),(1664,481942341511651369),(1665,968389382095683686),(1666,1071965574308085862),(1668,752698978318211617057430175752),(1669,75566940555442764048277682),(1670,69217681669002059599462444),(1671,1044961019779457187),(1672,1044961020786155693),(1674,1153027619828375712),(1675,572024230268117079),(1676,572024229194113079),(1679,619044377583638987639725899933),(1680,391847256132993049),(1681,14499438109751106387972),(1683,106114751668377),(1689,396339309344661509),(1691,73752887702700670919999688),(1692,73752887702700670584455368),(1695,4990007617582793082266803685818393),(1696,38387305919409498479984711),(1697,1098979476296278185),(1699,1053967671761666148),(1700,137451705442451),(1701,55528894382085),(1702,8707854107422362206348),(1703,212947450041573385342862540804),(1704,1153061709118160998),(1705,129757943210117),(1706,140203101831270),(1707,436884902143983641),(1709,35667370430758769427931209),(1711,3246847655897093898265),(1713,572022031244836955),(1714,125909316288644),(1715,33249297426088779860983830),(1716,67103352950386161659338793),(1718,1098999269854732484),(1721,74356907868128918665347224),(1722,14499802907367096500228),(1724,7248568412),(1725,436900846807261209),(1726,869294245227552870),(1729,486445941139406916),(1730,125909249630372),(1733,4685936913316963606581),(1734,973056536625205464232729034756),(1736,3247018808627530489881),(1738,3800421132487614578713),(1739,3984965149814424313933),(1740,292180447668748317349927657494),(1741,35667112131297494144983062),(1742,869295895434543206),(1744,436900846807162889),(1745,129757741654118),(1746,999917878961954963),(1747,88516591820822),(1748,9076843043634604195911),(1750,1108007568553877702),(1751,118210453495961),(1752,7416419876731041906841),(1753,9445764386822726983849),(1754,65289927305008105422782566),(1756,119989614136321549866778630),(1760,1747438441694011396),(1761,9445881521098995540151),(1762,4685909893919766347805),(1763,118210789040281),(1765,4685909894469723553824),(1766,55528894308371),(1767,1148524020201087152),(1768,1058442681066487971),(1769,7711207445555250233352),(1770,436889298781077529),(1771,1026919682362613907),(1773,98966986522776),(1774,1062975421308838021),(1775,396356901530705925),(1776,117658147291287),(1777,436889300391763993),(1778,35893517124249760906005774631112073314),(1781,2576168112700570624422408457125954),(1782,1022384193541914674),(1786,1148555360443310255),(1790,117269383594356077916061712),(1791,1031430429688012966),(1792,8412530521718588276764),(1794,8449514110450958409861),(1795,572024229798092847),(1797,8560118007651766509701),(1798,7711207445555250249796),(1799,436897547735506969),(1800,12081004609),(1801,69826908110942),(1802,98966314688564),(1804,31435650374687562141933576),(1805,3579091737048036646929),(1806,999917328065290387),(1808,257520848017082000808675057681),(1809,1022438076188999831),(1810,1107986675685253289),(1811,70125077104573321095487640),(1812,98966919422004),(1814,1107991623554752678),(1815,70125113998062017867710609),(1816,9113754549483296104617),(1817,1144042962843959422),(1818,3837377684774920298501),(1819,69826908110910),(1820,3800421132487614603289),(1822,129204563058842),(1823,134703127847085),(1825,3837359656632313913361),(1829,4685936917165052977193),(1830,463901001746030614),(1831,9076770979995400454296),(1832,119988322805682997972582406),(1833,3246955742287815188502),(1834,56631627194409),(1835,9371972910221762240575),(1836,14832099436),(1837,120409275383965),(1838,788225053888381068),(1840,1099007517265797284),(1842,139648446742593),(1843,7379517314305567694857),(1844,1126029112412356783),(1845,9076667383459068944550),(1846,67076988043309),(1847,3246811620502199779345),(1848,3579064689608527888401),(1849,572024230804963375),(1850,100067638165549),(1851,1148553157863170223),(1852,486445941139087396),(1854,15771918490),(1855,105011884245086),(1856,122608365330550),(1857,1153052362061488304),(1859,38387195193896963911598121),(1862,138004414431395),(1863,98966247579672),(1864,6641512467009475428400),(1865,391847256133115929),(1867,69825498636350),(1868,8634071634175449079852),(1870,531476438982516743),(1871,54429986775078),(1872,7379400247656378327068),(1875,1098984424098570404),(1876,125907034874025),(1878,1098978926540464297),(1881,21103746035596512866925192324785225734),(1882,963869836932489302),(1886,55617339989819574940057736),(1887,35667149065323534627414051),(1889,436900846807425041),(1890,1031443075883933894),(1891,12886376601),(1892,105565197139996),(1894,8560262138234951311496),(1899,468429892825489444),(1900,100067638255670),(1901,105563384447028),(1902,105563384447005),(1903,12886155328),(1904,4686004479955556556838),(1905,4686004453566807679023),(1906,125906430894253),(1907,981896880563921043),(1908,9224353919441487233170),(1909,100065826226228),(1910,92369244815400),(1911,572010485164728352),(1914,864789545618538560),(1915,887268507200036900),(1919,98966314582044),(1920,222855202038946936513196244996),(1921,572022030372397118),(1922,9003069581441411424420),(1923,8560081976655387877385),(1925,584377823914875376269286883422),(1926,35667370430758769427734575),(1927,137451705639082),(1928,6678527593585029709868),(1929,815243902067245096),(1931,831925025839616035544461680656),(1932,7181475932),(1933,328789163828871193),(1934,396361299577217041),(1936,9445764404414980137129),(1938,4989943235028163053393220659781640),(1939,531481937547378695),(1940,99516675194904),(1941,531485236149411907),(1944,3800358068347996520473),(1945,7895981112923118575639),(1947,1130537662258315480),(1951,54168251868404479359304285120224337928),(1952,4353854989794112364614),(1953,4353850486194484994118),(1959,468422745127460871),(1960,1153049061714403473),(1961,1098999269854732357),(1962,292768063861006361),(1963,16846201029),(1964,9076897086833690296498),(1967,91813382119446),(1969,4706053881015717916517360525836434),(1970,125356405981249),(1972,9445804936813304217769),(1976,94019184214160),(1979,75566940623005555088785586),(1980,4989948188904125261088249311592598),(1987,486445941139406884),(1988,119860458971290),(1989,3800421126440300650521),(1991,75322452287510),(1993,869295345543512104),(1994,9445777926760882086064),(1995,463924643527991334),(1996,427876053152079903),(1997,8449437547608025669768),(1998,963858841145106578),(2001,3726571092053426774041),(2004,490932494578032665),(2007,1126029112211030179),(2008,8670951597230200684690),(2013,99516003090456),(2017,9076897091781962383538),(2018,9445804950007443751057),(2021,864792295673053248),(2023,67401968339036117913903126),(2024,9003065071243976442060),(2026,14362771575),(2028,8043636193535657738386),(2029,9445602261634255102097),(2031,130307497607301),(2041,3579082729848781930513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2465117 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a14cc59712d9 0x3c41eb422793de 0x2a2151cbf101e3 0x3c41198169081e) (w 0x5a61d580630546 0x29cc151c0e91169 0xa9407a83d6854b 0x3e445a416982d2)) (q (w 0x243a197c16904d2 0x3c19743d39c52 0xf4c0ae83d7054a 0xa8a0b4c16904d2) (w 0xeac53582a581f2 0x1be4345416982d2 0xcd408d82a2865f 0x2a54078411b8c8a))) (q (q (w 0x18e08d80630756 0x13ca078cebd07ad 0x1164131811b906a 0x19d424886ff0df6) (w 0x15bc04e85db18da 0x25d4315869b08ee 0x259c4e18a8d12ca 0x12c0378069027a)) (q (w 0x14fc1d5837b0502 0x18c4b88963044e 0x3a445a836703c2 0x80477b406381f2) (w 0x5a408f80f0827b 0x3a407a88b500c6 0x3832031c3ab01f2 0x100c35740f188ae)))) (q (q (q (w 0x1a3a0b4c3950732 0x190c34a82278902 0x15f44b442a39666 0xf5e0c885ae8757) (w 0x1ca201c5cd003d 0x6412682ad17be 0x3e740ed818b001e 0x62e1d383950882)) (q (w 0x38b4126c4b9144d 0x15f451f42ad86ca 0x110225cc1270863 0x121225fc7e915fe) (w 0x148a28ac4a30afe 0x189a291c0d90222 0x17146b68d3709aa 0x3fc259453983a6))) (q (q (w 0x40c446454181da 0x6642fa454381de 0x165e2618fc28a8b 0x11fc38a85450555) (w 0x19ae3f28d508a8b 0x3b12336c3db1219 0x14442c48b07090a 0x1b8608089448d8f)) (q (w 0x150a336c9490cda 0xe8c3bc872f94c6 0x1e1e31d8c948747 0x3432135c6b704d5) (w 0x1d043e5479f845e 0x1bfc12d83ef1c0e 0x1e9e288861c8e83 0x25123d4c4111559))))) (q (q (q (q (w 0x119c33647cb931e 0x1dcc31d8bf68cdb 0x1dd4292879b0afa 0x19e41818262904b) (w 0x19aa413c4790cea 0x15f46b6466b8f5e 0x94460582709097 0x21e64cc8c5690db)) (q (w 0x1c463368711171d 0x22063f387ab1b85 0x1f442f589a70e75 0x24e4494495b8fce) (w 0x2bf457d894e92cb 0x1c9c1cf812d020e 0x1dac33681f103de 0x1ec462b85c90ebe))) (q (q (w 0x3fc446812f0f66 0xd9c61e472781da 0x25645b68e7892df 0x122436c887892e7) (w 0x25cc43cc7750092 0x25ce336836f1272 0x2b7c436875f0961 0x2b3c5b68a59074e)) (q (w 0x19b42ab841d12b2 0x59451344b186ca 0x19b41d38adf0fc2 0x345c3f48a5e90db) (w 0x1e6c55d8955134e 0x26ce3d0866d0ebe 0x253c2fd85ff1ca5 0x23bc6f08d1f104a)))) (q (q (q (w 0x2b0c55683a9020e 0x16c41b2866d049e 0x19922fdc9290eea 0x3d437788ef0e4e) (w 0x1d9c3d88f5718ae 0x24a44d985fb0e4f 0x1f14258877510da 0xd941f0890d1cb6)) (q (w 0x12c63d087bb0aae 0x22322fdc7750e4d 0x14944b7872781fe 0x2b0c55683a91bc2) (w 0x1dd42fd824f1a92 0x2b7c4948c7f12b2 0x17ee1b28e5b0cda 0x315c412c6ef0cc9))) (q (q (w 0x26ce16681f1185e 0x133440649c38e4e 0x82c1b886510ea6 0x2564567862b043a) (w 0x26246a489551386 0x1d843aa875f0f36 0x25cc25886fb0bf6 0x24343dd83651cb6)) (q (w 0x19b42ab88b307c2 0x12c6388895d0f42 0x19b4353869912c9 0x24a435088788bf7) (w 0x25641b28e5b10da 0x12c41b78b8f0bf6 0x253c6d189588963 0x17ee35586a70d42)))))) (q (q (q (q (q (w 0x2b2c2408f571861 0x124470865d06fe 0x1dd41b784891b46 0x9445d4839e86ff) (w 0x23bc02c829310db 0x21e63368daf0f36 0xf0430d85db1e81 0x252c2b7847716f6)) (q (w 0x1b0c436867692cb 0x1b163cd85570d8a 0x21b626784cb0929 0x30542908ded0cc9) (w 0x8041098e51185e 0x164c44888791836 0x1b14436861b0dce 0x371c477857b00b2))) (q (q (w 0x25944aa85250f36 0x252c459894f0166 0x1b6c2fd87a10aae 0x91230dc7750c8a) (w 0x3dc33081f51aa6 0xdfc30d86b908d2 0x1b6c494836f06ca 0x2de437f889883eb)) (q (w 0xdfe3d08d170baa 0x1fa40e985c503f9 0xdfe2b5837e8c37 0x2de443f86ff0ff9) (w 0x36bc47785791c42 0x1ee430d837f12aa 0x155c4a588b3090e 0x17ec388895d0f42)))) (q (q (q (w 0x19b436e86e30db6 0x176c409437f8c56 0x246c4908357127a 0x38d44aa8b2904ae) (w 0x294c1bf894f10f2 0x1b6c2fd87a10c56 0x25641f0890d0dba 0x2db41b288b31252)) (q (w 0x1c444ae84b103ea 0x3c6c477437f8aae 0x1fa452f82e5063e 0x2de442a46c58cda) (w 0x345c74b850119fa 0x2d423fec7a10ade 0xa4c17c8c6b10aa 0x23bc02c8f1b1c42))) (q (q (w 0x15d44aa8b791b5e 0x22cc36287b90ffa 0x155c20e837b1296 0x1b7437187a10cda) (w 0x14942bf85448d8b 0x33f45bc887e8a8b 0x255468b856b0a02 0x253c30d87b90a8a)) (q (w 0x305c1bf86af0d8a 0x1b8c36e83e1121a 0x17ec0fa895916da 0x155c4a588b31252) (w 0x1c444ae87a10cda 0x33520fac4b10db6 0x13442d981b5192e 0x1ce427e86030c12))))) (q (q (q (q (w 0x175437c86c30dfe 0x15cc36d87a11a2e 0x13463f48a5686ff 0xdfc4aa879b15bd) (w 0x1afc26883e1121a 0x22447786db0aae 0x107452c83a71636 0x2b7c486437f8cda)) (q (w 0x13463cd866d07c2 0x19143f482510315 0x11dc4b288dd18da 0x253c34f84d112aa) (w 0x29641d38b1b06fe 0x107425881f50112 0x2574336855706de 0xfec336418b8e22))) (q (q (w 0x25120c5c18b03eb 0x37021bfc18b0746 0x2b3c12d84cf09ba 0x39bc78d8ccb14a6) (w 0xa3c1288e6b0d5e 0x1e7c2b989590d4e 0x41c08f812511de 0x2434459820102d2)) (q (w 0xc7c1bf89290202 0x2f444aa81750672 0xd7433683a1134e 0x32cc0fa818b128a) (w 0x19b40c589450ef2 0x32cc0f78542824b 0x62c4a287790cda 0x3ec7ce843882d3)))) (q (q (q (w 0xe841ca812501de 0x7d40b48e6b0f36 0x4960c589450cda 0x10ec21e83091579) (w 0x62e0e489a682d3 0x10ea065c0cb0875 0x62e3f4843d0316 0x10fa0fac6ab1949)) (q (w 0x1a0c37b4309934e 0x1e0c3508a1286ff 0xe8e4d38b90872b 0x2d442e682830c45) (w 0x2dc2267c3e70963 0x1e9425544d18f32 0x1e4c21845018f46 0xf2c2f384808a87))) (q (q (w 0x1f9432186b50fbe 0x170c2de8c568797 0x1b0e3f489488bf7 0x3d4362cb8f1289) (w 0x15ec47787a381f6 0x21b632187e28ffb 0x119c48681f712b9 0x4944a383e10e22)) (q (w 0x21e62e689a483ef 0x2502336c7990cd9 0x4d43e6851f009e 0x97c130817b0a9a) (w 0x255408884771b2a 0x22cc38587930d3e 0x4944a387831296 0x22660888d9a9123))))))) (q (q (q (q (q (q (w 0x35cc29789550b9a 0x122431d80b3111a 0x23bc3fe84870f06 0x149c09289470f46) (w 0x14bc5d587728a5f 0x1ff43d685371122 0x115c3ba87a311de 0x3c42297c52708e2)) (q (w 0x1664446489186c2 0x1dd47ab87730c76 0x246e23885271756 0x24a249eca3d149d) (w 0x25144a48b19161a 0x23bc3fe83e107b6 0x28f461449658f46 0x149c2be85e1149e))) (q (q (w 0x1bec2818cd492e7 0x39cc3e2860907ea 0x24343f585cd16a2 0x164c3c186d312ca) (w 0x251c3fe895d0f42 0x39fc72d4965824a 0x6b448687eb0b9a 0x121c3c1897312ca)) (q (w 0x251c3d188ef12ba 0x4943b28047024a 0x22340ab8f70808f 0x16641e483c7138e) (w 0xf9c1f689490fd2 0x25542408ae302be 0x1d7c02386c10092 0x14bc4ae891b0eca)))) (q (q (q (w 0x23bc2438471185e 0x11e09289470f46 0x8043cf8a7b1289 0x3cca297c125128e) (w 0x24a45878afb1096 0xf844a2835f1632 0x4944a387a311de 0xf6c4a4491b8eea)) (q (w 0x154c3b9491b9236 0x154e29287b30fd6 0x33342a986ef18ad 0x2234297863b06d6) (w 0x25546b680ff01da 0x246c486877500b6 0x14be0928947008e 0xf5474983f30fe1))) (q (q (w 0x4cc09a894500aa 0x2434459810102f6 0x4944a381110ffa 0x246c297884b12aa) (w 0x11c3ba87a311de 0x153423b88d282f7 0x121c240895d0f06 0x4944a389550222)) (q (w 0x119a297c7fd0a36 0x25144a989b70f32 0x3fc08080ed111a 0x2554297853d0b22) (w 0x251c3d188ef090e 0x25740238775024a 0xdac3b9452f82f6 0x3b444685538c76))))) (q (q (q (q (w 0x14bc292879301fe 0x5ec4ae87af0eea 0x1fc61f089448a5f 0x1b14469c35f1615) (w 0x1dd43d787930aa6 0x254c33689b69237 0x23bc0778103111a 0x1dd409289470f46)) (q (w 0x246c4aa85910fe2 0x1dd43d184870a7a 0x3024412466d921a 0x14a42938c570d8a) (w 0x2574297866d0eda 0x11e023877502f6 0x12a20bdc57d0a71 0x7dc23e452f9062))) (q (q (w 0x1fcc3fc88651c86 0x37341678cdb04aa 0x24a45b680590716 0x1a943fe894b1166) (w 0x4944a383531a96 0x1404739438b92b2 0x36e4300895d093e 0x29ec09c87110416)) (q (w 0x352c3c1894b1166 0x4944a3810906a6 0x14e643888168a03 0x2052280c7fd0a01) (w 0x21c43a9865317d2 0x19b63d08be30b6e 0xd4c6a580551249 0x1eec37184f28d8b)))) (q (q (q (w 0x1bec70947a39e32 0x16dc40bc5ff0c6e 0x18ac3a985210f46 0x200c41987a104ca) (w 0x15dc18084f1012a 0x28441ea81331356 0x1e0c0038b390212 0x19b2412c3530aea)) (q (w 0x2d0a336c5b30f72 0x1fcc280866f04be 0x13c427686c5113e 0x180c7398b511c26) (w 0x2de437189bf0ad2 0x1e843368f190f76 0x1e0c6a586a500b6 0xa0441283530aea))) (q (q (w 0x4944a386450716 0x12421c5c8b31296 0xd643fb8813009e 0x219c59c838508fa) (w 0x1f1c25583030dfe 0x16c63583f30ba2 0x13e2ba86a50f06 0x251a280c19513e1)) (q (w 0xa045b6812514f6 0x9409c46c58c8a 0x17640c3402588be 0xaf2412c10d02fa) (w 0x12a441b87f31b72 0x2d0c53a818109da 0x263c70842bd86a6 0x16244ef483187b6)))))) (q (q (q (q (q (w 0x189c3e7861e906f 0x14943608b608f9f 0xdfe3f9837e913f 0x24822a2c6c10a89) (w 0x444726491b8e9a 0x189c2f583209243 0x281a190caff0c42 0x17ca492c4690d5a)) (q (w 0x14f24a9c5a9032a 0x40c44849658b86 0x129669984a49123 0x18ac147839505fa) (w 0x7844ac86a104ba 0x1e7c11e8db50402 0x252c0778379111a 0x251c29281030ef2))) (q (q (w 0x23bc0d68579024a 0xf0a11ec89101f6 0xc1410383890142 0x219447f87f31a46) (w 0x1a746378b3908f2 0x1e7e353878304ba 0x1e7a47fc5251b69 0x25ce0d685791a66)) (q (w 0x34844c7c37d0711 0x1fa46d381fc936f 0x4442b988311292 0x270e092894712aa) (w 0x9741c785cd131d 0x6941fa882493a7 0x294404789d8834b 0xf1a412c5830bce)))) (q (q (q (w 0x20c436149df82d6 0x11a41bb86608d87 0x2f8c4ac86db0d72 0x23fc2dc823d12e6) (w 0x1b8407d890d11de 0x121c4a588b306de 0x4944a389290a7e 0x268c56d8e9893df)) (q (w 0x14943ba846913f2 0x1b144ac86b913e3 0x27bc4a283e1121a 0x3aa44a246c59252) (w 0x25244f8890d07c2 0x8f24f7c6bf1062 0x25241f08945075a 0x306458849f19062))) (q (q (w 0x315c37187b11cd2 0x22cc2d885c917c6 0x25243d087831296 0x27d609289471062) (w 0x39a45888ba31859 0x99c5884a118f62 0x29ec44683e70402 0x3fc3ac80ed16c2)) (q (w 0x28445e58d6d1682 0x1ef44a5854513ea 0x352c52c85250f42 0x4944a386e106a6) (w 0x3d447789ef12b2 0x252436289f1121a 0x2fba4f7c6c31062 0x396c2f784bb07fa))))) (q (q (q (q (w 0x13043d987eb02a6 0x1b144f8890d13de 0x12ee41889490d86 0x1c9e1b5836d0e4d) (w 0x35241e382cd1119 0x3fc4d18c570f62 0x316a4f7c7271cb6 0x1d543ab83c90a02)) (q (w 0x1c9c25d842d13de 0x1b144f8890d01ea 0x252409287bd0a4a 0x257225dc6c31062) (w 0x20c44a484bb0fce 0x223431d89b28977 0x27e42d180ef1dd2 0xeb4494897312b2))) (q (q (w 0x251c4a588b3047a 0x40c486853f090e 0x3ec51e871511de 0x149409288311292) (w 0x17ec57f81fc8d87 0x26041e382cd0592 0x12ec00c8a43011e 0x2232166c8311292)) (q (w 0x1b0c166897381de 0xeb436242cd8206 0x25744188949047a 0x17ec73e8972847b) (w 0x8f40ed85130c4e 0x40c166801719d6 0x20c44a483e1128a 0x1b1200bc90d0976)))) (q (q (q (w 0x257457e85fb13e2 0x1ecc3d887af18ae 0xb363bc87f0847b 0x2434166823d002d) (w 0x5c44887f0802f 0xd2c4944017921a 0x1b8425d889f1732 0x1e8400b8125128e)) (q (w 0xf9c200898112ba 0xe211ec8311292 0x297c55e85f5062a 0xedc2af8c79087e) (w 0x1d540b4814d147a 0x396c4f783c70792 0x12ec2928727047a 0x252407a86e106de))) (q (q (w 0xe600b81251062 0x1ecc3d889a318ad 0x15fc00b80390eae 0xdf40ba8aea802f) (w 0x17dc73789ff0a9e 0x2e9400f89290b9a 0x1e0c3de87e90a22 0x2bfc2de8589090e)) (q (w 0x15cc2fd87b11cd2 0xd7c07d88ef0222 0x171448683e1128a 0x5c4aa88311292) (w 0x24a201cc125128e 0x1344295856313a6 0xe44ae87990802 0x3ec47785730222)))))))) (q (q (q (q (q (q (q (w 0x24341f0894506be 0x251c3c185fb0b8a 0x25544188949024a 0x7dc4aa4039802e) (w 0x270c4774169802e 0x5c0b4894501f6 0x7dc4a240398072 0x1f2a0b4c01712aa)) (q (w 0xe407d88ef198e 0x5c4aa8125128e 0x152200bc16906de 0x13740fa82951072) (w 0x1f2473983810d06 0x17342f3895d0f42 0x2554292857d149e 0x4d408381110212))) (q (q (w 0x16435588b30342 0x3ec4778b0f0f06 0x1ff41f089451062 0x4944a38017129e) (w 0x253c3fe8cbd1296 0x251407d88ef002e 0xeb4397403987c2 0xf844a280391252)) (q (w 0x243416688311292 0x5a666587f88073 0x62a0fbc6e10071 0xa041db80ab1302) (w 0x7dc092836f01ea 0x8f601c88311292 0x8f437b83e70315 0x252c14083b7120e)))) (q (q (q (w 0xdbc07a88ef0f06 0x7dc092894706a6 0x8f601c88311292 0xb363d8836b1f5d) (w 0x1ec401c8d49111a 0x15f42e68a8286fb 0x6fc1f3898116a2 0x1fa4388820312ba)) (q (w 0x7dc09289470f06 0x1714418894903a6 0x6fe11e89290072 0x253c02380ff06f9) (w 0x2572023c039002e 0x23bc4ac838b0e22 0xe400b894f01ea 0x24a211ec1bf03ee))) (q (q (w 0x1aec0248201059e 0x23bc3748adb0cca 0x1dd4092894701ea 0x315c1be84710c72) (w 0xe402385c90b82 0x5e11e8017129e 0x11ec33881eb0c69 0xc0c27888150ea6)) (q (w 0x1e845a887c70ba2 0x25740558109021a 0x26045958a75070e 0x191400b83e70802) (w 0x7dc1a981bf047a 0x1e0c45980f511de 0x20c44a48125128e 0x28f42b240178072))))) (q (q (q (q (w 0x257c056896c8073 0x2b6057895e808f 0x1e1a057ca011255 0x22f411341258452) (w 0x6fe31f82730d5e 0x29e2067c0cf0a31 0x174c2a841eb8386 0x31ac3818c07112e)) (q (w 0x3c9c63686750606 0xc0413141f78c56 0x8f61828f0c844f 0x1822131c0d70a99) (w 0x17446b1437d8b2a 0xdf61be860a8717 0xaaa25dc57d1201 0x43c31b44d18afa))) (q (q (w 0x11dc27b854f0a3a 0x124c05c81368a57 0x25fc23040b980aa 0x41c5744549888e) (w 0x17ee5318a6e8ba7 0x21fa047c08f1975 0x5a31ac5691ce6 0xd0c00b46719ea2)) (q (w 0x1ebc20087da8d87 0x39cc2b484ec8d8b 0x1df42ee87c88dc3 0x243c1df8e288e23) (w 0xf641ed8727802e 0x1e1e34c88b08e5f 0x1eec3288e3f1939 0x2c141a586db0152)))) (q (q (q (w 0x379461f434b8c56 0xb0455883c50b5a 0xedc1fd843f15fe 0xf8c00b8a3b0696) (w 0x19a4315890f134e 0x1fa428888b10c36 0x1e843be87bd0a4a 0x15e42b3812f0f0e)) (q (w 0x15cc4b6857b12ce 0x2ed21a5c72f12c2 0x318c1f180170d72 0x27e42e285c3121e) (w 0xd2c4b88775106e 0x15ec4b385790ace 0xd2e2b9896d0a4a 0x1eb463185c315f9))) (q (q (w 0x25d43cc88250f56 0x15e439789610696 0x15ec4b3857312da 0x13cc42b83f68697) (w 0x25c435289668b5b 0x1e1e0e3801e8c37 0x11023e5c3d912c1 0xa7a3f8c1d90f32)) (q (w 0xecc3f8429f8efe 0x1ff6733892c8fe3 0x172c27184e505e9 0x14d421782c30d26) (w 0x2a2217c10301de 0x2a7413f45cb955e 0x20b404d80c9104b 0x1cf474188318a32)))))) (q (q (q (q (q (w 0x8d611a80169073 0x273242bc63f08a9 0x22364f489f30e96 0x279423f86430d19) (w 0x1aac34b8d551392 0xfb414687c69123 0x178c047428d8f42 0x1142047c7990f5a)) (q (w 0x7400988978036 0xa2614481349167 0x285245ec22d002d 0x120434648ef8b12) (w 0x243647287050d82 0x39c5038c050e91 0x1a2a494c777156a 0x384c1f386f9144e))) (q (q (w 0x1fac0a985cd16a2 0x188c2f289a68fd7 0x25163f489eb0e7e 0x5cc402807d09b1) (w 0x1ecc0e985bf02a6 0x20162888a0889b3 0x251e2448b550d0d 0x281c7ef801d112d)) (q (w 0xd7c6188f570f66 0x23944a389c51332 0x1ddc24486970d0e 0x225e12e86ab04a2) (w 0xf8c64687eb123d 0x271423280f70dd2 0x22343c188970d82 0x5c3bb86a71122)))) (q (q (q (w 0x1aac12884891432 0xf223f5c69704ba 0x1f141f385cd0072 0x1e0c1bd87a10f8e) (w 0x4bc3558891111a 0x1dbc3b687670d82 0x11fc34686f907a2 0x1fac64186a713ca)) (q (w 0xe6128869704ba 0x1a9c641847f13c9 0xa1453d89708fd7 0x15e414448978d4e) (w 0x1f1c1f383810316 0x225c244868b0df2 0x22343c186970f42 0x97435586a71122))) (q (q (w 0x4bc01c83b704a2 0x25b2144c28106f6 0xe414486c114f6 0x1a3201cc25d050a) (w 0x266c3f58e5716ea 0x224444687a10d2e 0x286a144c6ab0d4e 0x223434b828d851a)) (q (w 0xe435388910512 0x1aac128837b0f06 0x1d2c4cb438184ba 0xe414483811322) (w 0x974355878306f6 0x1c64399403984a2 0x1c345e383af1252 0xa2453d89668513))))) (q (q (q (q (w 0xe447d868b050a 0x1aac12e84890d2e 0x9443a586c104a2 0x9443a5899104ba) (w 0x5a142c25d0d56 0x27141ef828992d6 0xa1448082370d56 0x1a5c146825d0072)) (q (w 0x1a9c448888d0f06 0x8de128825d0d56 0x4840328ecd0151 0x1e4431f870d1142) (w 0x1b041e8868d0a5a 0x24144f287eb0b0e 0x8dc35386971906 0xe612e82510072))) (q (q (w 0x1963d087831515 0xf1c38e8ab516b9 0x28643e383e7087e 0x2bfc3f487a10f06) (w 0x122437c80651322 0x4864e6805b0e1a 0x16f42f281550b5d 0x8b461780a91116)) (q (w 0x1d245038ddd0a2e 0x5c1a186f10e7e 0x1fa4090896707be 0x1d8c3af80651322) (w 0x1c3438287650eaa 0x1a34343805b0df2 0x14fc3558481139a 0x94434b8b330072)))) (q (q (q (w 0x25d2032c25d0912 0x90c44d412182e2 0x38cc2cc8a81045e 0x1ddc2328da30dd2) (w 0x122402d83df12ea 0xa044b588ef002e 0x94434b8b330072 0x196032825d0912)) (q (w 0xf5448280fb12e1 0x1a9c03280390222 0x1d440d4886c82ab 0x5542a7854d0b9a) (w 0x1d9c38580390f06 0x190c34684751666 0x556128869704ba 0x1f3c2f185c30035))) (q (q (w 0x35444e08857061a 0x14443f280f90f3a 0x159c2b9856b120a 0x320c01c86a702aa) (w 0x2ccc3b3870b11ca 0x194128825d0d2e 0x1c2c3f389ca82ab 0x6a40aa899a8353)) (q (w 0x9741288b330ece 0x19464186a70d2e 0x351c5e5896482ab 0x3d540bc41a98b12) (w 0x3d9407d8101120a 0x27cc1bd8e57050e 0xe4353806502aa 0x16c3f481fc845b))))))) (q (q (q (q (q (q (w 0x1d941e78734846f 0x2394382819b032a 0x16f400f8d470bee 0x27ac11b85890b86) (w 0x1444116899b0fd2 0x320c0aa89f300b6 0x1a9c01c853f00ca 0xe612e82510d2e)) (q (w 0x17642ba8b3f09e1 0x5f40bb818680cb 0x5562ec83f519fe 0x2a7c2e68b650e79) (w 0x5de32188d91382 0x257a0bec6bb1c61 0x14443c3406380c6 0x6563bf8b1e830f))) (q (q (w 0xee2116c5bd18c5 0x2f645f583930542 0x27dc00b42378586 0xa1e3788016850b) (w 0x7f42868d370fa5 0x2a2146c5670c4e 0x1de4618430d9566 0xe4e11f80168703)) (q (w 0xe621e7cb93002d 0x1ec3df40cb8196 0xf240ab89a90152 0x1a544f5452d8f5e) (w 0x804520454d8a22 0x77a346c6bf1512 0x23d238cc09b0146 0x1be47704749994e)))) (q (q (q (w 0x1b04343899d04a2 0x8f442a468788fe 0x24405984528e97 0x1f4a3c3c7e90123) (w 0x28e46b447918d8e 0x1e1c484879d8f42 0x1a7448287830f22 0x2e7c66647878ace)) (q (w 0x3ca41ca822f0e8e 0x14944fc84690b62 0x1e1c2ba89fb11f6 0x1a7448287770ace) (w 0x384c54789088f0f 0xe240838d690b9a 0x19ec23a83950e9e 0x1e463c186a104ba))) (q (q (w 0xa3a11fc23f168d 0x5c16ec2dd05b2 0x24146bc86db047e 0x16e47dd423f8c52) (w 0x1a743c8823f0f7f 0x8fe350839504ba 0x1efc6bc86db01ed 0x240449b88fb0c52)) (q (w 0x241445388f7047e 0x8fe3c383950d3a 0x1c23c3c7e9087d 0x28e448447918b12) (w 0x240425d84531ad2 0x8fc3c888fb08ee 0xe543a3867b08ea 0xa043c1869d120a))))) (q (q (q (q (w 0x8fe3a4825d0d42 0xf7c229c3e1041d 0x353a11fc23f11e2 0x13aa3c8cf311952) (w 0x279452887930bce 0xf9c083811108ea 0x27cc74f83890cf6 0x1a843c1874f0c56)) (q (w 0x159c25244eb84ba 0x67c3e285cd1ad2 0x1d1c3f4843f09d6 0xbec18f89e507ce) (w 0x28bc088867b0f22 0x26d41ca863311be 0x1a84501825d1672 0x11e2252c99b0f06))) (q (q (w 0x15e44818867161a 0x25441f8d0889d7 0x129427581b50262 0x4343c8841f05f6) (w 0x19ec31986310222 0x2ce41ca8a03145e 0x1e0c34e89b511be 0x4c611f825d0d42)) (q (w 0x12964358c6909e1 0x2c32275c09519bd 0x108c58640b7816e 0x1a8457a80b709d6) (w 0x1efe17d810d007a 0x1fcc278804d19b9 0x1efc23c886510d6 0xf43c882fb021a)))) (q (q (q (w 0x3092086c6a104ba 0x293c2a185cd0f8a 0x1c42b387d30a4a 0x18cc23a810d0ace) (w 0x19ec50181070e8e 0x2ce45178f2b072a 0x97435082810f06 0x280a038c23f0262)) (q (w 0x2ce41ca8633021a 0x2c9c03885790cf6 0x28bc11f87831e56 0x248a038c25d0d42) (w 0x3ec4b883e101ea 0x172a086c69d00e2 0x5c470985cd0582 0x1e0c0e58a310522))) (q (q (w 0x974517810700e2 0xbbc3508a0307ce 0x4c608686f10686 0x377411fc0e91145) (w 0xd0c17781310586 0x18a403883e1022a 0x4c608686f1072a 0x25b42e685811ad1)) (q (w 0x1f9c4ba805b1c26 0x2b9c1608bc7087e 0x280c1f3878300e2 0x1bc41a182ef0d42) (w 0x4c476d810d002e 0x13aa086c01700e2 0x4c614780a105f6 0xf409882010219)))))) (q (q (q (q (q (w 0x280c12e8a2f0302 0xf8c77f410d8d42 0x3ec086820d00e2 0xf4401420d80e2) (w 0xbec0508a2f0302 0x280c12e820d051e 0x16dc26942918d42 0x11e42798c730916)) (q (w 0xa4402d838b0f8a 0xb6416b84f110d6 0x83414780a105f6 0x19ec795810d189a) (w 0x28bc0c0803d0f06 0x1d1c3508a0304ba 0x1822086c3950c62 0x21a423c420d8bbe))) (q (q (w 0x307405a8057041a 0x123420f82948523 0x2224435820d08f2 0x108414884ef09e2) (w 0x60401e825d0d42 0x1e0c33d83e907da 0x280c086825d145e 0x368425442918d42)) (q (w 0xb5e65482950fee 0xc9c21184dd1bf9 0x24dc089854705ae 0x18cc08683e90522) (w 0x19ec501803d0302 0x1e0c5178f2b072a 0x1542086c25d0d42 0x219422485b30b6e)))) (q (q (q (w 0x36144e2411388f2 0x181c2e68d6913ca 0x1a7431486310226 0xa3c1008567072a) (w 0x15d42b5825d0d42 0x2d419381a7021a 0xfa427886a1183a 0x11e443583eb0082)) (q (w 0x19ec08685750ad6 0x280c12e86a10f06 0x1a8450141138d42 0x29ec1008d84834f) (w 0x27944e280fb12da 0x1c42ba86290d3a 0xa46086856b072a 0x48216bcb3b002d))) (q (q (w 0x41c23a8a3f0f26 0x9743508a2f0cf6 0xa446b485cd0f8a 0x1d1c3c1810d0ace) (w 0x2a3c4cf4121872a 0x1c407d812085b3 0x35a42e687c505b2 0x41c14883950e8e)) (q (w 0x97433d8475145e 0x159c08987830d42 0x11dc33d410d821a 0x4864b689670227) (w 0x2882148c1c70749 0x434038899b149a 0xf9c1ea899b0fd2 0x14447628b990d3a))))) (q (q (q (q (w 0xb6608680710b1e 0x1f944c88d8b1399 0xf9c51043438fd2 0x26440ec83431732) (w 0x1a8412e811307aa 0xb64038810d0f06 0xb641ef801685b3 0x7643f48a2085b3)) (q (w 0x2e641f383d5132e 0xf7c00b810d00e2 0x62a16cc48505b2 0x43450183e7075e) (w 0x29721a1c6a100e2 0x1a8450585eb0666 0x1bc454b8eb487d3 0x27a41f483d9002e))) (q (q (w 0x1ddc1a1899707da 0x1c40868a0307ce 0x27a21f4c6a104ba 0x1fa43f2899707da) (w 0x4343508a0307d2 0xfae633801687d3 0x25b41f4869d13c9 0x66c0c543e985b2)) (q (w 0x144400f8b350bee 0x201400f859d0fd2 0x1a744e4858f0a22 0x9741f48113075e) (w 0x1c40ec87830d42 0x25c20cdc10d0fd2 0x66e16c819b0d3a 0x66c1a184fb0241)))) (q (q (q (w 0x1c412e86a10f06 0x48616c8485021a 0xb640388e1512c1 0x434363419b8242) (w 0x39c52143438336 0x1ebc0b78a6d01e6 0xf9c1f689cd0fca 0x4340388991034e)) (q (w 0x1e0c350825d0226 0x4841f4819b0686 0x189c2f58aec81cf 0xf1c16081c7030e) (w 0xd7c3d7801714da 0x144472b87e507b2 0x25c44e4899b0b1e 0x39c0d3869d07ce))) (q (q (w 0xb641f481130242 0x974350878306f6 0x2332073c10d00e2 0x1fa418441138b8a) (w 0x1f141ea899f03b2 0x1d1c2e685e70bd2 0x69c1f383951ad2 0x43407385850f06)) (q (w 0x1f94528412180e2 0xf9c1f689750f5e 0x48408680e7034e 0x61e08687e882df) (w 0x39c2c287830f39 0x318a0cdc071021a 0x7c3d587ad09ae 0x25d42f38a510c42))))))))) (q (q (q (q (q (q (q (q (w 0x16140d383e70336 0x4340ec812101ce 0x5bc4b0818700e2 0x3ec03840e78242) (w 0x44448f407181ce 0x16dc67840e791d6 0x3b0c67741218daa 0x113433c416f80a6)) (q (w 0xd2c47841878892 0x17a41d187c88337 0x5a0d3c7e90b9a 0x5c459e41138226) (w 0x71e176801682e3 0x29d216cc1851f31 0x113a176c303060a 0x14946b680e9110a))) (q (q (w 0xb0616080168687 0x10ea1a1c5810685 0x944416434b8802 0xe8e3208bd4872b) (w 0x31321f4ca97002d 0x14c65f441f80b2 0x41c62c83368847 0x5a269ca1d071e)) (q (w 0x8c400b43418682 0xcfe19f80168463 0x5a120c241002d 0x89400b422b8456) (w 0x8ce1198016844b 0x5a26ec6f3002d 0xbdc00b44f38dd6 0xbbe177801685ef)))) (q (q (q (w 0x5a27dc6f5002d 0x20c00b407f80fe 0xbce17980168107 0x5a178c2f1002d) (w 0xb4450242f585ea 0xd3e168834e8a87 0x912043c2d1010d 0xb44124424585a2)) (q (w 0xcee19d80168493 0x5a161c2c3002d 0x1bb400b40818102 0xb1e16380168b1f) (w 0x5a198c331002d 0xb8c00b4345868a 0xafe15f801685c7 0x5a174c2e9002d))) (q (q (w 0x1f400b407b80f6 0x172e538801680fb 0x5a2efca95002d 0x2f1400b46419562) (w 0xcce19980168d8f 0x5a375c2d116b9 0x287c00b46ed96b6 0x1bce5e780168de3)) (q (w 0x5a37acc23002d 0x2a4400b4747950a 0x1efe4a680168f3b 0x5a3e7cce9002d) (w 0x350c00b47eb9a22 0x20fe6878016905b 0x5a434cd15002d 0x382c00b486d9442))))) (q (q (q (q (w 0x22466e88016911b 0x5a2ccc2d10b31 0xb400b48979606 0x23365ec8016805b) (w 0x5a162c2c5002d 0x29400b48d191a2 0xefe1df8016814b 0x5a46ccaa9002d)) (q (w 0xb4423348e59876 0x23be773801688cf 0x3842494cbdb002d 0x3b9400b493785a2) (w 0x252671e8016928f 0x5a4a5cbbf002d 0x3c1400b46258c4a 0x253e7568016929b))) (q (q (w 0x5a4aace5d002d 0xe8c00b49599e42 0x257671f80168747 0x5a4b2c2d11371) (w 0x11400b496b93a2 0x25ce52d8016808b 0x5a4cec9d5002d 0x277400b46678cce)) (q (w 0x26ce62e80169347 0x5a299c533002d 0x17c00b49b99786 0xa6014801680bf) (w 0x5a1bac2d106e9 0xacc00b49c19b66 0xcf619e80168567 0x5a4e1cc45002d)))) (q (q (q (w 0xb44499416182c2 0x24ce629801685a3 0x5a4e5ccc5002d 0x2da400b49d19692) (w 0x27566ee801693a7 0x5a4eecb05002d 0x28ec00b49eb995e 0x27c658b801693df)) (q (w 0x5a09fc13f002d 0x136400b442f885e 0x5f60be801689b3 0x5a11bc237002d) (w 0x138c29e40178a5a 0xb0c17a452d89be 0x2fb47e884df09c2 0x3ba226fc7690a7a))) (q (q (w 0x178c61049f58586 0x27fe07d8f2893ef 0x1c86390871705dd 0x280e00d80130085) (w 0x1da408189c30649 0x27e629989f8940b 0x3982504c1b50d05 0x745014a0b8d76)) (q (w 0x28460b889749407 0x209415a4a159926 0xf246f087a8904b 0x1a8c6ad4a1986ca) (w 0x10f46938bfc8d47 0x287e26e8c8e9437 0x286c5fe834d1301 0x288e5af87389443)))))) (q (q (q (q (q (w 0x1cce4c081db0e65 0x28be20e83531715 0x231a4ebc77513ad 0x2b6c71984850dde) (w 0x11a4762883713ae 0x162428887750d72 0xaac05988a8918f 0x34dc310875515fe)) (q (w 0x1fa42be85bd0bc2 0x275e01781048557 0x12fa518c2c105dd 0xd2435d83a71c4e) (w 0x29062868f949477 0x29360b8810112e9 0x226a52dc99f1cca 0x298e0818a5d81de))) (q (q (w 0x2732533c17112ea 0x273c65c828d161a 0xa1c27981db0a2e 0xb0c1f4822b0b96) (w 0x1de4097810314ce 0x1fa46498943149a 0x296c361817112ea 0x3bc115889a851b)) (q (w 0x249a2e5ccb30206 0xa3452dca4d07c6 0x299e0858132851b 0x21f4381808d1e2d) (w 0x434447889310ea 0x250c322899d0dce 0xa340b889751926 0x974632408d94b6)))) (q (q (q (w 0x1514373c6a70f3e 0x250c4de88e7139a 0xa340b889751926 0x2344f98b0d13d2) (w 0x1b541be86050b9e 0x25d464989430b66 0x164c146857902e2 0x34fc2bf89cc811b)) (q (w 0x250c2bc85251baa 0x173c4f4879b1926 0x2344c585b30c0a 0xa342bc817112ea) (w 0x8340c18608811b 0x31a46ea813311d2 0x15e404685a51112 0x324c4a189bd051a))) (q (q (w 0x267a046c17112ea 0x4444c58c7d0b96 0x296c0998779011a 0x5c44ba828d0af2) (w 0x1ae46ea89cc811b 0x3bc081889b107e 0x25d41468c931286 0x2c820c1ca5b02e2)) (q (w 0x60c4f98f190b72 0x8360b88975051a 0x60c4f986a71b05 0x16dc30584cb098e) (w 0xa342bc8c931286 0x834046817112ea 0x90c1178a5c811b 0x60c29d86648307))))) (q (q (q (q (w 0x1ddc4e786390dd2 0xe6a0c1c17112ea 0x374a106c349074e 0x15f4425862708ae) (w 0x90c5a689e88487 0x28544a180590d56 0x60c046819f0fd2 0x231c61289cd0eea)) (q (w 0x29344934183825e 0x267c0d5c1ab051b 0xb5a0c1c08d0306 0x6ac04642d7917a) (w 0xe841f183ea86fb 0x249c0c1839b9316 0x67c1be899f149a 0xfec43643eb811a))) (q (q (w 0x249c1f5897507ba 0x262c046819f149a 0xdf44cf87e90306 0x267c0cf839a8307) (w 0x16412189e9169a 0x7f43bc89cd184a 0x67c0978101124e 0x267c3f489f30d4e)) (q (w 0x60c50a89430356 0x1fa454c4183811a 0x298c115889086fb 0x171449383e30d86) (w 0x2340d5899f139e 0xb9a0c1ca110306 0x6b414641ab84a6 0x1462046c183011a)))) (q (q (q (w 0xbdc26d80c30d72 0x1f9c361873b0e6e 0x285a0c1c393050e 0x43437c81830772) (w 0x4bc3bb899d0726 0x1c9a0c1c37b0502 0x2340c183db07aa 0xa361f0896084a7)) (q (w 0x60c12982e7822a 0x2a1c39c4253811a 0xfae02488c08737 0x1b122a2c9cb1231) (w 0x1254100845717f2 0x383c2a2805903ea 0x1cec39b84fd0d72 0x434350825d0df2))) (q (q (w 0x94c3f386c307d6 0x4bc1438183076e 0x15e41bd8281011a 0x4bc1db834a8307) (w 0x20ea129c37b0502 0x13419583c31b1a 0xa4c050828f0076 0x9743c1818719fa)) (q (w 0x61447e40a18d42 0x1e44088854b071e 0x61c026828b0446 0x19e41ac87511672) (w 0x39c2145c25d0e9e 0x129427584790222 0xa2c66d829505fa 0xa2e12e874f0cf2))))))) (q (q (q (q (q (q (w 0x200c0cf85cd02dd 0x604182843f0fbe 0xa2c50e838907ce 0x5be37c825d083a) (w 0x1060208c6f11bd 0x1f9c129836f02dd 0x1a8408686c3011a 0x5be2bc87830082)) (q (w 0x1cf474180ab0a31 0x1acc66d82fd09d6 0xa0424380591e62 0x282129c6f904ba) (w 0x434020825302de 0x2343f3841d0af2 0x1c2c362410d8d86 0x13aa0b7c6430fce))) (q (q (w 0x4340b742539d86 0x10ba086c183011a 0x243c4f583770ef2 0x5be2d885c31cda) (w 0x17440c1ce7310a9 0x30540d5428b9e06 0xa2c25588cb19e2 0x155c455891516f2)) (q (w 0xb460641ab842a 0x249c3d787950fce 0x388412580210356 0xfec15c81f11e32) (w 0x1a9c2bc837b06ca 0x131436183b70de6 0x4bc140864509ae 0xf544898dcd06de)))) (q (q (q (w 0x170c736816f042a 0x6ac0b8402d8b62 0x6ae489837b1b9e 0x1bdc0aa87f90261) (w 0x6ac5c58a2f021a 0x7c4016824b0042 0xae478c8e2105ee 0x1b0c37986a70af2)) (q (w 0x8546e683d51226 0x39b40b7836f0aae 0x16c426288ab122a 0x19142e184e309ca) (w 0xd940ea402d8502 0xd0c48f41318de2 0x23340b88b8b00b6 0x1ecc2d186cd0c82))) (q (q (w 0x7641f0841d0b52 0xb041fe83c512ba 0x1ce20b7c3df178e 0x2cc386809f0d02) (w 0x15940a285871442 0x2e2c02d891f16fe 0x14043af84db1046 0xf1c46c84dd02e2)) (q (w 0x3843ce80e31736 0xf140b7815b06da 0x2f1c0e282c107fa 0xf7c361841d03b2) (w 0x1d7c466409f87c2 0x160407c855f1146 0x5c40bc891f0a4a 0xffc0c8843f0fce))))) (q (q (q (q (w 0x2e2c3618a4302b6 0x10741ef809f0de2 0x137448e40e387c2 0x38e06e80e2828b) (w 0x293c12e865b1215 0x247c0b7c581113e 0x94408387a102f2 0x100453a838702e2)) (q (w 0x2e2c517855707ce 0x10741ef809f0de2 0x38c2d585a907c2 0x233407c88a28323) (w 0x38c3d981590322 0x30ca071c3e107be 0x3e411f41918eba 0xf841ef83c50586))) (q (q (w 0x14940b740e381c6 0x5e45a8891f0b9a 0x5c412881070f42 0xf9c2008a75070e) (w 0x1bc45c58a2f0aae 0xf8420e83df013e 0x5be72c8170813f 0x3d8a04fc09f01c5)) (q (w 0x18ac3288457186a 0x293a071c8ff0d32 0x34dc0c88a3d0b52 0xc32071c52701c6) (w 0x26a44eb81ab92aa 0x1ecc466815702b2 0x2eac2f781aa82b3 0xf141e48c2905d2)))) (q (q (q (w 0x1a9473c820102b2 0x247c071857f1232 0xdbc1bd815f076e 0x10e43d982871246) (w 0x2474293872b0e4a 0x2f8c2d884f309ba 0x5c436d809f0fd2 0xf7c361843f0fce)) (q (w 0x229448540e387c2 0x38c5c583a702b3 0x1b6c361841d0872 0xf7c1f082871246) (w 0x10ec392888c81c7 0x229448583a702bf 0x304c32089a90152 0x248c36d86c3049e))) (q (q (w 0x24743d988cd050e 0xf7c27983e109ba 0x57e361815e8357 0x4cc105823d093d) (w 0x1ad4567862b1192 0x7162bc85570d2e 0x2d0c31e856501cd 0x17c128827f0d12)) (q (w 0x57c21b81c50e7a 0x16a40ef80ab019a 0x24543618189147a 0x2e2c3d988cd0db6) (w 0x6ac5178d4b083a 0x67c29382871246 0x247404f88eb01c6 0xf7c27983e109ba)))))) (q (q (q (q (q (w 0x15943d08a388313 0x1be434480e702e2 0x9fc39e8b4302ee 0x17c095843704a2) (w 0x155c04c80cd02be 0x2e2c3d988cd0d86 0x15e4007841d0356 0x23ac071819f0a4e)) (q (w 0xf8426e891d013e 0x62451383df09e6 0x16bc553816e8257 0x137448e87b30db6) (w 0x289c1ef84f307c2 0x2ac0e2812a82bf 0x6240af818f03be 0x10745c586db122a))) (q (q (w 0x248c0d58a2f1a96 0x38c0cf8527050e 0x137448e809f11d6 0x1c641ef84f307c2) (w 0x2552095c0e3013e 0x8cc0958aff13ae 0x38c1ef809f06de 0x1b6c0ac400f801e)) (q (w 0xf841ef82871246 0x26a45d583c881c7 0x1ecc46680e3001e 0xf8427984dd123a) (w 0x41c6d3400f87be 0x38e1d383990872 0x2de42a889bf0dc1 0x12ac60a85570af2)))) (q (q (q (w 0xaf412f87008257 0x2543f98855113a 0xe2c18286e10ad2 0x2de40958f030ba2) (w 0x1f1a095c5570af2 0x123c23e86ff047a 0x6d4300805d19e2 0x4d440388650dc2)) (q (w 0x3643d185510266 0x193c3a9851f0a42 0x37341b986490c9a 0x155c5bc812b06ae) (w 0x1ee4455891507be 0x15e437186dd0f6a 0xbe4275405d87c2 0x140c0fa8f1b02b3))) (q (q (w 0x36e43fd853882bf 0x2e2c2db81790212 0x82c1d387bb0daa 0x1afc49182b700ba) (w 0x24542ab841d1296 0xf7c36187a11156 0x12c09983710402 0x23ac2bc81390046)) (q (w 0xc1a0b7c3e1013e 0xaec0f183f30dfa 0x13c42d28119065a 0x204440e884108ba) (w 0x1fba0b8c0d9102a 0xe620bbc1e710e2 0x238c5c54189874e 0x5c43a981770212))))) (q (q (q (q (w 0x22ac48a841d123e 0x3a5a0b8c1070502 0x1e8402d85d50306 0x5c42d98dca82ef) (w 0x2464369805502ee 0x4cc09c802302de 0x22ac1ef8557083a 0x27c47585790f42)) (q (w 0x228a0b7c37107c2 0x151c56641778586 0xfec5cc89108307 0xfa445141ab87ce) (w 0x7563f48804838b 0x2a20f3c33f14ad 0x55c4d4833d00be 0x249c0bc891e80bf))) (q (q (w 0x23520abc70b0d82 0x8f648781f1813e 0x29da11fc5eb0e8d 0x1adc037826b0fda) (w 0x10043cc896480df 0x1f7411f8b8c8497 0x10043d7879915fe 0x93e2928d02847f)) (q (w 0x97e07781030085 0x27ac135c3d91225 0xaee4d1825e851f 0x244a0abc1571221) (w 0xb0c0ff42bd84be 0xaec07d83b904e6 0x18fc14789130456 0xa3e13582bd06c2)))) (q (q (q (w 0x3b2215ec28711c1 0x1abc0ab428f851e 0x16ec2648b9482af 0x38457843079e86) (w 0x23341e487a9002e 0xd943d787950c82 0x18ec12f8ec8802f 0x8dc3b9430d9226)) (q (w 0xe4c3ba89471eae 0xd744dd865f0a66 0x243c1c980fb04be 0x1dd418689d511aa) (w 0x2ad211bc26b1226 0x97c4a383e90552 0x8dc46a890f01f6 0x9ac143826b1226))) (q (q (w 0xaa607d8ec8846f 0x120c150829d1d05 0x247413381ff0bf2 0x27d47d887670f5e) (w 0xddc077835f051e 0x3b2412f82c313d6 0x1b6c177429d9226 0x64c564833d0016)) (q (w 0x1ecc46683cd07ce 0x24441dc8281053a 0x248c14789151156 0x4bc1af836f046e) (w 0x6dc09c89eb06ee 0x97c16181e10af2 0x338a14ec9131d92 0x381c3ff8acd01ae)))))))) (q (q (q (q (q (q (w 0x249a06bc7a109ea 0x32b402680d7175a 0xa741bd894f1216 0x4cc09c81e10586) (w 0x18ac3bf891504be 0x1de411b8923051e 0x244c0db85791d92 0x35c07d88ea81af)) (q (w 0x1d0463540d79d92 0x117c42f81a2853b 0x32b43ff8afb0266 0x15cc488894f1216) (w 0x1334425891f02f2 0x1e8470387bb0b62 0x298406b89151156 0x18ac34c865108ae))) (q (q (w 0x97c0f082a911d6 0x1de411b8923051e 0x2a0d1c9131d92 0xf9c3fa82810156) (w 0x2eb446689110772 0xb0c0d189270f5e 0xaa4475825f03c2 0x248c14789151156)) (q (w 0x27ac489836f046e 0xfa412f400b9d92 0x244c1bd83b9067e 0x2c36d8ec913d6) (w 0xa862938a048347 0x24441ae87790d62 0x3b24147812f0346 0xa82186c927046e)))) (q (q (q (w 0xaa40d1891106ba 0x5dc579432d9d92 0x15f42af8da50722 0x17345d7891f0f36) (w 0x24544558c990f92 0x1b744f580d70efe 0x8dc491800b0dc6 0xa3c3d08e0706ba)) (q (w 0x242c48988eb061a 0xaa40d18911129e 0x3b24081832d0ef2 0xddc26f89c282ef) (w 0x1de448e802d17da 0x23345f6402d93d6 0x1de401687b30b7a 0x19f46558506805b))) (q (q (w 0x162448f89191d42 0xfc4363802d0afa 0x242c196817707ce 0x1e841ae894f1c0e) (w 0x23ac0d1830d1222 0x22ac00586e30552 0x1de411b8923051e 0x9ac48980d71d92)) (q (w 0xe043d989e28017 0x2bec0738af50092 0x32cc48c89110d56 0x29bc31d822f1b0a) (w 0x3aa44858775122a 0x2c1af80fb11d6 0x165c4cc891c805b 0x1dd40ab84890092))))) (q (q (q (q (w 0xf7c016890e81af 0xb0c34989f8805b 0x3a445188bd05ae 0x1634234877501f2) (w 0x13ec2c7891c82ef 0x14a416b88a313aa 0x68e3ba876d0a4e 0x29ba11bc46915ad)) (q (w 0x9ae3ba8393199a 0x289c1e289e7073d 0xc440d580dd01b6 0x29ec48588a31222) (w 0x8dc10082350482 0x2494135890f1bb6 0x2c2348177050e 0xe7a0bbc02d0eea))) (q (q (w 0xfec1288237944e 0x29ec475891103ea 0x2c07480dd01b6 0x228c487826b86da) (w 0x9041c988bd1216 0x24640168201046a 0xb3c470428f82ee 0x115c4dd42a98eea)) (q (w 0x9743fc84891c32 0xbec05b849e861b 0xc3414a8a751686 0x241c66d82a9040a) (w 0x1643558575122a 0x3b0c0c18b3e816f 0x1f1c49341839ce2 0xbec15e8017053e)))) (q (q (q (w 0xfec140877505fa 0x60c25440178016 0x60c045832a8307 0x3944102883d002e) (w 0x22ac14a82930426 0x15d4005841d122a 0x5e48880590d56 0x94406e80db046d)) (q (w 0x2dc48883fb002e 0x5dc48c80d306da 0x23ac016800b051e 0x27540838c10802f) (w 0xfec475810515f6 0xbda0c1c3650016 0xa5418f823793ae 0x164355818304a2))) (q (q (w 0x42457d418391d6 0x5c0c18911016e 0x5dc48c802d11d6 0xbba00bc36f051e) (w 0xdac7ab8c4f0682 0x2de3ba8ccd0586 0xa1a00bc1f1002d 0x29bc4874177805a)) (q (w 0x2c0bb80b7002e 0x288a00bc28f005a 0xa1432f80c30fce 0xbdc31286bb12f6) (w 0xbbc16081778676 0x242c19d828f0eea 0xa1c016800b002e 0x33045374017805a)))))) (w 0x1e0c48789271222 0x2c2ab877d0efe 0x307 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,12886179868),(6,1153027619761234080),(7,1067459227310850101),(9,128657491853445),(10,9445795941159391469737),(11,1031410084494450716),(13,128657491853459),(14,128657491853475),(15,9445732883617782431840),(18,97926238358055094761816089),(20,1062975417483051052),(22,125904550731804),(24,125357748953229),(28,57728051781671),(32,1026877343580626951),(33,89070240825409),(34,633883637795493608714627383340),(35,7896026217644439642164),(36,15638241382),(39,11602029736067659326807038243826720089420366741510),(45,69825498636343),(46,3164370367886594336411481702342660),(47,574470373337268485758796390444),(48,119685464129957286161620998),(49,6641589058989466239028),(50,67959357408044335892045904457857572870),(53,9445732883617312669792),(55,609131789255671553365013200998),(56,60480052191273),(57,900803498022609028),(61,79724056453164),(62,86321394720812),(63,112709673787436),(64,86321126219820),(65,112710479093804),(67,918813498284212269),(68,106115154387097),(70,17046683673),(71,77078097784923954127315040),(72,9445881501854722744416),(73,1148524020133961767),(74,1823983139865886726),(75,36876591371252581406228503),(78,455617247499204227614418591817),(79,106113342316597),(80,2251602503416454389421705592602649),(82,1062946280425168940),(83,9076798001593970114583),(84,11678236816),(86,6715425560588702113844),(87,54407860475112470654386221),(88,1947329218741984937039550105174022),(89,13423403111),(91,8707894633219455475756),(92,31435318265738588806365201),(101,633899656173319997991035486375),(103,633897239908289924001361887329),(107,69219046899207446368927772),(111,16778772627),(113,4989950664784203822840500410056729),(114,1253441),(115,7895909108656132816919),(120,7711626289117695385670),(123,129757741859017),(134,58335319812791835864408089),(137,1098997066871078956),(138,12885426204),(139,688330328327437770552456183826),(140,10256777044239291965458),(141,1328620170230988866),(144,3164323325258259535273178320568336),(146,125907571646627),(149,778599035681720444560526623232015089508033768722027036676),(150,963857191877664914),(152,869295343664939052),(157,12215132311),(158,887299843549888613),(159,70124486732194070666453036),(160,31435871735624143372337174),(161,9445633791779986079881),(162,8744810653108368932892),(163,7121271975399778410649),(165,1270067323734286354),(170,38387748641265619046948895),(171,135800155848732),(172,19344621092933116425797638),(175,16118532504828590916540500399706284038),(176,1031423831812890668),(180,141574247481332407117613531112983203299344),(181,100067035119783),(183,3914923524390843725198298838204446),(184,650478243747157570800978103692861866989046827905544488234868113801220),(187,4949492320207674682802108741419052),(188,702631366697082908),(189,633899053001794874623564947552),(190,1112518865701904428),(191,9076897086833690034331),(193,10469957660),(195,531481937547124774),(196,74356059205296692592451734),(197,106115624271968),(198,105015038714000),(200,16443228314),(202,60480052568134),(203,7896035226495378194534),(205,98966247776308),(208,396347005858979865),(209,8449559153042958680092),(210,572010482681241625),(211,552186244405247747142592675936),(212,604185469744410227750025855072),(213,58337718155260185004023836),(215,292768063391244305),(220,3579082729848245305361),(221,77378373754329411197542422),(222,237708969987889299084955287558),(223,1071974371340607590),(225,88521357631584),(226,584362408929993607483381612572),(227,792727003912568876),(228,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,990902431893364832),(235,88520954880096),(236,106113677860960),(237,106113677795424),(239,5940563246247708852321),(243,9445795925763610640428),(245,95668317429856),(246,869299193029853337),(248,10470236213),(249,9076653869361651818659),(250,328785315336847385),(251,1315888263718934526745406210719120749578698768),(253,1067481769849749549),(254,1153042464376094816),(257,869299193029853280),(262,7121267464099274096665),(263,83565836730392),(272,9076897086833958805682),(273,2028404384168011847711556643110916),(274,92919806844972),(275,10846969271807239315490),(277,99516876611628),(278,8634071634175985451060),(280,99517145063468),(281,92919806599212),(282,125905424130092),(283,584362106698574738122008051756),(285,70126147015730145602445445),(286,98966516736028),(287,9408947469214754275372),(288,125905155432492),(289,42540245317819201892303407062807289864),(290,6641584561993418833965),(291,12886253632),(292,8412471993069535789101),(293,9408947469213546315821),(294,74658179952714309864571032),(295,118210990096486),(297,1967626490880327118079514537869318),(303,12148031553),(305,35666558697446785790926867),(306,10847144907794660253730),(307,1017909734395904163),(309,47153530636520121029656604),(311,96218610196582),(312,100616656707686),(313,100616522457190),(314,100617059360870),(315,819750800968704165),(316,783718705347706983),(317,819747502366670951),(318,5071186779644190955904848104808551),(319,819750800901554279),(321,114911918678112),(323,15906676780),(324,125907571097644),(325,21103969179240354066210739760404758534),(326,105565196386333),(328,77379369995618930515976288),(331,38387748668291065706119255),(332,117660630548566),(334,1416241617112322320978191464731873665345519622),(336,116010624892972),(337,9408947487359381061734),(338,98966919389236),(341,564566854535776102284522758240),(342,7121298997548439355544),(345,9445602261634724921388),(349,815244448132243500),(350,1099004214166470700),(351,96218744381484),(352,11745452076),(353,11476951084),(354,1058471818325942316),(355,15771983916),(358,15772139683),(359,3800358072196287201305),(360,140204242903085),(363,9003042552144851132460),(364,52230493741087),(366,490949537008263206),(368,1153027620231094441),(369,97318255829036),(370,140750441865369),(371,12886376512),(372,130303604662316),(373,125908847091913),(374,61026586763311),(375,1062946280492531756),(376,8707655929794820931628),(377,1062946280492335148),(378,1062942981554798636),(379,1062946280089681964),(387,160630891567235416268117632105043722780700),(388,1153027620230922398),(391,131403519107230),(395,7932955736791659724953),(400,633902377252655413823825887328),(402,14161297540),(404,14811038588914364519153670),(407,9076843043634604269670),(408,106114751782956),(409,11879563308),(410,1049437680566042676),(411,35667149065308140458106903),(413,106114751733804),(414,97318121750572),(415,11879653420),(416,106114751537196),(417,1098999269787189401),(418,11879456812),(421,1153061705292906672),(423,7084346957107299483693),(442,70730204146705235390537773),(446,106115154485344),(447,1416257944351127874002426289137878434924511236),(448,9224389968580209688678),(449,34088551759894),(453,572022031244861531),(455,463904850170945558),(457,125906229436460),(458,8560230603689764724775),(461,589330793883406368461481697377),(462,13221945523),(465,8670771446647633502252),(466,9445723876418326364256),(469,75566866727932421349359712),(472,864790645600100416),(478,3800484190580187258921),(479,10940031020),(480,4021858630813608386630),(482,12752076954),(485,9408740301982292295776),(487,1153052360249057324),(488,8560307181928007909478),(489,98966918561820),(491,75566055071195379098968215),(500,1062949029674246188),(513,9445705857618749947999),(523,9408668240540568248489),(525,486445941139087401),(527,3837251554846148182041),(529,3837125451857222901777),(536,1108003719121911904),(538,70126146975197199670255779),(546,89070240825411),(551,108312768168068),(552,109412279795844),(553,83566440841240),(554,124805442584708),(558,15089733908562725355524),(559,1459208065542299652),(560,1459221259950268420),(562,1099004218328064201),(563,12885336109),(569,8449428540408032542774),(572,179226167279687),(573,4686004480508332490802),(574,179227241136199),(575,118210990497894),(576,14362935495),(577,1144045712696524903),(578,14362927207),(580,15369789542),(587,21762362033678585266511876),(591,163424709612943488351884935172),(596,1783450743219552262),(597,1783483732595408962),(599,1824016129241743426),(600,5192841610489831369139233959444542),(601,112710814679172),(604,9076766467048917327968),(605,977364688466264088),(606,120407396073604),(607,7121298997547969658976),(609,15772442726),(615,633891798155496993303129145440),(616,1108007568553853024),(617,4503229787091758822713750058360873),(620,986394431803097132),(622,15906480172),(623,5091488995986018538736627939049516),(629,19344621101943064459608070),(630,1765436344710070278),(631,1805968741356404742),(632,1841997538375368710),(633,15906725932),(634,38387896309796549677015065),(635,3800452665933491224649),(636,4056937535863762914958918949142660),(640,139652943274081),(642,1513254010118275088),(643,29017208385589903601303558),(644,70126146975193350909665413),(646,14027432032),(648,14027399264),(649,114912455172192),(650,70125372288516094969315431),(651,14026940512),(652,941364485729419361),(657,14647120164125271072791),(661,10779756655022886530223266403234743678741443117062),(662,1099008615703527629),(663,1328587180855132166),(672,13758644381),(673,6420237143906712584237),(676,3911160153072286081028),(678,905329638778912864),(680,1769972933713297474),(681,9224480056518897189027),(682,67405547480326508163293320),(683,974901),(686,1053967672365301863),(689,1153061708111528038),(692,436900847076179985),(694,4685909894469454659609),(699,436889297707253777),(702,14564384864),(705,119311441666144),(706,119311441272928),(708,14564270176),(709,14563876960),(712,977398780306587745),(715,9076897091780888379494),(716,14698045485),(717,77378373754332164540137500),(719,8154447287659701805158),(722,1806001730732261442),(723,1751958535203815490),(726,2150158270166174264548588851150878),(730,4685909893919765954589),(734,14832853088),(735,121510732996704),(737,14832738400),(738,14832345184),(739,121509793472608),(745,5571353611107091816465),(751,1031425481080111148),(752,122610245099616),(753,140202699612256),(754,122610244640864),(755,140202699579488),(756,122609976205408),(757,140202699120736),(761,1004422578033639521),(762,1144036915529629793),(763,1144036915530088606),(764,141304291393633),(765,9002839869818842349596),(774,122610379333728),(775,122610379268192),(776,122610378874976),(777,122610110832736),(778,122610110439520),(779,122609573568608),(780,141302076940384),(781,1026930678283706420),(782,9445732885817342951520),(783,8191345279406278180960),(784,9445732885817342558304),(785,9445732885816805687392),(786,125907236102188),(787,9445723876418527690848),(794,11602029752402043706506979018667421191080977350662),(795,262470491963644309505084358662),(798,135805726416998),(799,15235047526),(800,137451235827756),(801,17114718310),(813,905329639316308121),(816,1062977070777794724),(819,15771418668),(820,77379222417164391754752096),(821,140200484061280),(822,11601985131855003330188298726582272482140210905092),(823,1648378493828644910),(824,1153049061714173996),(830,360328107062009881),(831,135805323763814),(833,14462819345579271913478),(834,9076870068534930620518),(835,4706078641932123497665996790415415),(837,9076870068534930358374),(838,633902376551498977443769884773),(839,9076870065234516426854),(840,100067035111527),(842,15638012006),(846,495452590638030889),(849,35667370426252420283179049),(852,99517076930588),(854,128108474212454),(855,16577388646),(857,1049464070926041191),(858,15637749862),(864,16577650790),(865,12953460780),(866,1153061708850118849),(867,129205368447020),(868,1472735358306844738),(870,140202632290479),(873,436897547534540832),(874,7248552027),(875,609131789255712101706524459154),(876,73753146011168042858643558),(880,65134747961573578010833545138756894726),(883,2089338279058619450611052665053190),(885,131403116462125),(886,792726454089646124),(888,869295344135118892),(890,77682191642742457229213740),(898,16040943718),(901,17114783846),(902,16040452198),(904,572024228724326431),(905,9445881521096176820326),(906,7969961829224621981798),(912,1076488415456034860),(918,77380661420849020255346832),(919,12080128052),(920,1044943977483362406),(921,1153027620298227808),(928,4685941425712683933737),(931,106114751643692),(932,12886147096),(933,19608222563471558035891137597443014662),(957,4371118938472626196593694367759398139850702852),(963,869299193499615328),(971,125907571605606),(972,141304358510688),(974,981896881704689708),(977,15053092658833045274690),(979,9445732885817342894176),(991,8043699256025940492332),(992,833265441161150488),(997,105565196288045),(998,3837319124235667931153),(999,1031425481885761580),(1001,117661167190105),(1007,1153061708313116862),(1008,869299194036560032),(1010,17249067104),(1012,17248559200),(1013,1044961020786155564),(1014,9076766468696171503718),(1016,77076142299425759340732512),(1017,14499438098204019703812),(1019,14647012050793696116740),(1020,163424709428498568361369796612),(1022,7379517376978602893321),(1024,109962437927015),(1025,38083524784854321131028486),(1027,3350793),(1029,3219725),(1030,32039744327097051387052036),(1031,970583378695953333385852747782),(1033,262473817026188621641226010630),(1034,1837518131762454546),(1035,11601985130493209167369583337635347600329226190854),(1038,3350807),(1039,3219739),(1041,74356059205296692592320662),(1042,574459795531526292528778248295),(1043,443777057987330707907093976387748037460002),(1044,3252517),(1045,3285285),(1046,1098979476296245292),(1047,2089338275129389171431023705268230),(1048,38551851406509712621966464366888673377),(1050,3350823),(1051,125908779868256),(1052,42540123653067608339101475412367958113),(1058,3219773),(1061,1098999269787467872),(1062,3350845),(1063,3187007),(1066,19345137646807024857645062),(1067,124804368728166),(1068,89070240825351),(1070,1769956439830863876),(1071,3252549),(1073,3187015),(1075,3252551),(1076,1153027619828269100),(1078,1153027620230922284),(1079,1004372544080232510),(1080,30529029805961730265759748),(1081,31435318265738591692202009),(1083,1031445275041407129),(1084,1004359347591594057),(1087,1416241615949024695872086655212401595296907270),(1088,140203504705719),(1089,2576128490155725788161253572739078),(1090,1098999269854691461),(1091,3837138964855463813125),(1093,900808995714924616),(1096,1058442680462499884),(1098,756693807639068712),(1099,125907840032812),(1100,292184982579589072035701514265),(1103,534855081420111055030581649461),(1104,1026909785281298532),(1105,729668911339962396),(1106,59380406329385),(1108,134701919838310),(1110,963859390498111574),(1112,118210989703264),(1113,128657491853511),(1114,810737003167514676),(1116,1071984266945257574),(1118,125905155678252),(1122,864780198695960640),(1125,262470491963644302907209203716),(1126,137451705491500),(1127,101167351996575),(1128,8560081976655522865196),(1129,137455463735458),(1130,12886179893),(1131,2109620689871344523598971118075908),(1132,923331392703660076),(1133,5354774034573944441828098336489476),(1134,55617339782617703767531593),(1138,1044961021389996076),(1140,32039854998554296940249104),(1143,981896879490097196),(1148,729666712316706840),(1151,7969961824275544604774),(1153,8032096675654088038385333802631174),(1155,30240126869509),(1158,1058473469204021350),(1163,819744202422255670),(1165,2150192940043835476612703305383940),(1166,1053962173263609884),(1168,3800421122591875735577),(1172,1031414485225668652),(1177,1153027619828211756),(1179,12080128045),(1180,106115154387046),(1182,549710667370013849610878148760),(1184,163421989087109479419942584324),(1186,584377824357790933357278576736),(1187,125906430894124),(1188,129204562903084),(1189,125907571646508),(1190,9003069581441411350572),(1191,1098978926540431404),(1192,1053963821054165046),(1193,122609909063777),(1194,788222854529384492),(1195,819752450236145829),(1196,9445764404414980104236),(1197,77078282328929733648588896),(1198,134703127846956),(1204,75566866727932973387522150),(1205,125905423613996),(1207,75566940623002805772673187),(1209,9445804952204318916652),(1215,1463728159052103746),(1216,12953575568),(1218,1062975419630952580),(1220,137451906982058),(1223,292182262275129493440568803350),(1225,32039854976034099578814468),(1226,1125997774183284880),(1228,9003065077841784488141),(1230,125906228920364),(1233,92919672127532),(1234,463922444504809545),(1235,12953460894),(1237,34088551882774),(1239,8412471988114417819676),(1240,122060220735590),(1241,1098979476296196140),(1243,292182262275129489041381335062),(1244,129205368406060),(1248,9445764386822726950956),(1249,1126019765556764716),(1251,1153027620230799456),(1256,5192881224571088352684290259263513),(1257,824258248953348140),(1258,1062975421308510252),(1259,810733705035399309),(1260,140200686117008),(1261,3579091737045285150737),(1262,9445795929614049419308),(1263,9224227820851481084071),(1264,106115691372688),(1265,1044961022799724708),(1267,94019519832167),(1269,828761847707828252),(1270,7933005282983690838118),(1271,9445602261634254635052),(1272,9445804952206936621100),(1274,75565907308060815123431468),(1275,77380661393812579151159392),(1277,117657945514073),(1278,468429893160771625),(1279,12148031512),(1280,486445391383207977),(1281,128657491853377),(1283,9003074085041038983270),(1284,970583377773463007312172228614),(1285,1099007517063979172),(1286,609140252142318296232056881204),(1287,109963242963009),(1288,17047126142),(1289,35667370430758769427669033),(1292,5172633493307652616791786362437735),(1293,1153027620231119001),(1294,463904850171019305),(1295,8744810653109174239272),(1296,140750441873561),(1298,436900846807285789),(1299,16577446042),(1300,109964048269365),(1301,75566055071195379099230367),(1302,1108007568621101206),(1303,869294787197820956),(1304,1062946280828076076),(1305,14832058476),(1306,47832447057945),(1307,617041529609068566),(1308,1004372544080232558),(1309,567036991404983894360278106208),(1310,100065961246871),(1311,1108004270018969750),(1312,9445777926760680521824),(1314,9445804950007913652393),(1315,833265447134036008),(1316,1049449226176331828),(1317,8781713156154108223584),(1319,8191327264458147430550),(1320,9445881521097653338208),(1321,56631627382820),(1322,633895425929192633554361434208),(1323,9445795925764081000544),(1324,97318120980524),(1327,9445602264932790018144),(1328,3984965150914137309189),(1330,106114751733918),(1331,396364598112100371),(1332,869295345141883030),(1334,137451705639066),(1335,99516675227676),(1338,34088551882790),(1341,3691421732),(1342,574459795051730762488013561893),(1344,1044961022799585444),(1345,9445732885817342435424),(1350,828762947690086502),(1353,137450900111423),(1357,1107991623554752662),(1359,11879653534),(1360,56631627194404),(1361,968384433085423718),(1362,572024229395619902),(1363,9408965512753543913662),(1365,140200686035114),(1369,62870636635070970534658181),(1371,1062977070778040521),(1372,70124745022643749386526856),(1375,9445881498006969508009),(1377,75566940379783685070979175),(1378,9076870068531105128550),(1379,10846928735012479344649),(1380,35738288791561),(1383,59380540940324),(1384,8781713156152967176329),(1385,7010587004609315913830),(1386,64986884076261718724255888),(1389,1099007517265797316),(1390,74356059178275094559613072),(1392,1044961022799323269),(1393,574464024742419781414476505113),(1394,9003042553245705322701),(1396,3579091737044815364113),(1398,14832353435),(1399,3800484182882397790244),(1401,7010564482212260143250),(1403,100063477383175),(1404,9445732883614561083488),(1405,40134926082070),(1407,106114550341728),(1408,6161744002556537618502),(1412,11073396786),(1414,396356902134743065),(1415,436889298781052953),(1417,3579096243397449687062),(1418,968374536071487634),(1422,8523595838),(1425,396364599655661593),(1426,1153051260939010159),(1428,463926292795432998),(1429,391847256133091353),(1430,74356833937021490886369432),(1431,55529028624425),(1435,9261121310098747441318),(1436,531454995149824019),(1439,31435650374687562276347921),(1440,135804451750084),(1441,30240126844950),(1442,1017922379719188582),(1446,396364599655604232),(1447,22972247214591635689095172),(1448,69826907979838),(1451,11073413173),(1452,68915856024422285364953133),(1456,4990007617582793217391283436707893),(1457,1004417622379003936),(1459,8449496083956478656540),(1461,633895425966095133300089233584),(1463,860244157367992361),(1465,1076482915011870838),(1467,1076465322825826422),(1468,38387896309796549945917471),(1470,74357129233564152391721113),(1473,8560262142083443769353),(1474,9445602257235738886297),(1475,9224335911640584355991),(1476,1153027620231053345),(1477,100059853537308),(1483,121510733267122),(1484,463904850171043881),(1485,140200686010538),(1486,106115154387040),(1488,4685936913316762279977),(1489,472936922368302842318548049924),(1490,633892101309401717029830402217),(1491,1153043564894724192),(1492,83018027180057),(1493,14698307716),(1495,2576128491667288936085706539925510),(1496,633883637500336694137533497496),(1497,396351403905458184),(1499,16577446058),(1500,75566940623001156505100451),(1502,8117540285412583686276),(1504,1153061708850094270),(1507,106114550341785),(1508,1053962173263577112),(1509,128657491828933),(1510,9445602261634725052560),(1513,9445602264933259804825),(1520,9076766462650938220691),(1521,8523710556),(1522,486445941139071012),(1523,1053962173263970376),(1526,9003002018649632841890),(1529,21103644621071404903138862566130204713),(1530,7416415375880193605790),(1531,9003002018649632686237),(1533,4353823444802960932889),(1535,73753109063630655013404873),(1536,7084410011900531949695),(1538,108312969625746),(1540,1031440325292630162),(1543,144295842289561565361020107379119323553798),(1546,14647012061241271173124),(1547,120409476751517),(1549,1108014716319056050),(1550,31435871632023757810442248),(1551,109961364119641),(1555,106115086336028),(1557,9445881521097921052768),(1559,128658230165701),(1560,9224471039423098011750),(1563,680091924392255496),(1564,7010587004609114587238),(1571,9445804950005765775456),(1572,999917878962077879),(1575,1126006021661474960),(1578,4353927053985891147849),(1583,33551602663442038795665414),(1584,1053962173263904832),(1585,1053962173263806516),(1586,3837377653436489867269),(1588,436897545118228497),(1589,2576128492272046993798200480104454),(1591,463926291654434857),(1593,2576128492272047016320048250077190),(1594,9445881518898898723006),(1595,1053962173263822902),(1597,9224471030624857383014),(1599,486445391383273513),(1600,5905784839),(1601,125357748199465),(1602,743151115872550920),(1603,9076653868811559428119),(1604,810738653106208914),(1605,396364597642289160),(1606,1053962173935091798),(1607,1053962173263708200),(1608,69826907758642),(1611,572024230804463647),(1612,292768063391211537),(1613,3837233542096906035205),(1616,48380659310599),(1619,10201079832),(1620,468400752277372933),(1622,396352504088174609),(1624,609133602644441523643977244680),(1625,1098984424232886436),(1626,486445941138989091),(1627,7010555477762724143206),(1630,396339309143334929),(1633,1148524020133961894),(1635,436896996301971481),(1636,468400752277348360),(1637,3837377657284981891077),(1638,9003074083389556687011),(1640,815240603465973788),(1641,15906611327),(1643,13758800034),(1650,5638727773255976118991888419274760),(1651,7121298997547969486944),(1653,1126006021661343888),(1659,292185285143085369019565654038),(1660,486447590608248900),(1661,33551602663466231138893873),(1662,499956736397221924),(1663,436899747295649815),(1664,481942341511651369),(1666,1071965574308085862),(1669,75566940555442764048277682),(1675,572024230268117079),(1676,572024229194113079),(1689,396339309344661509),(1691,73752887702700670919999688),(1692,73752887702700670584455368),(1695,4990007617582793082266803685818393),(1696,38387305919409498479984711),(1699,1053967671761666148),(1701,55528894382085),(1702,8707854107422362206348),(1704,1153061709118160998),(1707,436884902143983641),(1711,3246847655897093898265),(1714,125909316288644),(1715,33249297426088779860983830),(1718,1098999269854732484),(1721,74356907868128918665347224),(1722,14499802907367096500228),(1725,436900846807261209),(1726,869294245227552870),(1729,486445941139406916),(1730,125909249630372),(1736,3247018808627530489881),(1738,3800421132487614578713),(1739,3984965149814424313933),(1740,292180447668748317349927657494),(1742,869295895434543206),(1746,999917878961954963),(1748,9076843043634604195911),(1750,1108007568553877702),(1751,118210453495961),(1752,7416419876731041906841),(1756,119989614136321549866778630),(1762,4685909893919766347805),(1763,118210789040281),(1766,55528894308371),(1770,436889298781077529),(1771,1026919682362613907),(1775,396356901530705925),(1776,117658147291287),(1777,436889300391763993),(1781,2576168112700570624422408457125954),(1786,1148555360443310255),(1791,1031430429688012966),(1792,8412530521718588276764),(1794,8449514110450958409861),(1795,572024229798092847),(1799,436897547735506969),(1801,69826908110942),(1805,3579091737048036646929),(1806,999917328065290387),(1808,257520848017082000808675057681),(1809,1022438076188999831),(1810,1107986675685253289),(1811,70125077104573321095487640),(1814,1107991623554752678),(1815,70125113998062017867710609),(1818,3837377684774920298501),(1819,69826908110910),(1820,3800421132487614603289),(1825,3837359656632313913361),(1829,4685936917165052977193),(1830,463901001746030614),(1831,9076770979995400454296),(1834,56631627194409),(1845,9076667383459068944550),(1847,3246811620502199779345),(1848,3579064689608527888401),(1849,572024230804963375),(1850,100067638165549),(1851,1148553157863170223),(1852,486445941139087396),(1854,15771918490),(1856,122608365330550),(1857,1153052362061488304),(1859,38387195193896963911598121),(1862,138004414431395),(1863,98966247579672),(1864,6641512467009475428400),(1865,391847256133115929),(1867,69825498636350),(1870,531476438982516743),(1871,54429986775078),(1872,7379400247656378327068),(1875,1098984424098570404),(1876,125907034874025),(1881,21103746035596512866925192324785225734),(1887,35667149065323534627414051),(1889,436900846807425041),(1890,1031443075883933894),(1891,12886376601),(1899,468429892825489444),(1900,100067638255670),(1901,105563384447028),(1902,105563384447005),(1903,12886155328),(1905,4686004453566807679023),(1909,100065826226228),(1910,92369244815400),(1911,572010485164728352),(1914,864789545618538560),(1919,98966314582044),(1920,222855202038946936513196244996),(1921,572022030372397118),(1923,8560081976655387877385),(1925,584377823914875376269286883422),(1927,137451705639082),(1929,815243902067245096),(1932,7181475932),(1933,328789163828871193),(1934,396361299577217041),(1938,4989943235028163053393220659781640),(1939,531481937547378695),(1940,99516675194904),(1944,3800358068347996520473),(1947,1130537662258315480),(1951,54168251868404479359304285120224337928),(1959,468422745127460871),(1961,1098999269854732357),(1963,16846201029),(1964,9076897086833690296498),(1967,91813382119446),(1972,9445804936813304217769),(1979,75566940623005555088785586),(1980,4989948188904125261088249311592598),(1987,486445941139406884),(1988,119860458971290),(1989,3800421126440300650521),(1991,75322452287510),(1993,869295345543512104),(1995,463924643527991334),(1997,8449437547608025669768),(2001,3726571092053426774041),(2004,490932494578032665),(2018,9445804950007443751057),(2021,864792295673053248),(2023,67401968339036117913903126),(2026,14362771575),(2028,8043636193535657738386),(2029,9445602261634255102097),(2031,130307497607301),(2041,3579082729848781930513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2465117 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c3d78713047d 0x60c00b800b0f32 0x1ecc06b424b82ae 0x212a06bc76b0ed2) (w 0x11c448f86db1466 0x2444451817913aa 0x154c3b9836506da 0x55c0c180170eea)) (q (w 0x92c49387a10912 0x68c4e18b66850b 0xa143b885270a52 0x68e48783df01ae) (w 0x2442142c36114dd 0x14a460481791966 0xa146188773123e 0x1dd400580d70346))) (q (q (w 0x92c493848902ae 0x1fa4399818a81af 0x10045a889268347 0x3692125c00b07ce) (w 0x170c31142858afa 0x1ecc06e815a851f 0xedc1608641078a 0x21b40ec8aff0392)) (q (w 0x242c3f4890f0356 0x7120d5c00b0346 0x1b0c0d5810301de 0x60c00b82870016) (w 0x5da06bc0d7005a 0xa1c06b82351382 0x5c01687e90d86 0x5e3ba800b0306)))) (q (q (q (w 0x17ac3ef8e550c85 0x1b0c1a489a71216 0x101c3f380171246 0x1ebc553402d8016) (w 0x1e54005840701af 0x60e57f843e82ef 0x2c01684070fce 0x280413a82a28357)) (q (w 0x1d9c4ad86db09ba 0x5c49181ab1bea 0x247428685e70f2a 0x2c44081770bc6) (w 0x12fc73b841682ef 0x6ae3ca8407074e 0xb40d581771215 0xb04555402d8016))) (q (q (w 0x39540ec8aff076e 0x1004335818b087e 0x2c3f380171246 0x10fa0bbc281005a) (w 0x1f7a0c5c52d0c2a 0x39544ec85eb0c86 0x5dc361834d134e 0x2c3f380171246)) (q (w 0x3a842c4806a82ef 0x190c0ca8091123e 0x1b343ef8aff0df2 0x2c3f380171246) (w 0x2afc5d2832080d7 0x2463f385890a22 0x153c0488ea10795 0x179c48f80e70ae6))))) (q (q (q (q (w 0x23ac03585cd0bc6 0xb448887830fe2 0x2c0bb890b0692 0x17ea016c00b0802) (w 0x1004005406b875a 0x1e4c362800a8123 0x35e06b800a82ef 0xbda0d5c2d10015)) (q (w 0x1374338807f054e 0x1cb448e81ab0696 0x5dc06b87d10bda 0x1e4c3f380911782) (w 0x31d2048c00b0692 0x31443640d78f26 0x1acc72a857f0936 0x294c36d84570e7e))) (q (q (w 0x24448589af18fe 0x2474396850f069a 0x65423a8bc101ae 0x35443c987db0df2) (w 0x5c491800b0fce 0x243c049891081af 0x35c3bf8a130cee 0x35443ed862b0df2)) (q (w 0x1a9c3c9800b0fce 0x5c49180911216 0x24600584010f5e 0x1f7c3b289530791) (w 0x1f9c3d784010d8a 0x24e01680910016 0x166a06bc3a113d5 0x330c488869d0802)))) (q (q (q (w 0x19dc128800b0fce 0x24448f87810c56 0x24c32186990df2 0x4ca0bbc0171246) (w 0x2a40ba8803036a 0x23ac0738b2b0d1a 0x98448583490cb6 0x107445583530d3a)) (q (w 0x15ac00587e70f7a 0x654750870f005a 0x1e04315867704a2 0x1a6437c8091123e) (w 0x5c49180930c86 0x2862016c177121e 0x1e5471683a9074e 0x10043d7802d1222))) (q (q (w 0x18ac33b82510016 0x1be4048891f0f02 0x248c04986430d32 0x1ac005402d802e) (w 0xfd4090884a80d7 0x5e45f9891f07e6 0x395468085b1122a 0x1d3c3d087bb1dae)) (q (w 0x3ec475842313fa 0x1b94108865908ae 0x1de4035890b0d4e 0xb449383df121e) (w 0x922048c0171246 0xe8465981f30066 0x55c048891107f6 0x1de4035890b1caa)))))) (q (q (q (q (q (w 0x248c00583df121e 0x35c0054091802e 0x375c64440938122 0x2c1d48093002e) (w 0xe7c1288c6481af 0x275c13580db169e 0x1d3c1aa82f70caa 0x39e41b986db0dc6)) (q (w 0xea44758dcd01ae 0xa0404886c31156 0xd9400583fb0d4e 0x248c049890f042a) (w 0x15e409940d7802e 0x41c0cf8bc711d6 0x367454d843904ea 0x1b0c0ab80d70346))) (q (q (w 0x39e00583fb0122 0x279c1e280e115e5 0xd941fd8e2d1536 0x279c5e382ac82af) (w 0x55c3af89890c82 0x8da0abc3fb0872 0x35c51380dd1912 0x31fc36d81570752)) (q (w 0xfec049890f01ce 0x24436180171246 0xeda049c2810016 0x35e049828114de) (w 0x3ec04fc09f121d 0x2c3af88cd01ae 0xebc04f40d78122 0x3342073c00b013f)))) (q (q (q (w 0x40c0abc3c50586 0x14042be41758122 0x5d451e8565147e 0x31bc23a80e7076e) (w 0x149414080171246 0x249c4888179123e 0x5fc0a240e7805a 0x3bc537885707d2)) (q (w 0xd7c333800b0d86 0x39c0ab80910206 0xa041db810301ae 0x2c04f80910126) (w 0x27ac597890e813f 0x244400b89230122 0x81c46540d78126 0x1bf42db8ccb1672))) (q (q (w 0x1e8c17e830319fa 0x21143d08f03101e 0x15f457c40e7909a 0xdbc07383e4828b) (w 0x245445588eb076e 0xa04048800b083a 0x244400b89230d4e 0x249c3be87a10f8e)) (q (w 0x227c48740e7805a 0x39c2c083af09a6 0x92c05585cd028a 0xf9c4c0842d0856) (w 0x5e448f80d7013e 0x2c35380931222 0x1e843be80171246 0x11ea049c02d124e))))) (q (q (q (q (w 0x1ee447581210a46 0x245478187a303e2 0x26ac51780171246 0x1f1c17684a909e2) (w 0xb6445587a107ce 0xb4493877d0496 0x260405583fb1222 0x76c57c409f8016)) (q (w 0x247c04f87e90afa 0x92c48885cd02f2 0x1df400583fb1302 0xbba04fc02d124e) (w 0x2bfc00782c116ae 0x2c04886c30406 0x242c035890f013e 0x1ac11e40d78126))) (q (q (w 0x412073c0931216 0x2d4434180a51aea 0x82c0b781b50bfe 0x3c02e87bb14f6) (w 0x39c4758d4b034a 0x2454455835301ae 0x1df400b8923083a 0x1b0c01689270f42)) (q (w 0x243c04f800b0122 0x296049890b00d6 0x3c17b829b0e71 0x77c24180c1019a) (w 0x1f8415688cf04da 0x24e41d380890d8e 0x27c0528911173a 0x24c485806b121e)))) (q (q (q (w 0x2c04886c3005a 0x28bc0708188801f 0x2bfc436406b9146 0x2292052c7e90127) (w 0x5c491841d00ba 0x27c052802d124e 0x23ac005809112ba 0x3c3bc890f03e2)) (q (w 0x31a427a8158819b 0x1a9c0668c651996 0x5c491841d1156 0xb449387a10efa) (w 0x2940f888eb0af2 0x25743bc890f013e 0x3360058091001e 0x2c010806b1a95))) (q (q (w 0x1d543ae80171246 0x24404f88cd0322 0x3c3bc890f0eae 0xcba035c0cd1216) (w 0x17fc5a18e1304a2 0x390c53d816f02e2 0x2cc48c86b50d4a 0x157c2b2857f08ea)) (q (w 0x28f40bc81a5123e 0x38c2db8911145e 0x1ac02e87bb0daa 0x23ac2bc80cd1216) (w 0x644052850103e2 0x1de44ae890f013e 0x1d643ae87550eb6 0x1e8404886c3001e))))))) (q (q (q (q (q (q (w 0x107401689270efa 0x2e00b89230016 0x10741d98a471255 0x3ec0468908801f) (w 0xb61ed800a802f 0x97a02ec1d30015 0x1ae3bc83b91366 0x2a00bc0171421)) (q (w 0x1b04037408d8b8a 0x81453d406f8b0e 0x2c1928bf68123 0x33607a800a813f) (w 0x44c46a40d78b72 0x38e055898081c3 0x5a073c1cd0015 0x20dc16b40f59856))) (q (q (w 0x170c647411388d2 0x51623b8cf68243 0x1aa20abc1010015 0x1734553415987b6) (w 0x1004789800b1af6 0xb4447685790f5e 0x2a0b7c159125e 0x1e4c49d8101198e)) (q (w 0x24bc1d0892d02de 0x22520b7c8ed02b2 0x1b6c0778103016e 0xf8c2dc892f17c6) (w 0x5c61bb815707b6 0x13a0bac9810789 0x56449741778a06 0x3c7447441598742)))) (q (q (q (w 0x3c64371817702f3 0x383c2dc85b517c6 0x24c40ab81ad1af6 0x15e449f87a1115e) (w 0x5c0b88159125a 0x25820acc8ed02de 0x5c649b816f87be 0x266a0bfc23312a9)) (q (w 0x1e244af418987b2 0xf7c49541ab8aae 0x7361ef896c838b 0x7360e6805b1ce9) (w 0x194a0e9c00f19cd 0x2e120efc62d0dbe 0xf844af41f183b2 0x1a64350893e83e7))) (q (q (w 0x8f62c58290846f 0x9263578ad31ef1 0x28aa057c0af12e1 0x1acc386424b8bca) (w 0x3f62135c73f0e76 0x1e7452f82cb0392 0xa46361886d014a 0xa6e28b834d0e75)) (q (w 0x7214fc6331d7d 0xc844fb82a38b86 0x10043cc82cd0592 0x22b2153caab0ef2) (w 0x159c15380ef0206 0x1bac11f42a78fa6 0x8fe3cc86c5062a 0xaa61608aff0089))))) (q (q (q (q (w 0x2e6c11f879507be 0x12142b1423f8f32 0x183c0158c8d0936 0x22b423588850b86) (w 0xdac1b687dd011e 0x29443ae87650ee2 0xae3cc87af0802 0xb2419085bd0545)) (q (w 0xac5cd823f059a 0x29443e982a70336 0x159c09784010f5e 0xae2bc87990ae6) (w 0xf840cd835f0701 0x2c261812f0f62 0x15e42de8be70b8a 0xeaa047c0b30af6))) (q (q (w 0x3cdc69b423f8ef2 0x23e3ab8567011e 0x335c16483e311b1 0x2bfc09783e10336) (w 0x15e42e185670c4e 0x13540bd86690016 0x170c29e846f0062 0x14942bc8567011e)) (q (w 0x170c572408f8eae 0x15e43f4808e82f7 0x1d7c29285671ae6 0x1dd40bd408f825e) (w 0xa8e080802c82f7 0x1502153c3a715a9 0xf841ef800b077e 0x8ac26f89f48597)))) (q (q (q (w 0xd8400c877907c6 0x1de45f681010016 0x12dc25a82cb0336 0x1f4c29285790b86) (w 0x342a165c567025e 0xa142f08be70f62 0x221429e839d1116 0x14942bc85671a6e)) (q (w 0x4bc3e9879b0596 0xf7c1f389b885a3 0x5c5f387a10f92 0x15e42e685e70bc2) (w 0x155c3ae87d30596 0xb6609787790336 0x222c07f83e10015 0x1f4c2bc82d9050a))) (q (q (w 0xb4409787790336 0x4141ef83be850b 0xa140088019025e 0x3d5c4b7410586de) (w 0xb2c69b879b050a 0x14942b387790a7a 0x4bc3e981050336 0x3fc477888a820b)) (q (w 0xf7c00584d9077e 0x15e41ea899107c2 0x24f42d742858596 0x282c13e42d18bc2) (w 0x8fc1688be70dd2 0x8bc0828579011e 0x34dc2928bed0c76 0xb2c142819b0ef2)))))) (q (q (q (q (q (w 0x23e09787d30ace 0x2c04783db1321 0x4bc142819b0202 0xb62e2802c811f) (w 0xa42080c579011e 0x1eec1f186db13a2 0x16f45f385b10fd2 0x23c2e2800b0596)) (q (w 0x5c3d0877d0af2 0xae08089910056 0x23ec047c3e10199 0x2a080c9670056) (w 0x170400540ff81fe 0x8fe3d08d16820b 0x9f629383651eb1 0x2412142c85307ed))) (q (q (w 0x15fc47f42cb81f6 0xb664c3805b13ca 0x1a1c1e883e713bd 0x2a17dc7590eae) (w 0x3ac00540f381e6 0xbf660b800a81d7 0xc0e63180fb1791 0x168412286af12dd)) (q (w 0x3ec43b80f912be 0x91629387970eea 0x914478822f1e51 0xa242328adb0606) (w 0x1e5c23487750912 0x9161f18156845f 0xc0e4ab839b04ed 0x2a42f285370c41)))) (q (q (q (w 0x30bc2de89450a2e 0x281c386870515fe 0x1272186c7e90eea 0xebc51043118a2a) (w 0x33e06787348643 0x7c61a487e903e1 0xa6a195c7e9138d 0x16c437c8be30db6)) (q (w 0x69c1f386230f8e 0x1fa428b81db138e 0x19f214dc7a10efa 0x1dac59b432d89fa) (w 0xd2e2f38016865f 0xee01d803f0525 0x182409b84fd1705 0x11fc38a85cd020e))) (q (q (w 0x15fc29286951362 0x26643b6817a86ab 0x1ae47628adb1166 0x20dc2c484690a22) (w 0xd9412443818eea 0xe463f280168713 0x4fe19f86b5027d 0xcf403d823305ed)) (q (w 0x4f417b407b8132 0x22ea03fc07f09d2 0xf601e803f1686 0x4f63ba84b71331) (w 0xe841ae80cb1cd5 0x4a42f4855e8197 0x178c00b439b8f36 0x7ae0f5800a873b))))) (q (q (q (q (w 0x26da1d5c0571839 0x34e21dfc5730222 0x1d8c3aa860f0c26 0xae2bd802a8787) (w 0x1fb21e5c79b17c1 0xea40a343d18d82 0x5f6143817c828f 0x389a150c35f0541)) (q (w 0xc945de43eb8112 0x105e3ba8f3687fb 0x2562211c77917d9 0xdac4e1442f867e) (w 0x44e3ba8112886f 0x2c32235c77912d1 0x1d1419b447b8af6 0xab61fd82ac866f))) (q (q (w 0x2da252c4471325 0x1e2c35140b7917a 0x12fe02486d88953 0xa5a261c78b18a9) (w 0x22451d42978f0a 0x38623380e089af 0x3b8a0a2c78b0289 0x1df43e244d987e6)) (q (w 0xa4625b829089b7 0xefa26fc78f131d 0x15bc04e43bf8f1e 0x13963158a60813b) (w 0x552058cc810161 0x1e3426941558f12 0x13ee5bc86e089a7 0x14aa0fbc69b03ed)))) (q (q (q (w 0x15fc51645019d3a 0x147e3d780168a2b 0x5a294c795002d 0x1eac00b452b8f26) (w 0x14de3d680168a67 0x5a29cc70b002d 0x104400b45418fce 0x15163eb80168823)) (q (w 0x5a2a5c643002d 0x1c3c00b45638e0e 0x161e3ea80168af7 0x5a203c407002d) (w 0x17c400b44018802 0x163e2f680168b1b 0x5a20cc419002d 0x102c00b44098812))) (q (q (w 0x105620a80168817 0x5a209c413002d 0x17ac00b45938f32 0x16863ef80168b37) (w 0x5a2d1c7db002d 0x1f6400b45a98fba 0x5e3f180168b57 0x120a2ddc7bd0bed)) (q (w 0x1ef42fa44838f7a 0x17163de85f88b83 0x2a0a8c1510015 0x534005416782ce) (w 0x53e0a7800a829b 0x2a0a9c1530015 0x20c00545c98b92 0x3b6076800a8107)))))))) (q (q (q (q (q (q (q (w 0x2a0e5c1cb0015 0x59400541cf839e 0x3f607e800a82cb 0x2a0b6c16d0015) (w 0x1f400540818102 0x7060e0800a80fb 0x2a2dfc5bf0015 0x74400545c78b8e)) (q (w 0x70e0e1800a83a3 0x56a005c1730015 0x574042415b82ba 0x5760ae81dc810b) (w 0x265a0b9c1d11329 0x1acc2a541dd8986 0x18842bd818c8b97 0x1d542d58a830b52))) (q (q (w 0x18ac261418d8eae 0x178e37c854b0b9f 0x184c39d85cb0e7d 0x15ec2d145cb8b12) (w 0x26442e789968bcb 0x16242be86f90a96 0x16f41ce818d0b56 0x1dd44cd87570eaa)) (q (w 0x15f40ee8990831b 0x31843158ba70b12 0x16ac37c85630a96 0x1dd44cd87570eaa) (w 0x13cc4f8418d831a 0x173e54f8f6883bb 0x676207814d0339 0x3ae07e80eb1189)))) (q (q (q (w 0x342207c76703fd 0x5fc05481d10a26 0x10dc46280670102 0x5340a88153067a) (w 0x92c600839c81a3 0x2a0bfc5bf0b5e 0x1efc04185c702e6 0x6441e6831302fe)) (q (w 0x1d6c3ab875d01a2 0x5ce2088ac281a3 0x17020bfc6f90b41 0xc4e2b0824b8332) (w 0x34da19ec35f1f95 0x5a289c5250a5a 0x2322b0c51f0822 0x15c45a645bf87c6))) (q (q (w 0x10dc0a983cc8b83 0x10442d145c78586 0x17ae07f88c48bcf 0x15c424845ed81da) (w 0x64c0ad457188ee 0xb1c2608949078e 0x130607f83248327 0xb8e00582e30789)) (q (w 0x293a2f7c07d0015 0x15f4295834b0a2a 0x152c68245f18a4a 0x36441c1847704a2) (w 0x26442408059125e 0x17d64cb85730222 0x67c4bb8a35132d 0x104c05481d711ea))))) (q (q (q (q (w 0x2a0a2fbc411082a 0x2a42fb834b0afa 0x253a2fbc4150826 0x103c2e345f98ef2) (w 0x1a547e2440f8586 0xecc0e584428bf7 0x39cc70d8c5e8c27 0x18ce3be857509b6)) (q (w 0x92e127824b1361 0xeda0d5c1ab0f8d 0x190e21d843f178e 0xf5a324c63f1771) (w 0x10042d141998332 0x152c2a0853907af 0x22cc342464f8a3e 0x14e43b385370a66))) (q (q (w 0x313c1a68c468cd7 0x1d9433f863d02d6 0x5ae3f486af0ebe 0x128e28886950945) (w 0x18f629484070b51 0x16aa338c7e905c9 0x280c630467f8a52 0x1a1e2bd85a08d03)) (q (w 0x291233fc3910cfd 0x1a2635f85110fd2 0x1a3620584090151 0x8c2349c05d0885) (w 0x1a3211cc23903f6 0xc6c241882500d2 0x1f0403888f28637 0x16c45f1864e8d37)))) (q (q (q (w 0x334c20046a38db6 0x18443438afe8d63 0x14ac2d446878fd2 0x1de429885968d6f) (w 0x18341a780c70946 0x1cf42d5868b0616 0x14441af86950a72 0xd3e29485e68617)) (q (w 0x128e1a5852b09a1 0x31840d1c3ad0345 0x323c1f083db18c6 0x16f427185bf09e6) (w 0xef463b4531811a 0x318c630837d0d46 0x128c45683e107b6 0x4c00e801b17ce))) (q (q (w 0x138c2798d471166 0x16fc298808d0b7a 0xd2c29585aa8a63 0x14c42df82868b2f) (w 0x168434686808a63 0x126424e860d018e 0x7400d873d089e 0x1ba435c8fdf1166)) (q (w 0x14c4288839109c6 0x1cf436186808037 0xb463040c78a22 0x1a1c21f449d89c6) (w 0x1ca424e85bf8d62 0xe4427181fb018e 0x16fa063c01b0a62 0x2d620fdc7290722)))))) (q (q (q (q (q (w 0x1a5435f81fb07b2 0x13cc00d85310db6 0xf6449741fb818e 0x166c20a85a0893b) (w 0x14441c8849d0b9e 0xc2c4b0449d8a62 0x14c41c883df07b2 0xa0436784f30da2)) (q (w 0xc2c72a81888617 0x16820c4c4f3093a 0xd344d3868d0b36 0x31c0fd873d0312) (w 0x6c29885110722 0x16842cd89a68037 0x6e2de801a818f 0x14441c8858916d5))) (q (q (w 0x6c38e87170a62 0x1ce200dccd30b7a 0x62600d87370c32 0x1cec2ce85bb0a89) (w 0x92a0fdc01b003e 0xc2e2bf846b0b3e 0x1b045d588570441 0x3e412589b107a2)) (q (w 0xf4626384a48443 0xf9c1f6838912bd 0x1d3c71a4389883a 0x9b41268e2488d7) (w 0xb041e3424d86ca 0x101c2c98440893b 0x152c2a085a289c7 0xd342a084408b3b)))) (q (q (q (w 0x16ee2a585a28b3f 0x16fe1b6836b1169 0xf542df83db01fd 0x173c1b0825e8b9f) (w 0x179e1a585a88b9f 0x16aa306c59b14c9 0x11a43f546198a96 0xa7c14946a38d72)) (q (w 0x4643fb847704ae 0x1a34335859c8233 0x168a149c5390a96 0x19ba14fc4070a52) (w 0x21fc44e84870166 0x1f147398569012a 0x149451f855f0b9a 0x1804785409596f2))) (q (q (w 0x1744364455f89fa 0x180633e860308fa 0x7a31acb790c69 0x39a337c1d90fd2) (w 0x2584016861f07b6 0x14443e485cd0cde 0x1dfc2b3856f12ce 0x365c3d1466f954a)) (q (w 0x176c5d784f10dc6 0x39c47846b18bba 0xb40d78c990c3e 0x299c46541af8b12) (w 0x85c26688f1033e 0x19445f181d50c46 0x1b6c00d8cb5159e 0x25843f486c30e76))))) (q (q (q (q (w 0x22dc4b18511035e 0x25c472a862b0d42 0x1dfc71b86fb0df2 0x246c1318752835f) (w 0x1f3412b845b1026 0x6bc4b384771652 0x1bfc2e685db0d62 0x258c71b87c90df6)) (q (w 0x2a94350877f116e 0x66a0d7c9710c56 0x259a0d7c1af0cde 0x6bc2b5856f0702) (w 0xf042668be284c7 0x124c2478057175e 0xf042648be280af 0x6f42138327175e))) (q (q (w 0x3a5c23b83db00ae 0x177471b86ff0df6 0x15e3bf86a10f92 0xccc073811f0339) (w 0x2924288873907b6 0xf64143805712ce 0x1be42e6867112c2 0x3a5c71b87c912be)) (q (w 0x22dc4b1812f1742 0x98c0d786450efe 0x326c085811880af 0x12ac05d80b91032) (w 0x15c42638baf0aa2 0x259c23b867d00b2 0x1bec37f85db0702 0x2e8474b8e370f92)))) (q (q (q (w 0x1dfc45b89630e22 0x23c413181af0d42 0x7c44b0405780ae 0x24ac74b80cd07b6) (w 0x2d04268405780ae 0x1df426740e78afa 0x139c66689708217 0x21c45a8fa309c2)) (q (w 0x33407f854311e2 0x2c1e2819101da 0x269c3618339029a 0x10fc195892b063e) (w 0x174085805d0406 0x23c4088854e8233 0x3c45a0419d92be 0x6740ec858b0c4e))) (q (q (w 0x168c14f853908ee 0x25b42b78fd50b9a 0x1cea078c5a10696 0x14cc631850d0316) (w 0xe7407887570ed2 0x62e2d0859b134e 0x6be27984dd18c5 0x1a5439d86db015e)) (q (w 0x259c1c086bf0a22 0x166c4d3839d0316 0x14cc07840af8b42 0x3a0c2888c6312ce) (w 0x166c4d380af0e7a 0x38da057c5a1073a 0x1e1c1f3868d0efa 0x25b2078c6f90a2e))))))) (q (q (q (q (q (q (w 0x130c2cd85370d6e 0x158c31580a918c6 0x1fa434682930af6 0x1df45bb418b8df2) (w 0x25c40c587a1087e 0x259c38f85170fd2 0x2ec64d418b8a22 0x15c426385490c6e)) (q (w 0x135c49580590cfa 0x18c418083e712be 0x19ec71b811112e2 0x176c6b381950cea) (w 0x1a7c23b84db0bba 0x1e843be88b712c6 0xc340c541bd92ce 0x188c391871f0e36))) (q (q (w 0x1c343828aff045a 0x16242c588f1037a 0x25b437c87e90ace 0x2bfc11686208317) (w 0x98e3f4870d0e0a 0x1fa400f872301e1 0x8b43d381bc803f 0x76438488f10336)) (q (w 0x62c131801f15fe 0x28e44b686f90fd2 0x7e37c87a10efa 0x3c62e687a109b5) (w 0x62e3f489a70e6d 0x16fc4af83430491 0x62c4b08d19005a 0x2b6c0f78559006e)))) (q (q (q (w 0x278c34586850dd2 0x5ec024848918c6 0x14942be87a10eea 0x1be45a883e70d82) (w 0x17342f485e101e2 0x5341e440378efa 0xb1c04082f281e3 0x54c0a88d471142)) (q (w 0x147c209849c82f7 0x147c20a80f08317 0x14a4208839881e3 0x98e1cd8bf483df) (w 0xde408183611141 0x2bfa180c0ef0ef2 0xc9e21d843d0662 0x2a2195c4e70109))) (q (q (w 0x3bc4504339839e 0x73c3a38bcc8687 0x32a159c2b30382 0x266a065c4070a52) (w 0x5fa1bcc2a30802 0x145c149417f8b9a 0xe662a5873d1d06 0x34da1cdc78317f5)) (q (w 0x109e2be834b174e 0x19a403889a71649 0x124e28885831162 0x1276675814d0151) (w 0xd0a17dc69505f5 0x8aa019c3010066 0xcc1808343848a 0x2c464b81328067))))) (q (q (q (q (w 0x168c29589528603 0x10fa264c51f0b42 0x3c43a380a9039e 0x62a26bc35f0316) (w 0x17418444e186be 0x108a2a1c14d09cf 0x168c2d087630c2a 0x2bfc343857b0592)) (q (w 0xd7c28f83c70a82 0x152a211c2a31336 0xc222a4c6f900e2 0x1684264859b0846) (w 0x150428f83c90a92 0xc26151899b06be 0x108e21f86170e75 0x1e842d985d10c69))) (q (q (w 0x18742f081a88ab3 0x124c292801b09e6 0x15cc28889e50ef2 0xe844c385670056) (w 0x1fa401983ad127e 0x351a0d4c2a31336 0x13cc26e861d0bc2 0x14442c184930036)) (q (w 0xeb449f83a1130e 0x160e151899b0fd2 0x24fc2c1847b1391 0x266c0cf8033075a) (w 0x2c8c4f245838546 0x10fc0cf81a90b06 0xcc1d089870fd2 0xa8c4cd82450d86)))) (q (q (q (w 0x22840f082228353 0x2ce46af80ef1952 0x40c038825d0142 0xdbc4da88df06aa) (w 0x27942bc82a30f06 0x13aa050c48700b6 0x2c3c0ab41e189b2 0x3f607e8e008447)) (q (w 0xd563fc81e10529 0x272226cc1b51fe5 0xeb449f82238446 0xcc151899b0352) (w 0x4142e4879c8b07 0x2841fe88a1035a 0x16c4f2857f0206 0x1b0c5f186db07d2))) (q (q (w 0x9140d4810d0b06 0xe844c383ad127e 0x286151899b0066 0x6a405085b901f9) (w 0x134c4d840a1848a 0xeb449f82230afe 0x1f242e6805b13ca 0x1e0c3d080a107ce)) (q (w 0x266c01983a1130e 0x3f605083790546 0x6a6311801b0e75 0xa8c4cd84010141) (w 0x160e14d89808447 0x10a421682830351 0x38dc37c80fd0856 0x2841f387c90b9a)))))) (q (q (q (q (q (w 0x261c3c182230f42 0xa8c4cd80330742 0x162420184de8143 0x27942b981110706) (w 0x1fa428888b10a9a 0x261c49f80391906 0xeb405082370742 0xe6151899b0066)) (q (w 0x24fc641812f05b1 0xe41d680a1046e 0xa8c4cd80330742 0xeb449f83090073) (w 0x266c01983a1130e 0xce01c83790546 0x188a01cc5410641 0x102c4d340a18a8a))) (q (q (w 0xb2a07ec43d0886 0x7ec31340338066 0x88e4d38fda83f7 0x16a211bc39d0c79) (w 0xba41e242838802 0x54c2f7800b1302 0xb661b585c68597 0xba621f859b0e8d)) (q (w 0x10e2171c14d05c5 0x1d1a184c33b074e 0x110c190c43d0816 0xb040b283c486f3) (w 0x73c0e081658152 0x5ec03e81748807 0xb1c279843705e6 0x5d63618d470f62)))) (q (q (q (w 0x5d426e808305e5 0xdac16185c70f66 0x1b0c07680ff1142 0x104436341759336) (w 0x25c41ea817482f7 0xcc4b883df0066 0xe662c9839882eb 0xe5c08382510289)) (q (w 0x14a41b2841103de 0xcc1f08970828b 0xea4673403382ea 0x10a600d861c82eb) (w 0xda431e834b0259 0x9b45348397065e 0x22429481c915fe 0x4b62038593074e))) (q (q (w 0x38da006c593001a 0x3a0c149432f87ce 0xda62a086950bf6 0xe5e28f84130bc9) (w 0x147c16c81511169 0x153628f82d889bf 0x3aa1a7c51f069d 0xa62075c51f05b2)) (q (w 0x165c1f389771d26 0x152c28f85a3069e 0xe4447a8acf0a72 0x137463045c786de) (w 0xe742bd81dd13e2 0x70c0e8861d0152 0xe440fe85110b12 0xe5c05445e5811a))))) (q (q (q (q (w 0x188428b859b0786 0xf0e1c883a50c4e 0x19f423b85390c31 0x172c14c862309fa) (w 0x147c1c883c30afa 0x7442fb81648787 0x3c6c18f83c30386 0x17944c885c70db6)) (q (w 0xcc1b78215011a 0x5961c880cd11ea 0x188c29b850d0039 0x9cc1a585970746) (w 0x70e1c8854b037e 0x3ae0b280eb12c1 0x7442f780ff09bd 0x5960c580f10152))) (q (q (w 0x3b407f854d0085 0x2582075c0eb03a3 0x8442e3827382ae 0x33401980eb0dca) (w 0x24aa075c0eb07b2 0x24bc1ea836f82ae 0xe8e76e80eb81d6 0x158c2cd860f03b9)) (q (w 0x25dc1f38f8a8787 0x16ac33f85a10a72 0x1a0429985630786 0x137e47a85c30b7a) (w 0x1a022f4c0590b81 0x183e4f885f789ba 0x18740c7839d03ba 0x26442c4851103fa)))) (q (q (q (w 0x23d44bb85490bd2 0x146c4d245e989be 0x67c1d281c31a72 0x3bc081847b118a) (w 0x26441ae8779048e 0x19f42a381368387 0x187431084fd033e 0x1642b981c30b9a)) (q (w 0x13cc2fb41c39322 0x166c1ce83330b96 0x14cc20c860e8667 0x106633f85a10a6e) (w 0x14dc299850d0d01 0xccc2f1867f0832 0x17a426f89910386 0xa341d188f5132e))) (q (q (w 0x1a020e1c0eb0066 0x126a199c1dd079e 0x158c2a58bcb090a 0xe740ae80c50666) (w 0x14440fe861d031e 0xf8c26f81c30b12 0x31607583a3132e 0x70e29985630b2d)) (q (w 0x6643108a8302b9 0x70c34085370b7a 0x17c4292857d174e 0x3ac06281998696) (w 0x137427440c58746 0x158c3408bcb0387 0x5741ce80c10666 0x3060fe8511031e))))))))) (q (q (q (q (q (q (q (q (w 0x3aa062c3910189 0x31606280eb87b6 0xe5c63185c30479 0x147c29c80f50cce) (w 0x314075892e81eb 0xdc43db8752818b 0xcac0e340eb8aae 0x34c2f5415d85de)) (q (w 0x87422c87a51196 0x360c3dd8f190416 0xb644c688bf1f0e 0x5442f541c78a3e) (w 0xb6420883650792 0x634213423d8a3e 0x34120c6c3910696 0xf9c12885a11f9e))) (q (q (w 0xd4c595839b0222 0x8f44bb432b8aae 0x265c24085e30656 0x17944c8802b031a) (w 0x31406688f50722 0xf8404689610066 0x8f60ab818d92c2 0x23342e083e70be9)) (q (w 0x147c08180ef118a 0x2312195c487132e 0x14a4596833381de 0x30430e43718206) (w 0x162428881e70036 0xdc44bb832b1322 0x3ec47a83910332 0x30611e80c5031a)))) (q (q (q (w 0x25820c6c39d0b51 0x31406083df0762 0x1b9410c85c6818b 0xcc06080c504e6) (w 0x3141f180c0818b 0x3c40c580a88183 0x14442148a56818b 0x75e0eb8af883cf)) (q (w 0x59210cc07b1169 0x173c1ea808d02ae 0x30606083d907b6 0x2ec20b2c3a90565) (w 0x100426b423d8d86 0xd7c2a183c88567 0xcae2c9851f0802 0x292141c51f0505))) (q (q (w 0x10f21b8c40109c2 0x164c0ec83a9080e 0xec628f8f0e8747 0x164c20cc40110d9) (w 0x1004060442780ba 0x135e21380c08853 0x7740d4839d1791 0x318a26fc517079e)) (q (w 0xf3c0ee81a9073a 0x7ea270c5490a2e 0x13a628b81d70696 0x1d1c0ed83e109c1) (w 0x3042c9840b0d1a 0x146e2c9843e89c3 0x7642e0c3e111e1 0x171c361851a8b8f))))) (q (q (q (q (w 0x138626b80c109c2 0x138428dc3e11255 0xf0c11644d789ae 0x152405785a10b86) (w 0x13a434643c38b26 0x13860ec85930816 0xde2274c5c30749 0xde62c981d9075e)) (q (w 0x10fc20584df0d19 0x2f2226fc6c30b26 0x108c1ce84f309ba 0x137c57f84090b42) (w 0x23b42c985490d86 0x102606084d706f2 0x164c21f8549018d 0x31e060842900ba))) (q (q (w 0x135e20589a709c1 0x31e06383e30811 0x7640e283af01f9 0x3042c980c711da) (w 0x101c5c540c78812 0xea45c540fd883a 0x164c20e80fd064e 0x1b0c0ba40fd8182)) (q (w 0x3f420083e112be 0x10fa07ec0c106f2 0xde61f0832780ba 0x32c47884070d86) (w 0x3f447980c10b26 0xd9c41140fd818e 0x47e08f814704f2 0xf7c5e980f312bd)))) (q (q (q (w 0x3040ec80c70b26 0x3f41f1842901fa 0x168472a854a828f 0x164c22089a70b36) (w 0x2bfc72a827484f3 0x23c41d08e6b04f2 0x23cc294840707be 0x304019814711da)) (q (w 0x72063c0fd018e 0x108c1fe81dd09ba 0xe742c981030a92 0x2cbc1e1859b0e8e) (w 0x185c30a86110d4e 0x164c2cd8747087e 0x77426e8c7681fb 0x185c07e857b13e2))) (q (q (w 0xe743a3843f15fe 0x24a07ec5930b36 0x10a407e85a10af6 0x24e01980c10b26) (w 0x3f62c9840705d1 0x14a407e839715fd 0x3f606085930126 0x15ec2868aff051d)) (q (w 0x32c19383e118c6 0x14cc29b84070b42 0x3042c980930c7a 0x24e06080fd0d86) (w 0x145c1e781dd191d 0x166c2c9868d0a8a 0x77450f40fd873a 0x2bfc30b857b13e2)))))) (q (q (q (q (q (w 0x10fc1ce859b0b26 0x304361859301fa 0x16842bd818281fb 0x1b0c07e8429028f) (w 0x24e06085930126 0x9440fa8e9f12f9 0x18a41b484810d1e 0x1a9c3728a0113fa)) (q (w 0x15142c383e70422 0x102c4d384070696 0x152c4d381a881fb 0x76c07e8a010a2e) (w 0x1b942c9840b0d1a 0x7d41cd89c481fb 0x12043b3868f04a2 0x2f9429c83690b46))) (q (q (w 0x1b942c985491402 0x6a607e82110d4e 0x1d9c347825103e9 0xda42d1848112fa) (w 0x6a450085390a96 0x164c2cd834b134e 0x30407e82110dca 0x28042a541a98066)) (q (w 0x164c0d481dd8b42 0xcc06080fd0dca 0x1a3c13a81828353 0x167434a87670902) (w 0x269c50083990a96 0x1b942c9859b0696 0x14a401980c101fa 0x77406380930352)))) (q (q (q (w 0x31c060859301fa 0x31e01980930dca 0xf7c49583e30655 0x24e04980c70182) (w 0xf1c1e2836d02b5 0x6342c9851f0552 0x1141e381c90eca 0x31e28f85930552)) (q (w 0x31a07ec33b13dd 0xc9c17083b307c6 0x3f2063c5930692 0x164c19380c707c6) (w 0x178c4b640c78692 0x10a406380c081fb 0x14b469c40c78126 0x30400680c68307))) (q (q (w 0xcec193400d8126 0x30629585e68127 0x660ad80190dd5 0x164c31e860d09c5) (w 0x2d605a8294818f 0x56e08a8edd11e9 0xa8c0ad80e51d1d 0x54c1e4418d82b6)) (q (w 0x23342ae854a8353 0x1584208817b0ee6 0xa847e583b90a52 0x173428f835f0ef2) (w 0x15e44b083e31af6 0x4bc006811507c2 0x25fc012418d831a 0x196432985b70c5a))))) (q (q (q (q (w 0x7762bc86d51f0e 0x182c78c83d11b05 0x3fc02142758daa 0xf640e8404381da) (w 0x118c2aa89b084f3 0x16450189670a16 0x4dc0a98de10096 0x10440bd81070792)) (q (w 0x147c062817303de 0x14a42e783d5025e 0xf6c13c818c82e7 0x3c940fa418d831a) (w 0xa8c49541ef80b2 0xb86497827987aa 0x16ea0d4c4110351 0xe5405442e98a72))) (q (q (w 0xf9c20a8413070a 0x13f430185cd002e 0x14e435a854b0e72 0x1a4427c43678a3e) (w 0xbdc177807d0102 0x3145d183c8872b 0x8cc462836d02a2 0xd4c6a58367072a)) (q (w 0x15e44c68977076a 0x147c09789610aae 0x1ec25943998a9a 0xf240628c6102a2) (w 0x10440bd83650352 0x147c0e386db0732 0x121c4b083e10a9a 0x1f406481c280f7)))) (q (q (q (w 0x163c22b80a918c2 0x21c400b86510b1a 0xe6c59c83e7132e 0xabc128826f14ea) (w 0xd4c2ab88bf056e 0x199c2a586b50a72 0x22644cb40178a3e 0x54c2d785cd0b1e)) (q (w 0x137427986810a4e 0x39e41008017072a 0x352c24383e10a3e 0x15e42ab897706a6) (w 0x16dc2d883b5025e 0x4bc03d87b90b66 0x143c03f401792c2 0x6a40628c6109ba))) (q (q (w 0x1ee400b817b06ca 0xf8428f807b0b62 0x3bd4062401792c2 0x19e2a6806d00ce) (w 0xe340bd81a90d01 0x129415883b5098a 0x3e1c013820114fa 0x147c52c86d51b06)) (q (w 0x3c644c880670d7e 0xdb40c5406d92c2 0xd9c119827f118a 0xed41a982b7056a) (w 0x1ee4b0855712ee 0x2f2c03e85c91a99 0xd940d480c518c2 0x1b436d807b02f6))))))) (q (q (q (q (q (q (w 0x1afc2a6851f14b2 0x39e2036c99100ce 0x4bc4b083b514fa 0x1f426e8d4c80f7) (w 0x6a40628c611796 0x1fe28f817b06ca 0x16c403f87b900f5 0x264435f806700da)) (q (w 0x4bc52c8579002e 0xada00bc96107c2 0x19c03f83b5048e 0x1724082868080cf) (w 0x1a94333899100ce 0xf8400b86970d32 0x29640ad812f12c2 0x140c24681f6802f))) (q (q (w 0x8c13a40678da6 0x1e0c36d806703ba 0x25dc4d183e90272 0x40c077894f118a) (w 0x6b46bd8e0f1e32 0x15e44c681570b72 0x234a033c77914b2 0x14e42a58ac50a3e)) (q (w 0x5c03386970d32 0x634006803302b6 0x19e3338c62802f 0x5e00b83db03a1) (w 0xf6400b846704e5 0x2ae4412406d802e 0x1b41f1801680f7 0x167c08f80a8802f)))) (q (q (q (w 0xea42038529178e 0x1a3203fc57b00db 0x32650d840b0446 0x10fc2d4818f0671) (w 0x150428f8401072e 0x10ec0c7830e823f 0x10041eb85a9087a 0xb24375415b8a3e)) (q (w 0x73c1e384c9093a 0x47c21f8765144e 0x6362a084010a3e 0x844495818f8692) (w 0xcc1ef8aa107c6 0x1a320d4c017001a 0x70e21d8443039e 0x299434681c10879))) (q (q (w 0x1aa41d681c3068e 0x6a400b854107c6 0x17ca0d4c0331caa 0x71e3b58537062e) (w 0xf5a064c5410191 0x70419c41d18a3e 0x147c200859c83ef 0x6a60d48539002e)) (q (w 0x41c088824f12d9 0x10740658b8a8447 0x91e19d86128467 0x93e2a586c306d1) (w 0x194c3a18af710e1 0x72c190426f97ca 0xcec47642b58386 0xad62a082b50386))))) (q (q (q (q (w 0x72c15bc5410831 0xc3e3b281d08593 0xc5e0d482c9002d 0x1143b281cf0189) (w 0x1162008541023e 0x11208fc4010805 0xc5c476833b074e 0x10e218bc0170352)) (q (w 0xad208fc401023e 0xad60d48017062e 0x5c2e083e1001d 0x15044994317856a) (w 0x170400b81a90643 0x168215ac2b5062e 0x1fc051829f038e 0x28bc1b9406d80da))) (q (q (w 0xad400b83a9042a 0x62a03fceff0066 0x152432185a30eca 0x147c14085410d86) (w 0x1fc0f981c78802 0xad40d480170752 0x1fc22988f080ff 0x1b0c0e1407f8352)) (q (w 0xf8414fc5410387 0xad419088f0856b 0x1fe0d4801700fe 0xd3c361812f0089) (w 0x7040e780a90af6 0xf12022c541056e 0x11400b416782ce 0xf84022c07f0352)))) (q (q (q (w 0x13b442e8cf8856b 0x17c51342b78c6e 0xe9c63185a904fe 0x1374279857b0b9a) (w 0x277439e8d7b0876 0x13f428f8401119a 0x66c35f824f0c16 0x6b42dc82b5025e)) (q (w 0xcec006807f008a 0x17e00b85410352 0x16a42d0852b01f9 0x35ec2e6851f0802) (w 0x66c019805f12ce 0x11415a807f025e 0x24ac00b8541001a 0x18f44af405f856a))) (q (q (w 0x173428f8541021a 0x66c022805f1af6 0x3403f812f056a 0xaca022c1a9002e) (w 0x6a402280170a82 0x10ec37c869a80bf 0x1b0c17480cb0992 0x147c536841d0a82)) (q (w 0x11400680390802 0x56203fc0170352 0x100421d40cb875a 0x4bc06585410d86) (w 0x5c0d48045001a 0x163c2d4401780fe 0x52a022c52b0a6e 0x207c03b816301aa)))))) (q (q (q (q (q (w 0x1b8c282887b1016 0x31a40998cff04ea 0x28942dc8d33161e 0x15e43538e0f035a) (w 0x1fc00b805f00ef 0x36019800d0352 0x10fc1e4814d134d 0x17e1f98496802f)) (q (w 0x1fe12681f70fc1 0x15fc12585990dad 0x35629286c108fe 0xd4c048890706fd) (w 0xf7c77f40fd8efa 0x1a6406a861a8297 0x257c02d896d0066 0x1bec3654159801a))) (q (q (w 0x9842bb877a82c7 0x208459c81090292 0x16942a884a51196 0x194410482d302c6) (w 0x1e843158aa109ca 0x2f8c2db85b30efa 0x52601986e5001a 0x6a602781090aed)) (q (w 0x19643178deb1026 0x1df4019865303be 0x6a446541df801a 0x343be80331bd6) (w 0x9942bb852e8353 0x2f2127cb390212 0x2f60da80550a06 0x1b2c37e824f1281)))) (q (q (q (w 0xb4c0d480bd0c5a 0x82410d82d505b6 0x52406a896703be 0x16c0d2896d02b2) (w 0x1e844b188b712be 0x1df45f185b70b66 0x341ef814b11e2 0x7da06ac0330dca)) (q (w 0xe9c03f4149849a 0x52c49580d507f6 0x19f203fc3df0f96 0x17f443381dd08fa) (w 0x37ac25585d50bfe 0x8443538a011a02 0x2f8c2d985b700fe 0xcc37289630efa))) (q (q (w 0x52c478800d0f42 0x16c4085407f87be 0x84416f40d58fd2 0xf1449580750572) (w 0x150c101831f0016 0x1743f480d5064e 0x2f8c2d883d912c2 0x3401986e507be)) (q (w 0x364099407580fe 0x1d61f1807480ff 0x3561bd875d05f5 0x1b9a03ac15700e9) (w 0x18ac793825d030e 0xf8c03a41598d32 0xeb41a4869280eb 0xfd405841878fd2))))) (q (q (q (q (w 0x6a620e80b187e6 0x1fa402e808d03f9 0x2bfc4d3826a83bf 0x34dc1d2850d0392) (w 0x7262be87e90a26 0x80e3c4868316a1 0xd64f6803500dd 0x120a037cdc50c6d)) (q (w 0xb041e24209862a 0xc4c2ad42118152 0xf2c7408e1c8437 0x6543e18386849b) (w 0x18d42558d410a46 0x2f8c78c86e30ab2 0xcc3be862b0ea6 0x9961a9800d0f42))) (q (q (w 0x1bec0848b131c25 0x194410584a5169e 0x16cc2db87b9159e 0x1df4315869904ca) (w 0x3401983531a96 0x170c2868a5484cb 0x174267426b8fd2 0x1d41f0808d0126)) (q (w 0x9d6006877d0fd2 0x19a159c3e11715 0x1d42be826b0556 0xaa465b40678d6a) (w 0x120457183e7014a 0x3435a806712da 0x19e3f48075067e 0x26041548bb71c9d)))) (q (q (q (w 0x1fa403a857d0536 0x1f0c6c8426b801a 0x11dc0de82a98a9e 0x2cc135896d0222) (w 0x343be896700ce 0x2e740d1895f0056 0x19e13a81a311e2 0x16243448b7303cd)) (q (w 0x343d0877d00ce 0x7c43f48075067e 0x68e12f88c480cf 0x21ba0f3c2c10639) (w 0x7c60938da50712 0x17e212fc40d03cd 0x1bb4021426b80ea 0xf6c36386810106))) (q (q (w 0x20e1f3807512c2 0x20c1ea83e10601 0x17845a88e7304d6 0x28fc62481070b9a) (w 0x2cc3d0857d0f36 0x343be87490056 0x108402a81388107 0x1df47038b510a02)) (q (w 0x18ac26186fb0f42 0x4e202ac00d0066 0x1f0c35881b31592 0xc1c5f186e300aa) (w 0x11dc26186fb07b6 0x25844b189671c0e 0x18ac0158f270f42 0xcc34c800d0efa)))))))) (q (q (q (q (q (q (w 0x147408785ac80ab 0x1df45a884f70a9e 0x305404b410f88ee 0x176c35884ab0172) (w 0xc1c5f186e3021e 0x38d423b86ff0df6 0x26344c883e10986 0x17e414c805507aa)) (q (w 0x18ac34c8f270106 0x1df43d0803300ea 0xdec00687490056 0x23440f888b48107) (w 0x1e8403a89611346 0x15f4138800d0efa 0x234407688c4812f 0x25c1ea83e11346))) (q (q (w 0x1d44e986b5067e 0x2e1c61c409784e2 0x1dbc37c8e3707ce 0x12045a28d050ece) (w 0xcfc0418271012e 0x34033877d00ea 0x7ac45480e08107 0xaa204bc96107c2)) (q (w 0x25dc23b84c30222 0xac3be8991132e 0x4441f98300821f 0x25844bb8e9307c2) (w 0x1d24015877d0f42 0xfb457141b3801a 0x1d2414c81b31db2 0x6ce35a8481001a)))) (q (q (q (w 0x268c0f8c1030665 0x28f4549426b80ea 0x1d543ab8a3f16c2 0x25844bb80e10eba) (w 0x14942be800d0f42 0x28f409d800a84eb 0xf6c0738a4f0062 0x3b640168d190b9a)) (q (w 0x14942be87a104ea 0xb42073c00d0166 0xf6c46284370b7a 0x393c3af810301de) (w 0x1d405980e702ae 0x2aca073c5250afa 0x2a4228851700fa 0x6444548151029a))) (q (q (w 0x227c13a83e701c2 0x25844bb809707c2 0x344d1857d0f42 0x25e03a833f01ce) (w 0x41c7118f5f0d15 0x173471b8a4f0df2 0x3b640168d1907da 0x1df43d089a3012e)) (q (w 0x1ad4292857d001a 0x25e03a80e70d82 0x25c09dc2bb04d5 0xa6204bc07501ce) (w 0xf54151805580aa 0x1d24019862b021e 0x4ec0d940e7801a 0x1d4041809701ce))))) (q (q (q (q (w 0x17845e5408380ce 0x25e2c48dad0932 0x187c0f5826d04bd 0x38dc3e486f90b9a) (w 0x343be87a100ea 0x1144112840e81cf 0x9441cf88d1024e 0x1b1c04b84750cf2)) (q (w 0xd9404bc0e707ce 0xcfc4b083e1011a 0x1444006877d00ea 0x18ac3cd86bf0b12) (w 0x43e01988b10d32 0x173c01683db012d 0x1df403a833f021e 0x1afc2c48511001a))) (q (q (w 0x22c434c862b0f36 0x8c413140978066 0x162403a8525012e 0x176c08d8226812f) (w 0x38dc33b87c503c6 0x1b7437187390df2 0x115c52986510db6 0x18ac34c84850932)) (q (w 0x343be87a10066 0x231406d8248821f 0x23407388d107ce 0x25841b289a307c2) (w 0x265c08789d304e2 0x144403a833f131a 0x25c1bd86bf0b12 0x10a06dc0670106)))) (q (q (q (w 0x258c08789a307b6 0x36c1ea85f912da 0x1d419f837b012e 0x1afc2c4851100ce) (w 0x34407040978106 0x3462c4807507c2 0x1b6c00d8f530ca1 0x40c07788c507d2)) (q (w 0xcfc06889610ef2 0x1a64315858900ea 0x1292068c0331162 0x19442728595099a) (w 0x1bec39c86db0f76 0x34641f68e370df2 0x18ac3be87a11db2 0xa8c00680330d32))) (q (q (w 0x1d419f88b101a2 0x34635f8511090e 0x16242428f8f0941 0x265c4bb85730222) (w 0x3a4c1f080b081b7 0x344bb85730222 0x2c40f889608163 0x1d44cb80db1346)) (q (w 0x36e1ea872e8163 0x25c06880b10546 0x1d2404185110d7e 0x19c76f808380ce) (w 0xc9a033c08301ca 0x3e4c49583e107f6 0x1fa403a86c300ce 0x25e1db89ee8107)))))) (q (q (q (q (w 0x260414840b180ea 0xa6c2de85c3191e 0x20c05887790392 0x3403a86c30fd2) (w 0x1bec35840b180ce 0x130c05c854f04c2 0x1e8431584771652 0xcc006877d0d4a)) (q (w 0xac0dd40d18222 0x39603a87e90d86 0x3941f3842b0961 0x1fa44f7800d0efa) (w 0x482072c0750d86 0x34433380e50b7a 0x24b4058893b0222 0x22bc49880750106))) (q (q (w 0x19c47689350056 0x24bc03382788107 0x1c82041c0670106 0x8ac39881bf0586) (w 0x3bb404780828163 0x77a041c0670106 0xafc0ae408f87c2 0xff457f81db0456)) (q (w 0x77c3f486c303fa 0xa42068c5890206 0x343be8075065e 0x1cec64786f90fd2) (w 0x34400d85bd0b86 0x1b0c3f4808f1256 0x20c288806700ea 0x245a033c06705c2)))) (q (q (w 0x3a9a041c0ed01fe 0xff2047c2310ef2 0x1ecc5ff40e78206 0x182087c7570ed2) (w 0x11ec71a82f9182a 0x111c03a8f1b03ea 0x1a9c10a874f0caa 0x7d401f83730066)) (w 0x1fc033042a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(5,990879889287643164),(6,1867902),(7,869296443176157224),(9,128657491853445),(10,9445795941159391469737),(11,77380476696672315590836252),(12,72241361272592638654390301),(13,15906611296),(14,128657491853475),(15,591800023836902029828777836596),(18,97926238358055094761816089),(20,1062975417483051052),(21,13422501913),(22,14831845441),(24,125357748953229),(25,1867876),(26,968384432145899622),(27,567043943540058350934156902452),(28,106115020038270),(29,57177356402695),(30,12214247431),(31,1026860850771992601),(32,1026877343580626951),(33,10872168476),(34,1153041915560050814),(35,7896026217644439642164),(36,15638241382),(39,11602029736067659326807038243826720089420366741510),(42,4624919288422770340577957539905561),(43,445704660241359649037070352436),(45,69825498636343),(46,106113677393948),(47,2576044302072030219539882782564356),(49,6641589058989466239028),(50,67959357408044335892045904457857572870),(51,15301607464),(53,58035154771588932394557484),(54,42539210840643644973725444988363137121),(55,1416241615948943546426631198513611734683615238),(56,60480052191273),(57,900803498022609028),(58,1867821),(59,3726679176245191876633),(61,574461911225524617121948041319),(62,79724055724060),(63,396362399088844819),(64,77524495597596),(65,100066430205980),(66,918813498284212253),(67,918813498284212269),(68,106115154387097),(70,14831845404),(71,106115020169260),(72,30240126869539),(73,77378373754325563443871772),(74,1508137262241711316247756733093249720378759865093300174854),(75,5192774758402758198374673874157612),(78,55617339782617703566205001),(79,9003002018646411214876),(80,633897541549340921010334974048),(82,869299193364873260),(83,9076798001593970114583),(84,11678236816),(86,6715425560588702113844),(87,42540123623354931997419917406840291380),(88,64684837084294098379915308),(89,13423403111),(90,3837287585292434587665),(91,1062975419094163500),(92,31435318265738588806365201),(94,3578997139462407987212),(96,9445858983856384753760),(98,801719906965225500),(99,619028357102712614083636478048),(100,106115221364862),(101,7121276477898954121256),(102,1253404),(103,77380034168492422027870305),(104,8117472722072323751980),(106,606655606428988413214257365047),(107,10268450909),(109,1474625),(111,16778772627),(112,1098997069219889205),(113,12953575441),(114,68916889186252329949798422),(115,120960776052898),(117,441403896276361253),(118,1204252),(120,97867206213660),(121,12147957788),(122,633879707421268555250920751148),(123,129757741859017),(126,2576029444373633373271881788030982),(127,1089564),(128,109963243102280),(130,14832853020),(133,77379369892028441565323360),(134,58335319812791835864408089),(135,1130532164096164041),(137,1031434826525966380),(138,12885426204),(139,688330328327437770552456183826),(140,5192841610489425392133779195592732),(143,7121271971548802416668),(146,125907571646627),(149,778599035681720444560526623232015089508033768722027036676),(150,7121267464103233831008),(152,869295343664939052),(158,127558718603469),(159,6789163011583706447916),(160,31435871735624143372337174),(161,9445633791779986079881),(162,455617247462315248014429184073),(163,77379443679004187721449568),(164,477902285929814551773322608668),(165,98966314524700),(167,120407194820636),(168,10403078172),(169,14698111004),(170,4685909894469521956895),(171,1482780),(172,292184982837834473620835213337),(173,1153056757490581630),(175,16118532504828590916540500399706284038),(176,1031423831812890668),(177,38387896264766051968630826),(178,9445602261082954891292),(179,855777398494437404),(180,141574247481332407117613531112983203299344),(181,9113560859510785753184),(182,14832328732),(183,105565196386349),(184,12886376493),(185,2051917674868441117938050558485432931809722393),(186,7121298996998213673056),(187,11602029736067659326807039755094706603395811319814),(188,2150158273793505179762831797780505),(189,129204898218028),(190,135805055344684),(191,1153025966668111967),(193,73753219780124993801306312),(195,869294245227003932),(196,1071984269495500896),(197,97868279955500),(198,7121235915262046609436),(199,7121204390064655015964),(201,9224430480633541001245),(202,60480052568134),(203,7896035226495378194534),(204,77379185420062662083739677),(205,98966247776308),(206,3691844252222281754401416835285044),(208,396347005858979865),(209,864790645130281092),(210,572010482681241625),(211,552186244405247747142592675936),(212,3914819519292217459876731923144726),(213,6715425560590380023870),(215,1067472970534256684),(220,3579082729848245305361),(222,272257964813297280542673154266508491653145),(223,1071974371340607590),(224,106113677910044),(225,9445602261630898765852),(226,98967321157672),(227,58337386221965893806948393),(229,106113677860892),(230,7896026217644439642157),(231,106113677795356),(232,1153056760510554238),(233,58337681351871520808796200),(234,990902431893364832),(235,9445732883614091321440),(236,106113677860960),(238,2190757759251507702798627941646361),(239,110513871388700),(240,2576158192857875969968924962979846),(243,8781505959783715618860),(246,869299193029853337),(247,40877614981350711733550390980802510873),(249,100067638165533),(250,328785315336847385),(251,106114550341660),(253,5192831713317004968010873360859232),(257,14462819362621702144006),(260,1076488965278654567),(262,7121267464099274096665),(263,83565836730392),(264,855770800954933292),(268,584362106440311308392790917164),(269,609132393755537921764811071585),(272,73752408001751721028927585),(273,60755163722899053518987287),(274,92919806844972),(277,99516876611628),(278,8634071634175985451060),(279,574473396647937163520800882712),(281,9445602259981631406108),(282,125905424130092),(283,77380476813767555505176672),(284,8744810645413466284197),(285,70126147015730145602445445),(286,633883637500336689738950049836),(287,69826371133527),(288,125905155432492),(289,42540245317819201892303407062807289864),(290,1482797),(291,9445602253386373496860),(293,8043748800566691414113),(294,64987068543702453739053174),(295,1315882818037380709224180410035757498385981446),(297,1967626490880327118079514537869318),(306,37885087208246245145835877386854539270),(307,1017909734395904163),(311,3691665974348887616946776137940996),(313,105557411659804),(315,819750800968704165),(317,819747502366670951),(318,1108019663920128183),(319,819750800901554279),(321,1153056759436812414),(322,14610109571392357122078),(323,15906676780),(324,125907571097644),(325,21103969179240354066210739760404758534),(326,105565196386333),(327,9445732879219534594144),(329,8560208090637752320102),(331,4685936919916181127255),(332,117660630548566),(334,1416241617112322320978191464731873665345519622),(335,869295891608338460),(336,14161453100),(337,1482817),(338,98966919389236),(339,7932969247040450404496),(342,869295895434543256),(345,100059853537333),(347,1204381814968621811881270167616687441633656836),(350,1099004214166470700),(352,11745452076),(353,11476951084),(354,1058471818325942316),(355,15771983916),(356,869278849178107932),(357,71636972365953642808049692),(358,15772139683),(359,3800358072196287201305),(363,9003042552144851132460),(364,137449892577308),(366,490949537008263206),(369,66497930638777719883923484),(370,140750441865369),(371,12886376512),(373,125908847091913),(374,61026586763311),(375,1062946280492531756),(376,8707655929794820931628),(377,1062946280492335148),(378,1062942981554798636),(379,1062946280089681964),(382,120409476751388),(385,39549320097733549837842482221934747745),(388,7121298996997743968300),(389,75565796731189057953775713),(390,72242025630137904681238624),(391,1153052359444029566),(392,8560226109437798056039),(397,325348827401290810495617364372725725077607),(402,14161297540),(403,9445602264932789518364),(404,14811038588914364519153670),(405,869294242341322780),(406,941292458992803865),(408,106114751782956),(409,864790645130166336),(410,1049437680566042676),(411,3837386676579804274711),(413,106114751733804),(414,105565465780288),(415,11879653420),(416,106114751537196),(417,12148056227),(418,11879456812),(421,122609975935072),(426,95043462200108542265697293611040429485459839018647556),(439,92362466721820),(440,869294242341322796),(442,70730204146705235390537773),(444,9445602264932789518389),(446,106115154485344),(448,15369576544),(449,34088551759894),(452,445704358858477490217320702004),(453,572022031244861531),(455,463904850170945558),(456,17248010336),(457,125906229436460),(461,391843407506751513),(465,869295343665135712),(469,31435871668058053327265809),(472,104465752735870),(478,3800484190580187258921),(479,423386197419933721),(480,4021858630813608386630),(482,12752076954),(485,968378385838825619),(489,98966918561820),(500,1062949029674246188),(501,8560190076241860485289),(510,990910677425340548),(512,12953575550),(515,106115691372670),(523,138004079018200),(525,486445941139087401),(527,3837251554846148182041),(531,869264003757867036),(535,1153047412648255532),(536,1108003719121911904),(538,70126146975197199670255779),(539,137453584539692),(546,89070240825411),(551,108312768168068),(552,109412279795844),(554,124805442584708),(558,15089733908562725355524),(559,1459208065542299652),(560,1459221259950268420),(562,1099004218328064201),(565,3837377671029682757637),(569,8449428540408032542774),(572,179226167279687),(573,40134926139417),(574,179227241136199),(576,14362935495),(577,1076488965479981159),(580,15369789542),(585,633896634670477245199182913577),(590,9224241329451071307804),(591,163424709612943488351884935172),(593,118210788573280),(594,3911115109379162546180),(596,4058747620859629346857),(597,1783483732595408962),(599,1824016129241743426),(601,112710814679172),(604,9076766467048917327968),(605,977364688466264088),(606,120407396073604),(607,9003069579788855607398),(608,14161297436),(609,495452590436966473),(612,9445804926914612150369),(616,1108007568553853024),(617,549710667369536414716009046057),(619,7969862739584237944928),(620,3579082729848781873169),(621,69827176546398),(622,15906480172),(626,486445941273698309),(627,9445602264931581558812),(628,1153040265621274720),(629,19344621101943064459608070),(631,1805968741356404742),(632,1841997538375368710),(634,38387896309796549677015065),(635,3800452665933491224649),(637,7951019038278024659525579240570886),(643,29017208385589903601303558),(644,70126146975193350909665413),(646,14027432032),(648,14027399264),(650,1108007568553877654),(651,14026940512),(652,941364485729419361),(653,98967321116701),(655,2056318),(657,14647120164125271072791),(660,16577388670),(661,16577650814),(664,1067474621144481888),(665,16846250110),(667,16846119038),(668,16576921702),(672,17248559230),(676,131400095686697),(677,16040050790),(680,1769972933713297474),(681,9224480056518897189027),(684,21103888019891378516788015862324412422),(687,4787223123837444722041542645784609),(689,16040943742),(692,436900847076179985),(694,4685909894469454659609),(696,31435871731112847029248008),(699,436889297707253777),(701,16040452222),(702,14564384864),(705,968380035575570528),(706,119311441272928),(708,14564270176),(709,14563876960),(710,122609976205438),(711,122610245099646),(712,977398780306587745),(713,141300197212256),(715,9445858996502446194784),(718,9224480028478732746854),(720,1153052361390276734),(722,1806001730732261442),(723,1751958535203815490),(725,9445859000902036996222),(726,2150158270166174264548588851150878),(730,4685909893919765954589),(734,14832853088),(735,98968060067892),(736,98966247284760),(737,14832738400),(738,141300130111585),(740,14832738332),(743,1466433),(745,5571353611107091816465),(751,1031425481080111148),(758,105563988426780),(759,8117288053044708474908),(764,100617462030380),(765,9445804932963335544934),(768,11601851324660888495659621928494594336004543684633),(784,9445732885817342558304),(785,9445732885816805687392),(786,125907236102188),(793,21103969149531304502132178767990464518),(794,1416263397510015100891965212239675438364377094),(795,262470491963644309505084358662),(798,9445858987704877244542),(799,15235047526),(800,137451235827756),(804,75566940622992357526364262),(807,12953043046),(813,905329639316308121),(816,1062977070777794724),(819,15771418668),(821,9261337509270549151846),(822,11601985131855003330188298726582272482140210905092),(824,106115154255968),(830,360328107062009881),(833,14462819345579271913478),(834,9076870068534930620518),(837,9076870068534930358374),(838,106115691053182),(840,100067035111527),(842,15638012006),(846,495452590638030889),(849,125907571744812),(854,128108474212454),(855,16577388646),(857,1049464070926041191),(858,15637749862),(864,16577650790),(865,12953460780),(867,129205368447020),(873,436897547534540832),(883,2089338279058619450611052665053190),(885,131403116462125),(888,869295344135118892),(890,77682191642742457229213740),(904,572024228724326431),(928,4685941425712683933737),(931,106114751643692),(932,12886147096),(933,19608222563471558035891137597443014662),(971,125907571605606),(974,981896881704689708),(977,15053092658833045274690),(997,105565196288045),(999,1031425481885761580),(1001,117661167190105),(1012,17248559200),(1017,14499438098204019703812),(1019,14647012050793696116740),(1022,7379517376978602893321),(1024,109962437927015),(1025,38083524784854321131028486),(1027,3350793),(1030,32039744327097051387052036),(1033,262473817026188621641226010630),(1034,1837518131762454546),(1035,11601985130493209167369583337635347600329226190854),(1038,3350807),(1043,443777057987330707907093976387748037460002),(1044,3252517),(1045,3285285),(1046,1098979476296245292),(1047,2089338275129389171431023705268230),(1048,38551851406509712621966464366888673377),(1050,3350823),(1052,42540123653067608339101475412367958113),(1058,3219773),(1062,3350845),(1063,3187007),(1066,19345137646807024857645062),(1068,89070240825351),(1071,3252549),(1073,3187015),(1075,3252551),(1076,1153027619828269100),(1078,1153027620230922284),(1080,30529029805961730265759748),(1081,31435318265738591692202009),(1084,1004359347591594057),(1089,2576128490155725788161253572739078),(1091,3837138964855463813125),(1093,900808995714924616),(1096,1058442680462499884),(1098,756693807639068712),(1099,125907840032812),(1110,963859390498111574),(1114,810737003167514676),(1116,1071984266945257574),(1118,125905155678252),(1122,864780198695960640),(1125,262470491963644302907209203716),(1131,2109620689871344523598971118075908),(1133,5354774034573944441828098336489476),(1134,55617339782617703767531593),(1138,1044961021389996076),(1148,729666712316706840),(1153,8032096675654088038385333802631174),(1155,30240126869509),(1158,1058473469204021350),(1163,819744202422255670),(1168,3800421122591875735577),(1172,1031414485225668652),(1177,1153027619828211756),(1179,12080128045),(1180,106115154387046),(1187,125906430894124),(1188,129204562903084),(1189,125907571646508),(1190,9003069581441411350572),(1192,1053963821054165046),(1205,125905423613996),(1209,9445804952204318916652),(1216,12953575568),(1218,1062975419630952580),(1230,125906228920364),(1233,92919672127532),(1234,463922444504809545),(1237,34088551882774),(1240,122060220735590),(1241,1098979476296196140),(1258,1062975421308510252),(1261,3579091737045285150737),(1262,9445795929614049419308),(1264,106115691372688),(1265,1044961022799724708),(1271,9445602261634254635052),(1272,9445804952206936621100),(1277,117657945514073),(1279,12148031512),(1283,9003074085041038983270),(1284,970583377773463007312172228614),(1285,1099007517063979172),(1286,609140252142318296232056881204),(1287,109963242963009),(1294,463904850171019305),(1298,436900846807285789),(1300,109964048269365),(1303,869294787197820956),(1304,1062946280828076076),(1307,617041529609068566),(1312,9445777926760680521824),(1316,1049449226176331828),(1317,8781713156154108223584),(1321,56631627382820),(1338,34088551882790),(1341,3691421732),(1344,1044961022799585444),(1350,828762947690086502),(1361,968384433085423718),(1362,572024229395619902),(1371,1062977070778040521),(1379,10846928735012479344649),(1383,59380540940324),(1384,8781713156152967176329),(1389,1099007517265797316),(1390,74356059178275094559613072),(1392,1044961022799323269),(1393,574464024742419781414476505113),(1396,3579091737044815364113),(1398,14832353435),(1399,3800484182882397790244),(1405,40134926082070),(1407,106114550341728),(1408,6161744002556537618502),(1412,11073396786),(1415,436889298781052953),(1418,968374536071487634),(1422,8523595838),(1426,1153051260939010159),(1428,463926292795432998),(1429,391847256133091353),(1431,55529028624425),(1436,531454995149824019),(1439,31435650374687562276347921),(1447,22972247214591635689095172),(1448,69826907979838),(1457,1004417622379003936),(1461,633895425966095133300089233584),(1463,860244157367992361),(1468,38387896309796549945917471),(1470,74357129233564152391721113),(1476,1153027620231053345),(1477,100059853537308),(1483,121510733267122),(1484,463904850171043881),(1486,106115154387040),(1492,83018027180057),(1497,396351403905458184),(1507,106114550341785),(1508,1053962173263577112),(1521,8523710556),(1538,108312969625746),(1543,144295842289561565361020107379119323553798),(1546,14647012061241271173124),(1549,1108014716319056050),(1551,109961364119641),(1555,106115086336028),(1560,9224471039423098011750),(1563,680091924392255496),(1583,33551602663442038795665414),(1584,1053962173263904832),(1585,1053962173263806516),(1586,3837377653436489867269),(1588,436897545118228497),(1589,2576128492272046993798200480104454),(1591,463926291654434857),(1593,2576128492272047016320048250077190),(1597,9224471030624857383014),(1600,5905784839),(1602,743151115872550920),(1603,9076653868811559428119),(1605,396364597642289160),(1606,1053962173935091798),(1608,69826907758642),(1612,292768063391211537),(1616,48380659310599),(1619,10201079832),(1622,396352504088174609),(1624,609133602644441523643977244680),(1630,396339309143334929),(1636,468400752277348360),(1637,3837377657284981891077),(1638,9003074083389556687011),(1650,5638727773255976118991888419274760),(1651,7121298997547969486944),(1660,486447590608248900),(1661,33551602663466231138893873),(1676,572024229194113079),(1695,4990007617582793082266803685818393),(1696,38387305919409498479984711),(1701,55528894382085),(1707,436884902143983641),(1711,3246847655897093898265),(1714,125909316288644),(1715,33249297426088779860983830),(1718,1098999269854732484),(1721,74356907868128918665347224),(1725,436900846807261209),(1726,869294245227552870),(1730,125909249630372),(1736,3247018808627530489881),(1738,3800421132487614578713),(1740,292180447668748317349927657494),(1748,9076843043634604195911),(1751,118210453495961),(1752,7416419876731041906841),(1756,119989614136321549866778630),(1763,118210789040281),(1766,55528894308371),(1770,436889298781077529),(1775,396356901530705925),(1777,436889300391763993),(1781,2576168112700570624422408457125954),(1791,1031430429688012966),(1794,8449514110450958409861),(1795,572024229798092847),(1799,436897547735506969),(1801,69826908110942),(1808,257520848017082000808675057681),(1815,70125113998062017867710609),(1818,3837377684774920298501),(1819,69826908110910),(1820,3800421132487614603289),(1825,3837359656632313913361),(1829,4685936917165052977193),(1830,463901001746030614),(1847,3246811620502199779345),(1848,3579064689608527888401),(1849,572024230804963375),(1852,486445941139087396),(1854,15771918490),(1859,38387195193896963911598121),(1862,138004414431395),(1864,6641512467009475428400),(1867,69825498636350),(1875,1098984424098570404),(1876,125907034874025),(1881,21103746035596512866925192324785225734),(1889,436900846807425041),(1891,12886376601),(1900,100067638255670),(1901,105563384447028),(1902,105563384447005),(1903,12886155328),(1909,100065826226228),(1910,92369244815400),(1911,572010485164728352),(1920,222855202038946936513196244996),(1921,572022030372397118),(1923,8560081976655387877385),(1932,7181475932),(1933,328789163828871193),(1939,531481937547378695),(1944,3800358068347996520473),(1951,54168251868404479359304285120224337928),(1959,468422745127460871),(1963,16846201029),(1979,75566940623005555088785586),(1988,119860458971290),(1993,869295345543512104),(1995,463924643527991334),(1997,8449437547608025669768),(2004,490932494578032665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2465117 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c20e8b2f0565 0x1fa419340618066 0x1d4361806107f6 0xc417a406187c2) (w 0xc603a853d0306 0x1de41d089b313fd 0x40c4d983fc8237 0x1b0c3f489ee8243)) (q (w 0xa0403a8127876e 0xc20a6c0670277 0x8ac3bc82a10586 0x57603a810307fa) (w 0x16457d810906a9 0x1df403a81e11996 0x60e01986a7001a 0x10da0c8c4451116))) (q (q (w 0x6840c8801d0f62 0x40c0778cbd1902 0x16f42e1802b00ea 0x534033841d02ba) (w 0x27144d681828323 0x6cc08880e48367 0x107465e8c810342 0x6442be802b00ce)) (q (w 0xcb2072c1910a6a 0x17344c186230a8e 0xf9c4a88b510486 0x67c115843f1122) (w 0x3bc23d8afb122e 0x1a9c006877d0206 0x1b0c3bc80670066 0x25f43fe87e900ea)))) (q (q (q (w 0xa04015814d01ca 0x3a3432440e580ce 0xfa40ff84dd02d6 0xa0431f82a10586) (w 0x22441b0877900ce 0x53603a86c30456 0x12ec37c818902b9 0xcc1de80710d66)) (q (w 0x5ae47d80670502 0x1b0c0b5814d13fd 0x18447888f300ea 0x1d443640e581ca) (w 0x11ec0cf83fb0fd2 0xdf4478896700ce 0x10fa030c06101ca 0x17436187e90216))) (q (q (w 0x39603a800d011a 0x19041e28aed021d 0x1b1c05280a30582 0x4ec03a858907f6) (w 0x28e03380e500c2 0x1a5437c8071122d 0x6c5b5873b07d2 0x1fa406885110b7a)) (q (w 0xdf42c481030d86 0x28c033807501de 0x10da030c0e500c2 0x10da051c7690a4e) (w 0x29625a84b7021e 0x764006810b10d9 0x3463f4807500c2 0x199c177820115dd))))) (q (q (q (q (w 0x34400d822d058e 0x259c36187e909d2 0x3ec0ec81f307c2 0xcc03a80610b16) (w 0x19c403040d180ce 0x1cec249801e8217 0x13a40ea85110036 0x7cc1f086c30fd2)) (q (w 0x19c006810b01a2 0x1842c580fb03b2 0x2604436401b80ea 0x6e00d80e480c3) (w 0x3b72068c3b90679 0x36c4b040e587b6 0x42e1ed828c81b7 0x1d4090c7790241))) (q (q (w 0x6c14083b90216 0x40c462413b80ce 0x26cc077813b005a 0x42c3bc80750772) (w 0x4ee033801b0502 0x53600d815d0215 0x576333810f18f5 0xfa417a83450109)) (q (w 0x57431586510db6 0x294161853d08ae 0x40c3bc80330542 0x1d4090837701ce) (w 0x39e37f8e36814b 0x53409d86a70149 0x19c00d80330216 0x252406e8192814b)))) (q (q (q (w 0x170c0168c610f62 0x4ec1ae80a50b7a 0x39400d80750216 0x176c4d240a58036) (w 0x116c4098459101a 0x2ca42b886fb04ae 0x1a9c006862b0986 0xcca072c0590066)) (q (w 0x1d406881030162 0x322c072810b0902 0x265c2c4899100b2 0xa042b388bf0afa) (w 0x6c052858b0e92 0x55c052c3db00ce 0x1d5c16c85ec8163 0x6c058896101c2))) (q (q (w 0x2642072c0a500ea 0x1d240728589007e 0x19c00d80b112c2 0x43a01fc01b1dbe) (w 0xb641e940e58f62 0x3960ab808d01ca 0x1d5c01882011e35 0xb6405182c3084a)) (q (w 0x283c03a83d308f6 0xf543a4808d01ca 0x1d40ab8067007e 0xf4a018c01b014a) (w 0x10940b440a3832e 0x1c441c1813706b6 0xfb40888b2b1932 0x259c02c80a312be)))))) (q (q (q (q (q (w 0xeec4b1896d00aa 0x159c2be85890162 0x6c3a483d50062 0xfc14080a50f42) (w 0x19c00680330d4e 0x27c200dc0a5019a 0xb8c3a340318df2 0x1566d7896c807f)) (q (w 0x45a033c5d109f5 0x259a051c25506b2 0xd6495896d006a 0x212442280670b49) (w 0x2f8c78c83e50dc6 0x6c3be80750066 0x2f22033c00d0f42 0x23e2052c5c9020a))) (q (q (w 0x83a058c0ff01da 0x1bc2072c075019a 0x59c179410b8396 0x1d1c4c080a90582) (w 0x1942087c1c1039e 0x45e0198871169e 0x26ac09a81b500bd 0x45c02fc1090266)) (q (w 0x45e00d8579001a 0x16cc2db87b904dd 0x2e2c48380fd1c42 0x107410a8dcd007a) (w 0xcc00d86a70af2 0x259a07ec00d01ca 0xb640c187b30496 0xf4c6348c8112da)))) (q (q (q (w 0x16c2bc807502ae 0x3f4006801b034a 0x232a090c41d01ca 0x19c10385b30b6e) (w 0x319459c81f50df6 0x97434e81590082 0x15e420e805b0242 0x394019801b0d4e)) (q (w 0x2e2c07e800d0efa 0x82c08b4041883a 0x4cc50489aa81fb 0x4ac2ac81090aa2) (w 0x1d45f18f190dc6 0x352c3d085790efa 0xcc006801b06a6 0x1ee407e8e78822f))) (q (q (w 0x69408b85b30b6e 0x34019801b1a96 0xfcc4d540fd86a6 0x340038109049e) (w 0x1b8c09541178036 0x1e8403a8be31e32 0x486019800d0036 0x1df407e81170cda)) (q (w 0xd4c6a581a500b6 0x3f6019800d0036 0x345f1864d14f5 0x17c78041178066) (w 0x29ec10586470ea6 0x16c3d085790efa 0x6c1a98d4b034a 0x16cc01986a5001a))))) (q (q (q (q (w 0x17e00d80fd022e 0x14842bb82610c6d 0x48437181091672 0x352c0d28be31e32) (w 0x18ac3a9857904ca 0x1e84019877d0036 0x136a07ec353001a 0x9842ff86370df6)) (q (w 0x42459c81330aee 0x1ee4567820b1e02 0x1d4c07e85b30b6e 0x352c02f862b04ca) (w 0xcc02d81a506a6 0x6c3d085790efa 0xf45c5805f801a 0x19a07ec0e5083a))) (q (q (w 0x117a084c01b0af2 0x18b467c8653004e 0x211c424885f0b4a 0x1bf471b40278066) (w 0x11f472184ef0d06 0x211401388670b4a 0x1d41f288471092 0x6c0d2805b0efa)) (q (w 0x8c09c4117801a 0x16dc3dc81168257 0x45e00d81090b66 0x1c0f288150ea5) (w 0x1d422f8657043e 0x1e006877d0066 0x340da85ff0405 0x4ac32b41358036)))) (q (q (q (w 0x18b40038135004a 0x213442f88290b4a 0xf944238849108a 0x16c3d0857900ea) (w 0x4242d985b7001a 0xcc08b86a50036 0x4ae2918132800f 0x55c099822312cd)) (q (w 0x1c36e8deb0bfe 0x16cc2db81170d4a 0x1e842bc877d0212 0x3f4006801b0066) (w 0x1e20e80e50082 0xcdc5298023026d 0x16c2bc8479004a 0xcc34c800d0036))) (q (q (w 0xd641ad87f71bbe 0x219c09a812b0ea6 0x1df4255855110be 0x18ac00687a10af2) (w 0x6c2db85b30066 0xf9441588488047 0x139433b81e9043e 0x1b7437d8163159e)) (q (w 0x343d0877d00ea 0x42601986990c56 0x1c084802300cd 0x10407e8579083a) (w 0x22da003c01b01ca 0x1c613410982ae 0x1e02080fd0212 0xe9c1fd81490611))))))) (q (q (q (q (q (q (w 0x394097892b0083 0x3f600380751f26 0x42600d85790419 0x17342ea89b11275) (w 0x225208bc01b001a 0x86010812b81da 0x201c142808b11b5 0x2ba2045c86110be)) (q (w 0xa1442a8db901b2 0x117c32b80eb09ea 0x18b445c80210116 0x2d447398deb0df2) (w 0x24d43dc81171c26 0xdec20e86970d4a 0x16cc3d085790efa 0x3400d80e50b6e))) (q (q (w 0x45c49a40218066 0x3ac06c8db88117 0x123c73c81330c96 0x17fc08b847d126a) (w 0x1ee42bc85d50bfa 0x219c006801b0066 0x1e843be84ab1bd6 0x3400d85b70b66)) (q (w 0x17fc03f8f0081b3 0x6c2bc800d0baa 0x21540da89da80ff 0x13d403f8b511ce6) (w 0x194c105821d01d6 0x843dc80d90c5a 0xdec20e85b30212 0x1e842bc877d000e)))) (q (q (q (w 0x3400d80e501fa 0x22c31a40218066 0x352a045c01b001a 0xb0c44a40d988d6) (w 0x20617b82ef0102 0x34c04083571611 0x22c35280d90242 0x1b6c37186c30212)) (q (w 0x107401087bb1e32 0x1df4019800700ea 0x39407e87a10af2 0x22ba010c00d0036) (w 0x4bc03a80210082 0x16b2010c0e5000e 0x136c5a88e730df6 0x82c07584f500fe))) (q (q (w 0x16dc3dc8acf09ca 0x3c9c3d085790b66 0x6c315877d0d32 0x209a03fc033001a) (w 0xe31580031c6a 0x39403a812f0081 0xdcc100808081b3 0xc0908c1501a6)) (q (w 0x20d443384fb0baa 0x15e43d184ab0aa2 0x1b6c78c80750d86 0x107403f87bb0dc6) (w 0x1df434c8f270f42 0x3400d80e50c56 0x15a414540038066 0x2de406c80030ba2))))) (q (q (q (q (w 0x18ac34c8f2700fe 0x107401980fd0042 0x15e43be800706f6 0x343d080e50036) (w 0x40268ce48007 0x25b44d889668003 0x17f423e867d0043 0x3400d85cd0baa)) (q (w 0x1e8425588671bd6 0x16dc2d9800d0efa 0x11ec010407f8036 0x6c2e685d50bfe) (w 0x2ecc1fb4081801a 0x210c013884f00b2 0x1a9c2bc807507ca 0x39cc013c0330036))) (q (q (w 0x1fc36e808116a2 0x6c3d085b30b6e 0x1fe006877d0066 0x18044338f3f02bd) (w 0x174401084ab00b2 0x15e403a85cd0baa 0x34019801b0d4e 0x15a462f40d9916e)) (q (w 0x1b8c06c84db1ce6 0x1fc3dd8f1916f2 0xcc00d87a10af2 0x1fe45b800d0efa) (w 0x294c12d8ac7186d 0x259c22f86790a2a 0x1df435385791a82 0x25b42e680330c56)))) (q (q (q (w 0x11ec006801b0baa 0x206c42d88330002 0x15e42d285a7095e 0x3400d85d90baa) (w 0x38dc17f80268003 0x1e8436e86fb02c6 0xcc315800d0efa 0x9e00d85b70b66)) (q (w 0x17fc4b6879b0001 0xdec00d800d0baa 0x332c5d982528003 0x1a9c2bc8075009a) (w 0x1942026c0330036 0xcc31586a70f72 0x18dc76180bc81b3 0x36425280591766))) (q (q (w 0x2d44739804d00f2 0x9c2d388090002 0x1fc3d085b30b6e 0x1df445b841d06f6) (w 0x39400d8579001a 0x22dc033807502ae 0x39400d8579083a 0x1ee420d400182ae)) (q (w 0x3192013c0330d4e 0xa2c31b8ccb05f2 0x2de471081210dc6 0xec01387bb1e32) (w 0x1a9c00082151b9a 0x1c1bd841d0006 0x6c2bc877d0066 0x600687a101ca)))))) (q (q (q (q (q (w 0x15e45bc8f19181d 0x6c3d087bb0dc6 0xe019800d0efa 0x258a003c15707a5) (w 0x1d4c1a9802782ae 0x343be844d0896 0x343d0800112f2 0x1a9c10a88d68077)) (q (w 0x1446189391262 0x12b425384470012 0xec0ab89630066 0x224020404d8002) (w 0x294a01dc0750076 0x13401d8931042a 0x111c019815712c6 0x55c01040018002))) (q (q (w 0x1be411f8e130b9a 0x1df400d807512e6 0x1ac495403b801a 0x1d401d8041925e) (w 0x136000812f0db6 0xf5401e805f12ed 0x13c441897680bf 0x12ac433847d1c86)) (q (w 0x8fc26d838b1e9e 0x1cfc37c84fd1c6e 0x1d419f86b512e6 0x1e8400d877d0af2) (w 0x10401986a5001a 0x1b74371805f009a 0x1b6c00080750066 0x3343a44041825e)))) (q (q (q (w 0x6c2e28041009b 0x36a020c001001a 0x13e000805f02ae 0x3400d80d717c5) (w 0x13e000804f0e92 0x3c0c67d40418082 0x257c1f68e910356 0x1e8409783d502ae)) (q (w 0x343be801b022a 0x401986e30dba 0x82033c001009a 0x16c68c85cd1bc6) (w 0x3400d815712be 0x1ac06b874880d7 0x4540338be307aa 0x43d0801b0082))) (q (q (w 0x41394041801a 0x3a440dc832880cf 0x257c1f68023034a 0x3c9c0338e0702ae) (w 0x1d4097857900be 0x343d0801b0efa 0x1b7402086990c56 0x402680330002)) (q (w 0x16c41786e68047 0x3c9c1ea815712be 0x343be862b0036 0x350202fc0330d32) (w 0x31bc7258c6b0756 0x1d0400d803307da 0x1d24775806b801a 0x45479383d500be))))) (q (q (q (q (w 0x1df436e86e30046 0x1a643158001001a 0x13c011c0330082 0x1a7437d806a809f) (w 0x1d2407d8f2712be 0x2f8c02f83d50b6e 0x1a64011804f022a 0x401980410c56)) (q (w 0x8e00d800d0efa 0xe24020c1070aed 0x1be471b838b1106 0x1d449589730076) (w 0x1b8c36e86db0b8a 0xcc3be8ca10002 0x3465381b70af2 0xee0ab801b00ce))) (q (q (w 0x13e77680fb00c5 0x19c011837b0076 0xfbc1918d568077 0x1ee430285d10006) (w 0x6c2bc81b71942 0x16045be4003801a 0x2c744b685cd0a4a 0x343d0801b154a)) (q (w 0x6c777800c80bf 0x259c2ba809480c7 0x25b42c08aa30246 0x1ee402f842100c6) (w 0xc3a480fb116e 0x6c3be86af0076 0x1b7400687a10046 0x19c00080330dc6)))) (q (q (q (w 0x24ac4ee89668077 0x182c27e8c7302ae 0x3c9c70387b90c0a 0x1d46538579036e) (w 0x1e8400d85c50efa 0x19c36e86db001a 0xcc01d86990c56 0x8c1bd804f0002)) (q (w 0xc026403b80ce 0xe00080670076 0xee1ea80010229 0x173401040038006) (w 0x1e8400d8aa5163a 0x268c021404d801a 0x13e033807506de 0xe2404085d3056d))) (q (q (w 0x13410b83f107de 0x2f8c2db85b303ba 0x1a9c0db85791942 0x3465380330036) (w 0x329c00d81b71baa 0x19c001804f02ae 0x218c23c404d819a 0x1bec42d8195047e)) (q (w 0x6c2bc84a5004a 0xca2012c033001a 0x14943cd85650082 0x2c7414c85cd0bb2) (w 0x6c03a8aa51d22 0x1060068ca70f42 0x1e6c2b2848b186d 0x1f0c14c81950a4a)))))))) (q (q (q (q (q (q (q (w 0x6c2bc85cd0baa 0x121c0598033001a 0x1bec2818882809f 0x10402784db0c12) (w 0x381c3be8f2702ae 0x9424380b30f42 0x1a64272862b0ca2 0x2f8c2d985b70066)) (q (w 0x6c0db80030af2 0x340118067194e 0x946f1804d0002 0x16cc2db84e50ca2) (w 0x3465381b717c6 0x18ac03380030036 0x334019804d0d32 0xf5401340038076))) (q (q (w 0x60008003131a 0x22c2e6808f0041 0x1b746508d7b0ada 0x15e43058be30996) (w 0x1df40198075035a 0x6c2dc800d0f42 0x35f44ff40038002 0x24b2010c8ed11e2)) (q (w 0x5dc011c95f011e 0x13fc36e8ca11af6 0x15e4001860b17c6 0xcc03a8021035a) (w 0x6c2dc800d0f42 0x1d403b40038002 0x86019801b0002 0x3418587b30495)))) (q (q (q (w 0x14424840258036 0x28c23e88cb1026 0x1e8c255881d10ce 0x15d45bc86330ba2) (w 0x23e4069802511f6 0x1b0c1f481031202 0x23cc47888a700b6 0x1b6c36e86e30042)) (q (w 0x1d400186a717c6 0x343d0877d0066 0xe000801b0b72 0x6c00081ad02f1) (w 0x182c51285b502ee 0x16e43d081ad0af2 0x18ac00d8f270002 0xcc34c800d0efa))) (q (q (w 0x23b404788f0804f 0x8e03a8023004e 0xee36183e913fd 0x1b8c011802111e2) (w 0xc5f186db0dba 0x16e4006803300ea 0x2642001c0010036 0x9c6bd802502ee)) (q (w 0x2f8c4cb84cb0dba 0x6b42bc805b0c16 0x22fc3a4896112ee 0x43d085b90006) (w 0xe00d800d0066 0x9a415383cb0431 0x1b6c4b6836507f6 0xe9c5f1856d055a))))) (q (q (q (q (w 0x1d47c9892b0b72 0x3400d8001035a 0x23c2011c0030042 0x1d400180230236) (w 0x842fc892e8047 0x8c4b0874900ea 0xf8400040038006 0xd2001c0030043)) (q (w 0x1a6400d800d015a 0x252011c0330d4a 0x268c36088b5023a 0x343be8075027e) (w 0x9e2c088b70036 0x18d432d8d411601 0x6c006877d12ce 0xd6019862b116e))) (q (q (w 0x140c639868301cd 0x16d4512860b0aa2 0x2f8c371877d1e32 0x400d85b9001a) (w 0x1bfc31b40418066 0x7b41f38f031c6e 0xd4020819f0362 0x25b449588b7004e)) (q (w 0x3ec0aa8f1900b6 0x1b8c3d0877d001e 0x6c2dc800d17c6 0x257c01180330002) (w 0x882011c00301f6 0x6c006877d01aa 0x1a0c12c8382804f 0x154423a8b3f00ca)))) (q (q (q (w 0x17342e8855b0f46 0x41c01389670c66 0x14942c086c1012a 0xa044af805b12da) (w 0x1df45bc8f190d4e 0x345f186e30f42 0xcc000801b0b72 0x1df46a08634806b)) (q (w 0x1ba026c01b001a 0x10435981b10abe 0x1a7437f804d090e 0x257c01a86c318de) (w 0x1b6c37180fb116e 0xa045f18f1916f2 0x1e843be80330046 0x400d85b9001a))) (q (q (w 0xa92011c0750006 0x3c4958db1044a 0x1d407d86c312ce 0x181c05d80b4806b) (w 0x21ac1fa84f10362 0x350423c86ff1c96 0x9c637869d04ba 0x1a9c5f186dd0dc6)) (q (w 0x22dc4af80350502 0x15ac07d896712da 0xcc2dc80230aea 0xc00d800d0002) (w 0x8e01080031db6 0x48c0748a8d1629 0x1d409840278752 0x3ec29f8054806b)))))) (q (q (q (q (q (w 0x1b7437186348083 0x15ac2ea88dd17c6 0x16e401a804112da 0x343be80010f42) (w 0x22dc01983a90036 0xc011802101f6 0x3ec01089608047 0x2001c0230006)) (q (w 0x3a9c498400187b6 0x124446b80590402 0x230c22480330d4a 0x129c2238009000a) (w 0x6c2bc898d095a 0x1600080030ef2 0x56449883ad1059 0x1de400289a1004a))) (q (q (w 0x26b44c6877d00ea 0xcc000800300b6 0x3242002c00d0036 0x1df4002896306a6) (w 0x4001800d12f2 0x260108962800b 0xc00288f701f6 0x26cc22240058002)) (q (w 0xe843bc80ef0206 0x1d44c680050012 0x1914000c0010006 0x92c08282ea8007) (w 0x8e44b640058002 0x1402d8adb1276 0xe0423480f70f2e 0x1224024813d0eea)))) (q (q (q (w 0x267449540058002 0x2600082870052 0x306c3b987b318c5 0x1dd45708ea90b7e) (w 0x1494360800d8002 0x16c1b7815712da 0x42448049027a 0x18840ab80368037)) (q (w 0x86000808d0afa 0x234011c11912cd 0x6a457140258fd2 0x940c3893b0222) (w 0x1fa402e80210902 0x124002802b0036 0x16613864f0002 0x1600283e30011))) (q (q (w 0x318c3d98553000d 0x25b429286c1097e 0x12409e877500b6 0x278a00dc0010912) (w 0x17ec13b84810b1e 0x1a142d5809b069a 0x1504149866b0d16 0x12409e85390a96)) (q (w 0x8a010c0010912 0x6c04687e903be 0x6e140895f0042 0x2dc63186c11419) (w 0xa1c333896d13aa 0x4f43ba83e300b6 0x8e00084890092 0xa1c361830d0e6d))))) (q (q (q (q (w 0x9600087e90092 0xa04010802307c6 0xefa00dc01b12be 0x267400040238b9a) (w 0x6c014c15707c6 0xa406d4005800a 0xb5c1524005800a 0x16fc61887b31eae)) (q (w 0x1dd402d896d01f2 0x9400dc0010912 0x25ac000402592be 0xd645e82a48067) (w 0x318a01bc0010f2e 0x82020c5370a66 0x332010c0250066 0x22d2010c02107c6))) (q (q (w 0x3a41ed841705b2 0x6c2c5802d01f2 0x1a2a00dc00112c2 0x152c15e813d0606) (w 0x12243ba8049050e 0xdc01980010a72 0xe4407a40258f96 0x843e5801b004a)) (q (w 0xa400288f112be 0x12441288da8800b 0x164355845703ea 0xaf44b38a070402) (w 0x12243ba8289050e 0x4024819b11e2 0x2b6c13e83748037 0x1abc3ba84690f2e)))) (q (q (q (w 0x40248489027a 0x243413e8c628043 0x259c355841f04a2 0x1abc3ba801b0042) (w 0x122409e88f11256 0x8649c80010092 0x962c98537046d 0x136c37c80490d09)) (q (w 0x17543d084890902 0x8ba016c00112da 0x1abc1bd802d0d5a 0x4013812f1272) (w 0x4f400f81be805b 0x22d400084890092 0x9c01680e901f2 0x4f4020859c803f))) (q (q (w 0x101c00084890092 0x143578021003e 0x1abc00d8008803f 0xd415e40098f96) (w 0x7c00480010eea 0x1600f87cb000a 0x2004c7750001 0x11a4000401b8d7a)) (q (w 0x863bb8000803f 0x2013c6bb0001 0x18e4000402d850e 0xd631d80008067) (w 0x201bc6610001 0x197c000404d8cca 0x14632e8000809f 0x202ac4710001))))))) (q (q (q (q (q (q (w 0x1bbc000405b88de 0x18e001846080bf 0x2032c46d0001 0x8a400040678d72) (w 0x1be331800080d7 0x203ac0031491 0x2b8400040778bbe 0x1fe232800080f3)) (q (w 0x2040cab70001 0x2a04000408b9c0a 0x25644b8000811f 0x2051c2c50001) (w 0xbac00040ad9bfe 0x2ee2398000816b 0x205ec9290001 0x252c00040d39836))) (q (q (w 0x35e312800081ab 0x206cc94d0001 0x8ec00040db999a 0x39e217800081cb) (w 0x2074cf9b0001 0x12400040eb85ae 0x3d621a80008093 0x207bc4890001)) (q (w 0x261400040f99b0a 0x42656d800081fb 0x208bc5090001 0xc19a411b82c2) (w 0x4764f180008007 0x2090c1250001 0x1f3c00041238aa6 0x4be45e8000824b)))) (q (q (q (w 0x2098c9470001 0x5f4000413391ca 0x4ee1c98000826b 0x209fc2350001) (w 0x44c00041498482 0x53652080008227 0x20aac2bd0001 0x282c00041599d52)) (q (w 0x5600a800082bb 0x205bc0b70001 0x4f4000415f8702 0x5863518000827b) (w 0x68a000cd650001 0x120b1c10301de 0xf8407640058052 0x3dc0168051180a))) (q (q (w 0x240aa812f0092 0x1ecc0914029800a 0x3de0a9800a8093 0x1601483df0009) (w 0x70a014c5750201 0x21ca080c59307c2 0x11244d0802b0d56 0xd340fd4155888e)) (q (w 0x26604c87e90a2e 0x73c0e089810421 0x2a0b3c1530596 0x2e04380a9029e) (w 0x1fa4030809910d9 0x1b0c016873e810f 0xfa04cc7e90a22 0x8f201fc3411302))))) (q (q (q (q (w 0x53e02e80a98fd2 0x260403e86f50bdd 0xfe434803f0872 0x1960328149006d) (w 0x14402686971909 0x3ddc0828166809b 0xdc3b087670ede 0x4fc047813301b2)) (q (w 0xde00d801f0012 0xdc1ef8121000d 0x1461ef8006806f 0x2b7206cc5790161) (w 0x38bc22a826d0ec2 0x4fc04582af011e 0xe9c090801b0676 0xd041a8849c8117))) (q (q (w 0x147c08f839b0662 0x23e4af804712da 0x2d408280eb000d 0x23c4495825d011e) (w 0x1400f800912be 0x1c4182849e811f 0x8146cc8a1d18d2 0x29ec22288950426)) (q (w 0x3fc04180ed06a6 0x20e05880050efe 0x3ae01a812f01f1 0xdc1db808f0106) (w 0x175c18288028107 0x4441df8e71071e 0x24ac4b6825d00e2 0x144af88b711e2)))) (q (q (q (w 0x73408fc3df011f 0x4140b68f888243 0x14409080b50b92 0x20e01b841d0106) (w 0x35b4052816d1cf9 0x159c2bc89fb01b2 0x20e00f80090106 0xd940bd851f1eed)) (q (w 0x1d2c74b40a58a52 0x2d6002877f052e 0x22b43cd857f0435 0x2943d084f5016a) (w 0x12f422886a118d2 0x320419284b3112a 0x107407f80ed041e 0x1dfc06c837b0012))) (q (q (w 0x318a028c051000a 0xfec17e82cd00fe 0x3aa03fc0350012 0x20c028807f07be) (w 0xfe201bc157006e 0x214414a89030df6 0x1fcc3fb8053036a 0x2ce41768181093e)) (q (w 0x9740388b991c9a 0x1dfc35089070122 0x1d1c0f34051800a 0x73c0e081f71302) (w 0x9ec0fc8b9680a7 0x14c4c081af02ce 0x14e00281cf021e 0x147c00bc433002d)))))) (q (q (q (q (q (w 0x1fe0c685410802 0xb4033806501f9 0xb745f140658296 0x1fa041c0050d42) (w 0x1fe0648541061e 0xdc0798065006d 0x44c260853c806f 0x2400f8589011a)) (q (w 0x236033809880cb 0x20201bc03702bd 0x6b40168d3f0ec2 0x1494478819b00ea) (w 0x16e41f083e30afe 0x1142040c03700eb 0x126c09d86db01b6 0x14ac02583e317c6))) (q (q (w 0x182c27e8d3f0272 0x842dc81ad0af2 0x15fc2928103003e 0xd0c07c409181de) (w 0x3bc000809113fe 0x20604080370206 0xf24022858d0031 0x147c14181d10762)) (q (w 0x66295835f0802 0x13f40888a370621 0xf84707896d12be 0x1704002801f035a) (w 0xf8c045404593f6 0x6c01b8081008a 0x27ec023808e8037 0x150431e404587c2)))) (q (q (q (w 0x25b42e685d50a3e 0x1704045c3e11af6 0x6c20e89fb008a 0x58200dc081006e) (w 0x6e00d803707c6 0x1b6c022c12f01b5 0xf843dd82a507c6 0x20600485b90f42)) (q (w 0x24152851f0245 0x7c040852b07c2 0x32200fc0fb0a4a 0x7c01b40818766) (w 0xf84023401f8036 0x6c00f8081011f 0x20601b851b006e 0x7cc04783e3038d))) (q (q (w 0x20601b801f0102 0x2f1c51285d50315 0x15ac1b286f1033e 0x2041f083e312da) (w 0x7e00f801b006e 0x7a040c3af0261 0x23200dc01b01f6 0x6e00d803707c6)) (q (w 0x7e57f84331461 0xde09683a7018d 0x1f434880730561 0x4fc17b805505de) (w 0xd2400d802d01ae 0x5441e6408d800a 0x1ac60286eb0b7e 0x10b403d408f80f2))))) (q (q (q (q (w 0x54c24e83c9017e 0x7dc3af853b01ee 0x4f4006806f023a 0xd4035836b04ce) (w 0x11c2928009000e 0x3600280030692 0x4243d8808f019d 0x318c36d803302ba)) (q (w 0x16c42e4810517c6 0x1cf2019c0030012 0x120c00580f70186 0x4f40ae811d03ee) (w 0x1c01a806b04ce 0x234006803301fe 0xd24001801b0012 0x574104400b800a))) (q (q (w 0xb409f873905de 0x2c70783e309fa 0x6c014800911e2 0x2e00283490006) (w 0xbdc03b80690109 0xf8c36d813f0266 0x45c06685b917c6 0xc1a4800b0766)) (q (w 0x9c1ef808c8007 0x2e00183e10006 0x94415783df027d 0x2e2c0f683e714ea) (w 0x9c0e583b3083a 0x2e00580030692 0xe00583e10005 0x14c27580e30871)))) (q (q (q (w 0x1bfc20f8f310d86 0x1c412e81a50df2 0x24ac4af896711e2 0x6c400841d116e) (w 0xf04635400b800a 0x24d437f86fb0ce6 0x29d45a880ab17c6 0x26042d88b991c6e)) (q (w 0x43c21c803f07ce 0x1400d88010f0a 0x1b0c00d8c1f005a 0xf420e8b8b07be) (w 0x143c28a2f1922 0x3aca005c3b70016 0x1c47078d7b0dfe 0x24ac4af896711e2))) (q (q (w 0xf840028963116e 0xc005801b183e 0xa92005c0cd0007 0x2f8c1f186db016e) (w 0xc00583e10b72 0x1e43b782a68007 0x25b412688b501ca 0x6c059896711ba)) (q (w 0xe9c1a480f50f0a 0x2b42005c005004e 0x57402a80730906 0x4fc06b8077005a) (w 0xfac1ef80050012 0x2c1d380270692 0x2e001801b0112 0x13a006c0b7000d))))))))) (q (q (q (q (q (q (q (w 0x29a014c035025e 0x173409b85250f36 0x2cc6bd81ad0116 0x32019c0050036) (w 0x23c40cd8033005a 0xce7d48be2801b 0x31a423d84f5102d 0x16dc2d987a10f0a)) (q (w 0x107c12d8033000a 0x24ac4008059001a 0x22dc4b388f10336 0x36002801b12c6) (w 0xd605b80ff0255 0x1341b283fb190d 0x113c0008afb00b2 0x2410780ed1116))) (q (q (w 0xf600d80ff0f36 0xb401e802d016d 0x2dc004809e807b 0x6c2c8802d01fe) (w 0x216463480b4807f 0x1b1c3ce8c8d0026 0x10743d08b7907f6 0x16c4002837b0f0a)) (q (w 0x4e05881050b92 0x41400980a30039 0xd401e803f0b92 0x200460f802d0d86) (w 0x14001800b0036 0x2c001800d07c2 0x2c001800d07be 0x259c46e896c8017)))) (q (q (q (w 0xf84085400d800a 0xea40598dc7001a 0x32009c0050036 0xea40598dc707be) (w 0x2c00980050036 0x1d3425440038006 0x24aa005c00509ee 0x232009c4fd002a)) (q (w 0xc14f83b7004e 0x4340168012806b 0x23c44af8e0f0a82 0x307c001803507c2) (w 0x2d8c2d040138036 0x67c0fb857b0e76 0x150401686c3087e 0x101c00d8c1f006b))) (q (q (w 0xa0a01ec0030026 0x23c42a08d7b0b9a 0x4c29483e1007f 0x6c01e8003183e) (w 0x47c295815a8027 0x10742a0818f076e 0x4c00d8c1f0006 0x56a01ec01307c6)) (q (w 0x147c0c68365002e 0x4c2a08529080e 0xfa00bc003007a 0xf4294801707ba) (w 0xc00d8c1f0026 0x15d420080348027 0xc6a00bc01b12ce 0xd2422088390ac6))))) (q (q (q (q (w 0x150400d83b3004e 0x152403f4035800a 0x257c00b80351256 0xf7c16440178396) (w 0x3c4994017802e 0xf8c2a0895f038e 0xf8400b4035802e 0x5e0018013006a)) (q (w 0xea4044854100d9 0x4c00b8005080e 0x278404640038006 0x145c01382470126) (w 0x1342009c7e901ce 0x1e8426d80178b9a 0xc6c004815c806b 0x292c37c8034807b))) (q (q (w 0x6c059802d026a 0xd6002892b004e 0xd243f48583064d 0x25b4495803507c6) (w 0xfec05440358006 0x1fa402e8013064e 0x21201fc6c30006 0xc6413f82f10022)) (q (w 0x1dc15883a70d22 0x13f428b84950096 0x4fc39b814d08ae 0x1fa401380d701ce) (w 0x4600286c3005a 0xd401fc3e1007d 0x1840d381d6809b 0x1fa43bf85850f42)))) (q (q (q (w 0x1102029c00503b2 0x2241d98737007a 0x14c49d8027027e 0xb4361804d03b2) (w 0xf600280030fd2 0xd601e83df0069 0x24ac34f80110025 0xfc002801b12ce)) (q (w 0x6c01a853f0fa6 0x1f0c0de40118006 0x257c23b8d91033a 0x1f4c3bf896711e2) (w 0xf7c002801b0a7e 0xd40e28003173a 0x162c04340118022 0x15a009c1d90a7e))) (q (q (w 0xd243d08ce707ce 0x3e002892b001e 0x4400783df0025 0x25a007c003006a) (w 0x5c3e440118006 0x6c3d0877f0166 0x5e00280138f36 0x67c00f820103dd)) (q (w 0xb43f4886d06ca 0x1e6c00b83e713de 0x3c14086c30022 0x23c40cd801b12ce) (w 0x257a008c0030fd2 0x4e002825d0026 0x41c0948e6f09cd 0x10741b28855073e)))))) (q (q (q (q (q (w 0x2ecc1f3879b0fd2 0x97412d895f0026 0x164008841f04a2 0x259c4b6819b11e2) (w 0x1a84001801b116e 0x49a008c005001e 0x4e00782810006 0xc200bc15511ed)) (q (w 0x27843e380318a2e 0xb43f483e7080a 0x1fa43618379006b 0xf600287a10efe) (w 0xf2026cba90861 0xf7c00980110006 0x1be40de40118022 0x6c01686c30e76))) (q (q (w 0x462009c0050fd2 0x4c01985b10fd2 0x23c4001867d09fa 0x1f4c007896708ee) (w 0x1400d80110a7e 0x19f427e801307c6 0xc4b388f108ee 0x4429f87d3001e)) (q (w 0xc9a008c0050036 0x4e3f486c3006a 0x1e843bf8003029e 0xf84002800f0502) (w 0x4600883df0022 0xc61ff803100e1 0x594193895f1302 0x143f4802d0d86)))) (q (q (q (w 0x28bc5b78b8a8067 0x1fa43618013064e 0x1dfc0198005083a 0x182009c0050f42) (w 0x1fa44af886d0062 0x5d2018c005005a 0x1dfc3618031006a 0xc600287a103b2)) (q (w 0xf9c28b8b251c6d 0x1fa43bf886d00c2 0xc2019c0050d86 0x20a009c01307c2) (w 0x16140d386210b62 0x1fa43d081d90efe 0xc6002895f04ba 0x25b4743874f1f2d))) (q (q (w 0x259c4af825d0062 0x1fa417280050036 0xc00983df0026 0xa0a007c011001e) (w 0x462c9834b0a56 0x6746b383e702fd 0x25b423b81111b22 0x10401b895f0022)) (q (w 0x1a7c0138349029a 0x259c495819b11e2 0x3c2c9877f0036 0xfc008c0050006) (w 0x1cf429880a08027 0x6c3468517002a 0x1f4a00ac3490b26 0xc600280b30946))))) (q (q (q (q (w 0x4600883df0025 0x104286805f0e75 0x3cc44b68597063e 0x257c12e8e390a92) (w 0x4e002896711e2 0xedc00983df0201 0x3c00882810b26 0x32c2009c01b0006)) (q (w 0xd61a580c10ed2 0x318c57f85cd051d 0x1be42b1857b0016 0x11dc33e84fd0e76) (w 0x6bc361803512da 0x259c02c85930166 0x51a01bc0050036 0x2ba01ec4070b26))) (q (q (w 0x2c37c873b0a62 0x101c2c9803d0b9a 0x18a005c01b12ce 0x221c664845d10c2) (w 0x13f4263800b063e 0x11dc64585710cfa 0x16401b803512da 0x2cc45b896711e2)) (q (w 0x4435080170b26 0x14a4203801b0062 0x3c0018013004a 0x1b0c193400b800a) (w 0xc203859307be 0xf84005800f0026 0x540e9400b8016 0x76414080270692)))) (q (q (q (w 0x1d3443c85a08023 0xcdc1c28f9707ce 0x1dfc23b856f0282 0x1682009c0050d3e) (w 0x25b41a5858509ae 0x24ac12e85490026 0x6c4b385930022 0x109a008c00512be)) (q (w 0x3c00883df07c2 0x2c1d180030016 0x55c001c003001e 0x6c0ac89348017) (w 0x2dc445400f8006 0xf8c077802d0206 0x4600d800b0006 0x1a4401780ad1129))) (q (q (w 0x49417782f706c6 0x4ec01686c31366 0xf8c00280030042 0x5600180cb0016) (w 0x9600a80fb0005 0x136436985b50c6d 0x1bfc2dc81ad1942 0x1c401d80050df6)) (q (w 0x2f8c36d801b002e 0x16e4001857516f2 0x5e00287850f42 0x9400b8b0f11e5) (w 0x2c1f180110016 0x5e00180f30023 0x441f180810005 0x7c0194011802e))))))) (q (q (q (q (q (q (w 0x5e01680030276 0x4c200fc1591259 0xf8c0088003002e 0x6c0a140118016) (w 0xeb40748003075a 0x5e2a083490006 0x2e413081851005 0x4446ca8d910a9e)) (q (w 0xcac00c893b08ee 0x1504001841d06e2 0x5c4768005115e 0x54018800f0d3e) (w 0x143bf80110036 0x147c26483c8801f 0xc2a0835f0802 0x240429581d0802b))) (q (q (w 0x1be40088014802f 0x56002800f00e2 0x642d080231389 0x6c1b8832b0802) (w 0x97447d85930006 0x1400d80710df2 0x10045c48d5e8047 0x9741678f31063e)) (q (w 0x1be400b80050b26 0x44018859300e2 0x8c00980050036 0x97437c80150b26) (w 0x14008800f00e2 0x3c00f8002801f 0x6c587897c8027 0x4400185410466)))) (q (q (q (w 0x1bc394843e802b 0x245c000819f01b6 0x8406f810308f6 0xc2a0801b12fa) (w 0x6008851f0802 0x115c00080dd0175 0x641e489830ae2 0xd7c1b884010a3e)) (q (w 0x150411980590d3e 0x25f400a80110006 0x3c47980130036 0xe40014001800a) (w 0x2a000c0010022 0xd741d0812507c6 0x20c2000c0030002 0x39c06b833f09aa))) (q (q (w 0xe002802701aa 0x10a005c00102e1 0x19c08a800f8052 0x2c016800900ea) (w 0x28a44b340118002 0x1bec14e40138002 0x24ac36980710756 0x3b6468c8963116e)) (q (w 0x15e43d083d5036e 0x143a480131002 0x1444b040158002 0x25dc4c688bf125e) (w 0x11a00bc0010af2 0x5c1ea80150022 0x1d242e2800b0006 0x35ca001c001076a))))) (q (q (q (q (w 0x15f40af80b3026a 0xc0b880050a4a 0x12c2b840118002 0x1406b807708ae) (w 0x4414c8171002b 0x57c009869f076a 0x1400087490006 0x2407089608023)) (q (w 0x134a00bc0010afa 0x346449583ed0b9a 0x15f400b83d51db2 0x258200bc0050f42) (w 0x144bb892f1242 0xfb46c840198002 0xa6423b80191db2 0x4c34f8011002e))) (q (q (w 0x1d24001815f0056 0x120a001c001000a 0x57439b85190136 0x4fc19f80d500b6) (w 0x2401680e701ae 0x5ba008c005004e 0x417340178002 0x19c01480068033)) (q (w 0x7200dc02d0012 0x34c00380950092 0x34004879b0a4a 0xf541ed85cf0036) (w 0x2c00883bb0032 0x1e00080030b8a 0xa642b88f071f2d 0x13c22786290972)))) (q (q (q (w 0xcfc014845700aa 0xb406b8135027e 0x4c34f80b30012 0x4002802702be) (w 0x24dc000816f0017 0x1d2400380030016 0x1e6c026400d8002 0x11400085ec8037)) (q (w 0xf7c004802d07c2 0x6c14c857108ae 0x2cc4b0892f00b2 0x140af80130d3e) (w 0x32b4283401d8002 0x15c433e85dd098e 0x6c14c8477013a 0x381c45b892b00b2))) (q (q (w 0x341dd801d07aa 0x2cc01580130d3e 0x1d243d0800702be 0xe00080050006) (w 0x42e282450021 0x5846ea8990800f 0x4541f181ad001b 0x1d240018007125e)) (q (w 0x1e00182a30002 0x4001811b02c5 0x342008c003048a 0x6c4cb401d8002) (w 0x58c06d84570ae2 0x402c869f0042 0xb400e801b800a 0x264405980030276)))))) (q (q (q (q (w 0x24bc003874902be 0x91400280010022 0xa8c00140078006 0x408a4003800e) (w 0xf840778960800f 0x15401488c50002 0x9c003802d0012 0x62008c00101ae)) (q (w 0x23d40d6892f001a 0x3600880070002 0x1a8400183bb0289 0x23d44978e3912ee) (w 0x6a00cc0050002 0x38e44bb80190276 0x2cc0158991132e 0x341c8815f0332))) (q (q (w 0x1c01688f50006 0x140008011125e 0x1c0ab8016800f 0x3a003c00707c6) (w 0xb40048007004e 0x1c033800e801b 0x2f2004c02d0012 0x314078820100fa)) (q (w 0x14495895f059e 0x240098173001f 0x6dc006892b0776 0xc1ea85cf0af2) (w 0x1c6538001000e 0x2c1da80148013 0x2e00280010d3e 0x2c1dd8145001d)))) (q (q (w 0x1c1ea85cf0062 0x2cc25182990d3e 0x2403280130006 0xf6c1078001000a) (w 0x55c00383d9000e 0xc1ed80068007 0xc0008ec68007 0x301f6)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h93 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2465117 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,(R u93 Z1583 93),Z2444⟩,⟨⟨Z290,Z3701,Z290,Z290⟩,Z970,Z1813,Z2630⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z3952,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,(R u7 Z1146 7),Z2026,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z722 7),Z4040,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1358,(R u106 Z2253 106),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z35,Z3446,Z35,Z35⟩,Z887,(R u30 Z1609 30),Z2484⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1005,Z1869,(R u60 Z2656 60)⟩,⟨⟨Z526,Z3973,Z526,Z526⟩,Z1183,(R u57 Z2083 57),(R u120 Z2892 120)⟩,⟨⟨Z759,Z4079,Z759,Z759⟩,Z1421,(R u101 Z2310 101),(R u62 (R u57 Z3106 57) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3551,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,Z1657,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z362 71),Z3910,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u93 Z1051 93),(R u101 Z1901 101),(R Z2697 u124 124)⟩,⟨⟨Z579,Z3994,Z579,Z579⟩,Z1222,Z2181,(R u57 Z2919 57)⟩,⟨⟨Z787,Z4103,Z787,Z787⟩,(R u93 Z1490 93),(R u106 Z2362 106),Z3226⟩⟩,⟨⟨⟨Z180,Z3641,Z180,Z180⟩,Z935,(R Z1737 u42 42),Z2590⟩,⟨⟨(R u65 Z424 65),Z3928,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1103,(R u101 Z1938 101),(R u62 Z2762 62)⟩,⟨⟨(R u30 Z668 30),Z4019,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u121 Z1270 121),Z2220,(R u121 Z2936 121)⟩,⟨⟨Z811,Z4131,Z811,Z811⟩,(R u62 (R u30 Z1519 30) 62),Z2409,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,Z871,Z1588,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z298 u69 69),Z3754,(R Z298 u69 69),(R Z298 u69 69)⟩,Z980,Z1819,Z2639⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,(R u71 Z1158 71),(R u120 Z2049 120),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z733 71),Z4045,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1365 u28 28) u155 155),(R u106 Z2260 106),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,Z1637,Z2488⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3896,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1014,(R u37 Z1879 37),Z2663⟩,⟨⟨Z538,Z3980,Z538,Z538⟩,(R Z1205 u56 56),(R u121 (R u106 Z2100 106) 121),(R u120 Z2898 120)⟩,⟨⟨Z769,Z4083,Z769,Z769⟩,Z1426,(R u101 Z2317 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z913,(R u37 (R u1 Z1672 1) 37),Z2548⟩,⟨⟨(R u71 Z367 71),Z3914,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u93 Z1060 93),(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4002,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R u120 Z1226 120),(R Z2191 u171 171),(R u57 Z2924 57)⟩,⟨⟨Z794,Z4108,Z794,Z794⟩,(R (R u93 Z1496 93) u94 94),(R u106 Z2373 106),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z184,Z3647,Z184,Z184⟩,Z945,(R u106 Z1752 106),Z2594⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3938,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,Z1112,Z1957,(R u120 Z2780 120)⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,(R u121 Z1277 121),Z2228,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z823 1),Z4146,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1558,Z2415,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R u93 Z1592 93),Z2465⟩,⟨⟨(R u7 Z315 7),Z3813,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z993 u148 148),(R Z1842 u164 164),Z2644⟩,⟨⟨Z503,Z3963,Z503,Z503⟩,(R u71 Z1167 71),(R u120 Z2054 120),Z2843⟩,⟨⟨(R u71 Z742 71),Z4067,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1373,(R Z2274 u124 124),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,Z1642,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z339 7),Z3900,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1019,(R u101 Z1889 101),Z2677⟩,⟨⟨Z551,Z3985,Z551,Z551⟩,Z1210,(R u106 Z2148 106),(R u120 Z2903 120)⟩,⟨⟨Z773,Z4089,Z773,Z773⟩,Z1434,Z2329,(R u121 (R u93 Z3149 93) 121)⟩⟩,⟨⟨⟨Z157,Z3608,Z157,Z157⟩,Z917,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z386,Z3918,Z386,Z386⟩,Z1076,(R u37 Z1913 37),(R u101 Z2734 101)⟩,⟨⟨(R u93 Z631 93),Z4006,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1235,Z2201,(R u57 Z2928 57)⟩,⟨⟨Z799,Z4117,Z799,Z799⟩,(R u30 Z1511 30),Z2385,Z3251⟩⟩,⟨⟨⟨Z188,Z3665,Z188,Z188⟩,Z952,(R u106 Z1758 106),Z2607⟩,⟨⟨(R u74 Z477 74),Z3942,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u120 Z2792 120)⟩,⟨⟨(R u74 Z696 74),Z4028,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u30 Z1293 30),Z2232,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z843 65),Z4153,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,Z2427,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,Z1598,Z2475⟩,⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,Z999,Z1865,(R u60 Z2649 60)⟩,⟨⟨Z519,Z3968,Z519,Z519⟩,(R u71 Z1174 71),Z2059,(R u120 Z2887 120)⟩,⟨⟨(R u71 Z749 71),Z4072,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1390,(R u37 Z2291 37),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,Z905,(R Z1653 u94 94),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z343 7),Z3904,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,(R u101 Z1895 101),(R u120 Z2685 120)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z3989,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R u120 Z1217 120),(R u106 (R u74 Z2159 74) 106),(R u120 Z2908 120)⟩,⟨⟨Z778,Z4093,Z778,Z778⟩,(R Z1445 u124 124),(R u62 Z2345 62),(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,Z922,Z1724,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z402 1),Z3924,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u30 Z1091 30),(R u101 Z1934 101),Z2748⟩,⟨⟨(R u93 Z644 93),Z4011,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u57 Z1250 57),Z2214,(R u121 Z2932 121)⟩,⟨⟨Z803,Z4121,Z803,Z803⟩,(R u62 (R u30 Z1515 30) 62),Z2392,Z3258⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3689,(R Z272 u5 5),(R Z272 u5 5)⟩,Z966,Z1787,(R Z2618 u179 179)⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z3947,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨(R u7 Z713 7),Z4036,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1336 u94 94),(R u60 Z2242 60),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R u65 Z851 65),(R Z1577 u29 29),Z2435,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,Z1584,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z293,Z3703,Z293,Z293⟩,Z973,Z1814,Z2632⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z3953,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,(R u7 Z1148 7),Z2029,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z723 7),Z4042,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1362 u28 28) u155 155),Z2254,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3469,(R u1 Z38 1),(R u1 Z38 1)⟩,Z889,Z1614,Z2485⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1008,Z1870,Z2657⟩,⟨⟨Z529,Z3974,Z529,Z529⟩,Z1187,(R Z2086 u42 42),(R u120 Z2895 120)⟩,⟨⟨Z764,Z4080,Z764,Z764⟩,Z1422,(R u101 Z2311 101),(R u62 (R u57 Z3110 57) 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3598,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,(R Z1658 u94 94),Z2537⟩,⟨⟨(R u71 Z364 71),Z3911,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u93 Z1054 93),(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37)⟩,⟨⟨(R u74 Z583 74),Z3998,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u120 Z1223 120),Z2183,(R u57 Z2920 57)⟩,⟨⟨Z788,Z4104,Z788,Z788⟩,(R u93 Z1493 93),(R u106 Z2366 106),Z3231⟩⟩,⟨⟨⟨Z181,Z3642,Z181,Z181⟩,Z938,(R u106 Z1749 106),Z2591⟩,⟨⟨(R u65 Z431 65),Z3929,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1105,(R u101 Z1939 101),(R u62 Z2770 62)⟩,⟨⟨(R (R Z674 u10 10) u142 142),Z4020,(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,(R u121 Z1271 121),Z2221,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z814 1),Z4140,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u62 (R u30 Z1520 30) 62),Z2411,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,Z1589,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z304 7),Z3756,(R u7 Z304 7),(R u7 Z304 7)⟩,Z982,Z1822,Z2641⟩,⟨⟨Z497,Z3960,Z497,Z497⟩,(R u71 Z1161 71),Z2050,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z736 71),Z4049,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1366 u28 28) u155 155),(R u106 Z2262 106),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3493,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z895,Z1638,(R u57 Z2490 57)⟩,⟨⟨Z334,Z3897,Z334,Z334⟩,Z1016,(R u37 Z1880 37),(R u60 Z2667 60)⟩,⟨⟨Z540,Z3981,Z540,Z540⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u120 Z2899 120)⟩,⟨⟨Z770,Z4084,Z770,Z770⟩,Z1428,(R u101 Z2320 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z141,Z3603,Z141,Z141⟩,Z914,(R u37 (R u1 Z1677 1) 37),Z2551⟩,⟨⟨(R u71 Z368 71),Z3915,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1064 93),(R u37 Z1908 37),(R Z2722 u181 181)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4003,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u120 Z1227 120),(R Z2193 u171 171),(R u57 Z2925 57)⟩,⟨⟨Z796,Z4109,Z796,Z796⟩,(R (R u93 Z1497 93) u94 94),(R Z2379 u126 126),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z185,Z3651,Z185,Z185⟩,Z947,(R u106 Z1753 106),Z2600⟩,⟨⟨(R u74 Z472 74),Z3939,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1121,Z1958,(R u120 Z2783 120)⟩,⟨⟨(R u74 Z683 74),Z4024,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u121 (R u93 Z1279 93) 121),(R u60 Z2229 60),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z827 1),Z4147,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1559,Z2418,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u93 Z1594 93),Z2466⟩,⟨⟨(R u7 Z316 7),Z3816,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z994 u28 28) u148 148),(R Z1843 u164 164),Z2645⟩,⟨⟨Z509,Z3965,Z509,Z509⟩,(R u71 Z1169 71),Z2055,Z2850⟩,⟨⟨(R u71 Z745 71),Z4068,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1374,Z2276,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3505,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z902,Z1649,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z340 7),Z3901,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1020,(R u101 Z1890 101),(R u120 Z2679 120)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z3986,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R u120 Z1212 120),(R u106 (R u74 Z2152 74) 106),(R u120 Z2904 120)⟩,⟨⟨Z775,Z4090,Z775,Z775⟩,Z1437,(R u62 Z2332 62),(R u121 (R u93 Z3150 93) 121)⟩⟩,⟨⟨⟨Z158,Z3609,Z158,Z158⟩,Z918,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z387,Z3919,Z387,Z387⟩,(R u30 Z1081 30),(R Z1931 u166 166),(R u101 Z2736 101)⟩,⟨⟨(R u93 Z635 93),Z4007,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u57 Z1239 57),Z2202,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z800,Z4118,Z800,Z800⟩,(R u30 Z1512 30),Z2386,Z3255⟩⟩,⟨⟨⟨Z189,Z3666,Z189,Z189⟩,Z958,Z1761,Z2613⟩,⟨⟨(R u74 Z478 74),Z3943,(R u74 Z478 74),(R u74 Z478 74)⟩,(R Z1126 u94 94),(R u37 (R u7 Z1974 7) 37),(R u120 Z2795 120)⟩,⟨⟨(R Z702 u94 94),Z4029,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u60 Z2233 60),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z845 65),Z4157,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1571,Z2430,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,Z1604,Z2480⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,Z1866,Z2650⟩,⟨⟨Z522,Z3969,Z522,Z522⟩,(R u71 Z1175 71),Z2064,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z751 71),Z4073,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1391,(R Z2299 u173 173),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z906,(R Z1654 u94 94),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z344 7),Z3905,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1036,(R u101 Z1896 101),(R u120 Z2686 120)⟩,⟨⟨(R u74 Z573 74),Z3991,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1219,(R u106 (R u74 Z2161 74) 106),(R u120 Z2909 120)⟩,⟨⟨Z779,Z4094,Z779,Z779⟩,(R Z1446 u124 124),(R Z2351 u42 42),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,Z924,Z1728,Z2586⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3925,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u30 Z1093 30),(R u101 Z1935 101),Z2753⟩,⟨⟨(R Z647 u69 69),Z4012,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1251 57),Z2217,(R u121 Z2933 121)⟩,⟨⟨Z804,Z4122,Z804,Z804⟩,(R u62 (R u30 Z1516 30) 62),Z2394,Z3259⟩⟩,⟨⟨⟨Z285,Z3690,Z285,Z285⟩,Z967,Z1788,(R Z2619 u179 179)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z3948,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,(R u7 Z1137 7),(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨(R u7 Z714 7),Z4037,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1341,(R u60 Z2243 60),Z2999⟩,⟨(R u65 Z853 65),(R u93 Z1580 93),Z2436,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R u1 Z7 1),(R u1 Z7 1)⟩,Z866,Z1585,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z295 u69 69),Z3706,(R Z295 u69 69),(R Z295 u69 69)⟩,Z974,Z1817,Z2637⟩,⟨⟨(R u74 Z487 74),Z3954,(R u74 Z487 74),(R u74 Z487 74)⟩,(R u7 Z1149 7),(R Z2034 u56 56),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z725 7),Z4043,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1363 u28 28) u155 155),Z2256,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3473,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R u30 Z1620 30),Z2486⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1009,(R u37 Z1873 37),(R u60 Z2661 60)⟩,⟨⟨Z531,Z3975,Z531,Z531⟩,Z1194,(R u121 (R u106 Z2093 106) 121),(R u120 Z2896 120)⟩,⟨⟨Z765,Z4081,Z765,Z765⟩,Z1423,(R u101 Z2313 101),(R u62 (R u57 Z3111 57) 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3599,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z911,Z1659,Z2541⟩,⟨⟨(R u71 Z365 71),Z3912,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,Z1905,(R u37 Z2706 37)⟩,⟨⟨Z591,Z3999,Z591,Z591⟩,(R u120 Z1224 120),Z2185,(R u57 Z2922 57)⟩,⟨⟨Z790,Z4106,Z790,Z790⟩,(R (R u93 Z1494 93) u94 94),(R u106 Z2368 106),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z182,Z3644,Z182,Z182⟩,Z940,Z1750,Z2592⟩,⟨⟨(R u74 Z467 74),Z3930,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1106,(R u101 Z1940 101),(R u62 Z2771 62)⟩,⟨⟨(R u74 Z679 74),Z4021,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u121 (R u93 Z1274 93) 121),Z2222,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z819 1),Z4141,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u30 (R Z1521 u29 29) 30),Z2412,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,(R u93 Z1590 93),Z2462⟩,⟨⟨(R u7 Z305 7),Z3774,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z991 u28 28) u148 148),Z1825,Z2642⟩,⟨⟨Z499,Z3961,Z499,Z499⟩,(R u71 Z1163 71),(R u120 Z2051 120),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z739 71),Z4065,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1369,(R u106 Z2264 106),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1639,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z336 7),Z3898,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1017,(R u37 Z1882 37),(R u120 Z2674 120)⟩,⟨⟨Z541,Z3982,Z541,Z541⟩,(R Z1208 u56 56),(R u121 Z2106 121),(R u120 Z2900 120)⟩,⟨⟨Z771,Z4087,Z771,Z771⟩,Z1431,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z155,Z3604,Z155,Z155⟩,Z915,(R u37 (R u1 Z1678 1) 37),Z2554⟩,⟨⟨(R u71 Z369 71),Z3916,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1067 93),(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨(R u93 Z628 93),Z4004,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u120 Z1228 120),(R Z2194 u171 171),(R u57 Z2926 57)⟩,⟨⟨Z797,Z4113,Z797,Z797⟩,(R (R u93 Z1498 93) u94 94),Z2382,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z186,Z3661,Z186,Z186⟩,Z948,Z1754,Z2601⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z3940,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨(R u74 Z685 74),Z4026,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u121 (R u93 Z1280 93) 121),Z2230,(R u121 Z2942 121)⟩,⟨⟨(R Z833 u145 145),Z4148,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1560,Z2420,(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R u93 Z1595 93),Z2468⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3818,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z995 u28 28) u148 148),(R Z1844 u164 164),Z2646⟩,⟨⟨Z512,Z3966,Z512,Z512⟩,(R u71 Z1171 71),(R u120 Z2056 120),Z2858⟩,⟨⟨(R u71 Z746 71),Z4069,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1388,(R u37 Z2278 37),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3506,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z903,Z1650,Z2511⟩,⟨⟨(R u7 Z341 7),Z3902,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1021,(R u101 Z1891 101),(R u120 Z2680 120)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z3987,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,Z1213,(R u106 (R u74 Z2156 74) 106),(R u120 Z2906 120)⟩,⟨⟨Z776,Z4091,Z776,Z776⟩,(R Z1443 u124 124),Z2333,(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨⟨Z159,Z3610,Z159,Z159⟩,Z919,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z398 1),Z3920,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 Z1087 30),(R u101 Z1932 101),(R u101 Z2742 101)⟩,⟨⟨Z638,Z4009,Z638,Z638⟩,(R u57 Z1244 57),Z2203,(R u121 Z2930 121)⟩,⟨⟨Z801,Z4119,Z801,Z801⟩,(R u62 (R u30 Z1513 30) 62),Z2388,Z3256⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,Z961,Z1765,(R Z2615 u179 179)⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z3945,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R Z1127 u94 94),(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨Z705,Z4033,Z705,Z705⟩,(R u74 Z1317 74),(R u60 Z2240 60),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z847 65),Z4161,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1572,Z2432,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3430,(R u65 Z33 65),(R u65 Z33 65)⟩,Z884,Z1606,Z2482⟩,⟨⟨(R u71 Z322 71),Z3824,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1001,Z1867,Z2651⟩,⟨⟨Z523,Z3970,Z523,Z523⟩,Z1177,(R u57 Z2076 57),(R u120 Z2889 120)⟩,⟨⟨Z754,Z4074,Z754,Z754⟩,Z1392,(R u101 Z2304 101),(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3547,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z907,(R Z1655 u94 94),(R u121 Z2525 121)⟩,⟨⟨(R Z360 u136 136),Z3906,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1047 u5 5) u29 29),(R u101 Z1898 101),Z2689⟩,⟨⟨(R u74 Z574 74),Z3992,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1220,(R u106 Z2164 106),(R u120 Z2910 120)⟩,⟨⟨Z780,Z4101,Z780,Z780⟩,(R u93 Z1487 93),(R u106 Z2356 106),Z3211⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,Z926,Z1731,Z2588⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3926,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u30 Z1094 30),(R u101 Z1936 101),(R u62 Z2758 62)⟩,⟨⟨Z652,Z4016,Z652,Z652⟩,(R u121 Z1265 121),Z2218,(R u121 Z2934 121)⟩,⟨⟨Z805,Z4123,Z805,Z805⟩,(R u30 Z1517 30),Z2401,Z3260⟩⟩,⟨⟨⟨Z287,Z3694,Z287,Z287⟩,Z968,Z1791,(R Z2620 u179 179)⟩,⟨⟨(R u74 Z483 74),Z3949,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u7 Z1139 7),Z2011,Z2821⟩,⟨⟨(R u7 Z716 7),Z4038,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1353,(R u106 Z2250 106),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z856 65),(R u93 Z1581 93),Z2437,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,Z1586,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z296 u69 69),Z3746,(R Z296 u69 69),(R Z296 u69 69)⟩,Z977,Z1818,Z2638⟩,⟨⟨Z493,Z3955,Z493,Z493⟩,(R Z1151 u151 151),(R Z2035 u56 56),(R u120 Z2834 120)⟩,⟨⟨(R Z728 u143 143),Z4044,(R Z728 u143 143),(R Z728 u143 143)⟩,(R (R Z1364 u28 28) u155 155),Z2258,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2487⟩,⟨⟨(R u71 Z332 71),Z3895,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1011,(R u37 Z1874 37),(R u60 Z2662 60)⟩,⟨⟨Z535,Z3979,Z535,Z535⟩,Z1199,(R u121 (R u106 Z2096 106) 121),(R u120 Z2897 120)⟩,⟨⟨Z768,Z4082,Z768,Z768⟩,Z1425,(R u101 Z2316 101),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3601,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z912,(R u37 (R u1 Z1666 1) 37),Z2545⟩,⟨⟨(R u71 Z366 71),Z3913,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1058 93),(R u37 Z1906 37),(R u37 Z2712 37)⟩,⟨⟨Z597,Z4000,Z597,Z597⟩,Z1225,Z2188,(R u57 Z2923 57)⟩,⟨⟨Z791,Z4107,Z791,Z791⟩,(R (R u93 Z1495 93) u94 94),Z2370,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z183,Z3645,Z183,Z183⟩,Z944,Z1751,Z2593⟩,⟨⟨(R u74 Z469 74),Z3937,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1109,(R u101 Z1941 101),(R Z2776 u56 56)⟩,⟨⟨Z680,Z4022,Z680,Z680⟩,(R u121 Z1276 121),Z2223,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z821 1),Z4142,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1553,Z2414,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R u93 Z1591 93),Z2463⟩,⟨⟨(R u7 Z306 7),Z3810,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z992 u28 28) u148 148),(R Z1839 u164 164),Z2643⟩,⟨⟨Z500,Z3962,Z500,Z500⟩,(R u71 Z1165 71),(R u120 Z2053 120),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z740 71),Z4066,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1372,Z2267,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3496,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z899,Z1641,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z338 7),Z3899,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1018,(R u37 (R Z1888 u5 5) 37),Z2676⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,Z1209,(R u121 Z2109 121),(R u120 Z2902 120)⟩,⟨⟨Z772,Z4088,Z772,Z772⟩,Z1432,Z2325,(R u121 (R u93 Z3144 93) 121)⟩⟩,⟨⟨⟨Z156,Z3606,Z156,Z156⟩,Z916,(R u101 (R u65 Z1692 65) 101),Z2560⟩,⟨⟨(R u71 Z370 71),Z3917,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),(R u37 Z1911 37),(R u101 Z2732 101)⟩,⟨⟨Z629,Z4005,Z629,Z629⟩,Z1229,(R Z2195 u171 171),(R u57 Z2927 57)⟩,⟨⟨Z798,Z4116,Z798,Z798⟩,(R u93 Z1499 93),Z2383,Z3247⟩⟩,⟨⟨⟨Z187,Z3663,Z187,Z187⟩,Z950,(R u106 Z1755 106),Z2606⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z3941,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,(R Z1124 u94 94),(R u37 (R u7 Z1971 7) 37),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z691 74),Z4027,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1288,(R u60 Z2231 60),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z840 65),Z4152,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,Z2421,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,Z1597,Z2470⟩,⟨⟨(R u71 Z319 71),Z3820,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z996 u28 28) u148 148),Z1848,Z2647⟩,⟨⟨Z515,Z3967,Z515,Z515⟩,(R u71 Z1172 71),(R u120 Z2057 120),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z748 71),Z4071,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1389,(R u37 Z2281 37),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,Z1651,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z342 7),Z3903,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1022,(R u101 Z1892 101),Z2683⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3988,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u120 Z1215 120),(R u106 (R u74 Z2158 74) 106),(R u120 Z2907 120)⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,(R Z1444 u124 124),(R u62 Z2343 62),(R u62 (R u30 Z3168 30) 62)⟩⟩,⟨⟨⟨Z160,Z3612,Z160,Z160⟩,Z921,Z1712,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z401 1),Z3923,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u30 Z1090 30),(R u101 Z1933 101),(R u101 Z2745 101)⟩,⟨⟨(R u93 Z641 93),Z4010,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u57 Z1245 57),Z2205,(R u121 Z2931 121)⟩,⟨⟨Z802,Z4120,Z802,Z802⟩,(R u30 Z1514 30),Z2389,Z3257⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3670,(R Z270 u5 5),(R Z270 u5 5)⟩,Z964,Z1773,(R Z2616 u179 179)⟩,⟨⟨(R u74 Z480 74),Z3946,(R u74 Z480 74),(R u74 Z480 74)⟩,(R Z1128 u94 94),(R u101 (R u71 Z1997 71) 101),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z710 7),Z4035,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u74 Z1328 74),Z2241,(R u121 Z2981 121)⟩,⟨(R u65 Z849 65),(R Z1574 u29 29),Z2434,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3443,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z885,(R u30 Z1608 30),Z2483⟩,⟨⟨(R u71 Z327 71),Z3825,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1002,Z1868,(R u60 Z2655 60)⟩,⟨⟨Z525,Z3972,Z525,Z525⟩,Z1182,(R u57 Z2080 57),(R u120 Z2891 120)⟩,⟨⟨Z758,Z4078,Z758,Z758⟩,Z1393,(R u101 Z2307 101),Z3105⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z908,(R Z1656 u94 94),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z361 71),Z3909,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1050,(R u101 Z1899 101),(R u120 Z2692 120)⟩,⟨⟨Z577,Z3993,Z577,Z577⟩,(R u120 Z1221 120),Z2170,(R u120 Z2911 120)⟩,⟨⟨Z782,Z4102,Z782,Z782⟩,(R u93 Z1489 93),Z2359,Z3225⟩⟩,⟨⟨⟨Z179,Z3635,Z179,Z179⟩,Z932,(R Z1734 u42 42),Z2589⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3927,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R Z1099 u150 150),(R u101 Z1937 101),Z2760⟩,⟨⟨(R u30 Z655 30),Z4017,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u121 (R u93 Z1268 93) 121),Z2219,(R u121 Z2935 121)⟩,⟨⟨Z806,Z4130,Z806,Z806⟩,(R u62 (R u30 Z1518 30) 62),Z2408,Z3261⟩⟩,⟨⟨⟨Z289,Z3696,Z289,Z289⟩,Z969,Z1799,Z2629⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z3950,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,(R u7 Z1143 7),Z2022,Z2824⟩,⟨⟨(R u7 Z720 7),Z4039,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1355,(R u106 Z2251 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z859,(R u93 Z1582 93),Z2439,Z3325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
