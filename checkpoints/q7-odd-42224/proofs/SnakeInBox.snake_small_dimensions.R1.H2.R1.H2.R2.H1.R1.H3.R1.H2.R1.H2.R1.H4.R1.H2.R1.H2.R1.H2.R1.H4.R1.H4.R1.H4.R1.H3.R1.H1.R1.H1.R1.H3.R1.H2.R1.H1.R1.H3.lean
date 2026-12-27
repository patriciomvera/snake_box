import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2459767 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126458065109076) (lf 286727) (lf 286727)) (lf 16174817457) (lf 16846135515) (lf 9445881521099734106302)) (node (lf 1204243) (lf 106115557138589) (lf 1859683) (lf 3375461)) (node (lf 12819095703) (lf 55531042086981) (lf 62129722662957) (lf 12885426200)) (node (lf 127555161342116) (lf 1695943) (lf 1007715) (lf 13893025846))) (node (node (node (lf 10000375941) (lf 131956697071716) (lf 10000375941) (lf 10000375941)) (lf 12550824083) (lf 139103053766869) (lf 1157564758318907584)) (node (lf 117110136283283) (lf 69823216705583) (lf 1603340847750348836) (lf 3424627)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 132507057627309) (lf 100066027552796)) (node (lf 1053944579064422562) (lf 132505178546321) (lf 17114783959) (lf 13087801408))) (node (node (lf 13490069641) (lf 1107986125593821334) (lf 69825498701915) (lf 3211559)) (node (lf 963870386419851398) (lf 140200551866543) (lf 8781695141208057757862) (lf 3539327)) (node (lf 15369281699) (lf 1044949476249731208) (lf 140203907735783) (lf 105564659515436)) (node (lf 7449468971) (lf 121510330671253) (lf 16980599003) (lf 14362894422))) (node (node (lf 1433745) (lf 7010609527555859234970) (lf 6510338129) (lf 3522881)) (node (lf 103914654638235) (lf 1153027620231151792) (lf 109412288176133265261609002) (lf 14228185172)) (node (lf 56628540203047) (lf 5436448837) (lf 132507192107241) (lf 109963242962996)) (node (lf 35737416605713) (lf 6510272585) (lf 141304224653501) (lf 139651399532616)))) (node (node (node (node (lf 1335429) (lf 123159664394326) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 12013707411) (lf 139101174472861) (lf 6913024035) (lf 3539301)) (node (lf 35736342749213) (lf 117111747322053) (lf 68726792429613) (lf 647192)) (node (lf 1400875) (lf 62127843418185) (lf 2056439) (lf 125356540198966))) (node (node (node (lf 13221666949) (lf 139653412798566) (lf 13221666949) (lf 13221666949)) (lf 103366241173668) (lf 139103322218701) (lf 3227907)) (node (lf 117110136283269) (lf 106115691405495) (lf 1062977070778040484) (lf 3219847)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 9298240007368016167116) (lf 109961632350236)) (node (lf 11068532859376786243596) (lf 1728595) (lf 16577650871) (lf 116561118134336))) (node (node (lf 42334217805837) (lf 450585) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 50031738724379) (lf 7084410014100092207262) (lf 132506789404901) (lf 11543830572)) (node (lf 12148121765) (lf 876623) (lf 140203773485231) (lf 116559775957036)) (node (lf 11879702695) (lf 990909030104334484) (lf 17114816699) (lf 15436636262))) (node (node (lf 1695903) (lf 9224218816401005428890) (lf 123710025212065) (lf 3227975)) (node (lf 6936696433977169445004) (lf 1153027620096835744) (lf 15906726059) (lf 15033491552)) (node (lf 12282290339) (lf 14832771277) (lf 132507192074417) (lf 117659824472116)) (node (lf 11215908654132681342992) (lf 794709) (lf 1153060609606910140) (lf 14362992726)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 1810525) (lf 141304358904033)) (node (lf 14161207443) (lf 9298023808194401632412) (lf 15772475619) (lf 3457383)) (node (lf 123705863954589) (lf 117111478853765) (lf 139104127639781) (lf 15033171992)) (node (lf 10994736874783114616866) (lf 62128917192721) (lf 2056419) (lf 139650191573046))) (node (node (lf 319495) (lf 1499191) (lf 139103053717661) (lf 3547567)) (node (lf 954862087049461892) (lf 106115691372719) (lf 1892455) (lf 3441021)) (node (lf 15235113123) (lf 114912455614661) (lf 1957999) (lf 123155772080156)) (node (lf 130303739076749) (lf 14295916691) (lf 8389615723) (lf 126456722931776))) (node (node (lf 918820095555379332) (lf 532505) (lf 140202833862871) (lf 3473717)) (node (lf 120409073885339) (lf 1581121) (lf 16175145191) (lf 12886007872)) (node (lf 15369412773) (lf 1794253) (lf 9372022478413690945710) (lf 126455380754476)) (node (lf 12819226795) (lf 1108007568553951430) (lf 2072701) (lf 13422420040))) (node (node (lf 10805715085) (lf 106115557187741) (lf 123709890896033) (lf 3440973)) (node (lf 6375858207) (lf 1614019) (lf 15772442795) (lf 16107233392)) (node (lf 15503646887) (lf 13758931085) (lf 141303419347121) (lf 131953475846196)) (node (lf 16174686383) (lf 794649) (lf 2089087) (lf 16107044943)))) (node (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 12550856883) (lf 68725718491165) (lf 141304224686273)) (node (lf 46731190542357) (lf 69823350956087) (lf 1876069) (lf 3441009)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 132507057823949) (lf 16912449560)) (node (lf 129205167038635) (lf 132506252353741) (lf 1859763) (lf 123157785346106))) (node (node (lf 1368199) (lf 105015642742935) (lf 9298167940976811278492) (lf 3326223)) (node (lf 118209782145171) (lf 140200686117023) (lf 1612349146650951718) (lf 3383707)) (node (lf 55528894341157) (lf 936859236700815496) (lf 62129856897071) (lf 139648446742556)) (node (lf 8707709976289488486540) (lf 1744981) (lf 8523833435) (lf 13423370312))) (node (node (lf 647199) (lf 11585104751532957909018) (lf 140202699579551) (lf 3359035)) (node (lf 981886983952621714) (lf 106115691421873) (lf 15638241481) (lf 13422878792)) (node (lf 125905692565637) (lf 1925315) (lf 1657386792662171728) (lf 100067638165556)) (node (lf 16040583343) (lf 1108007568553853078) (lf 1711436586065690716) (lf 125357748158536))) (node (node (lf 11879587985) (lf 139100906021045) (lf 1153045214564941984) (lf 3424597)) (node (lf 14966595743) (lf 1613893) (lf 62129722712165) (lf 11543085080)) (node (lf 15637733541) (lf 647239) (lf 8892402629997261095088) (lf 105565330604086)) (node (lf 16174686381) (lf 6107586587) (lf 1720444884026638398) (lf 17047347326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131955623329876) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16174686353) (lf 14832853147) (lf 9445881521099733975230)) (node (lf 5570256915) (lf 139101174472885) (lf 6913040483) (lf 3391845)) (node (lf 14966579351) (lf 55531042021381) (lf 68727060930637) (lf 548888)) (node (lf 127554490237064) (lf 1827023) (lf 811091) (lf 116560447045686))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 123709890928845) (lf 1157563658807279808)) (node (lf 99516339626117) (lf 69823216705567) (lf 125909316706469) (lf 3252619)) (node (lf 2617548835) (lf 127008023060679) (lf 139104127590605) (lf 102265050841116)) (node (lf 1417261) (lf 132506252353681) (lf 17114783927) (lf 109964048269376))) (node (node (lf 900799099506311300) (lf 1107989974220062870) (lf 69825498701911) (lf 3227943)) (node (lf 1269787) (lf 140200551866527) (lf 9076843046387410583718) (lf 196615)) (node (lf 99517413499043) (lf 647245) (lf 132507192058031) (lf 13087637548)) (node (lf 4228243495) (lf 120960574963908) (lf 16980598971) (lf 15033983072))) (node (node (lf 1302663) (lf 9224227824150620029098) (lf 6510338081) (lf 3547567)) (node (lf 121506572230805) (lf 1153027620231151776) (lf 16040960235) (lf 14362001415)) (node (lf 10846928735012479320070) (lf 5436448781) (lf 141303419363565) (lf 12080242740)) (node (lf 62126769446957) (lf 794711) (lf 141304224522429) (lf 14227767375)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (lf 3691405331) (lf 14698569883) (lf 141304359002353)) (node (lf 14161191059) (lf 103915996946589) (lf 15504023779) (lf 3359079)) (node (lf 53328528793629) (lf 125907840344261) (lf 132507057873125) (lf 1695768)) (node (lf 32438747504683) (lf 62128917192781) (lf 2023651) (lf 126456051843126))) (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 103366241173652) (lf 123709890863261) (lf 3252619)) (node (lf 810733704834072708) (lf 106115691405487) (lf 1044961022799544484) (lf 3375485)) (node (lf 15235063971) (lf 1646665) (lf 8855504637150434525356) (lf 13892812828)) (node (lf 97318390292645) (lf 5704933395) (lf 1144050110474928310) (lf 117660629778496))) (node (node (lf 95117487743109) (lf 4362510361) (lf 123710025195735) (lf 3326257)) (node (lf 10404369013426501148690) (lf 9371810785588751483038) (lf 128108608659657) (lf 12080701492)) (node (lf 11611185285) (lf 12175328519692063703106) (lf 140203773452463) (lf 117659287601196)) (node (lf 12819243183) (lf 120960574849172) (lf 16846250171) (lf 16107724912))) (node (node (lf 927837191354318982) (lf 9224227823600260169882) (lf 123710025113761) (lf 3342663)) (node (lf 8117414157133615939724) (lf 565315) (lf 16040943843) (lf 15301640199)) (node (lf 15503515811) (lf 15906513101) (lf 141303419347177) (lf 123157382692916)) (node (lf 11879702701) (lf 696393) (lf 1153060609606779068) (lf 15033172047)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 51133398294557) (lf 141304358904001)) (node (lf 7748434236364146507923) (lf 9298010295745849426076) (lf 15504007331) (lf 3457387)) (node (lf 123708011454623) (lf 125907571875973) (lf 130307900350637) (lf 15301640216)) (node (lf 102816082665643) (lf 101553310987325458780586000) (lf 2056403) (lf 105565599039546))) (node (node (lf 581639) (lf 4228309031) (lf 9298167940976811344076) (lf 3162383)) (node (lf 954862087519248516) (lf 106115691372703) (lf 1612349146651181126) (lf 3473789)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 62129856929895) (lf 125354795368476)) (node (lf 6936768500368374268044) (lf 14698602707) (lf 8389615707) (lf 131954281152576))) (node (node (lf 918828892453732493) (lf 1405158271735988248) (lf 123710025162911) (lf 3522869)) (node (lf 837756402579759250) (lf 4362592305) (lf 15638257865) (lf 1597447)) (node (lf 15369281669) (lf 1925325) (lf 1974385) (lf 131952938975276)) (node (lf 16040452267) (lf 999917328870719638) (lf 1711436586065690716) (lf 116561655005256))) (node (node (lf 10805715081) (lf 139101174472891) (lf 141302345474209) (lf 3178833)) (node (lf 10805829787) (lf 1630403) (lf 16846250155) (lf 16912539772)) (node (lf 127005875298467) (lf 15906611405) (lf 132507057660081) (lf 138550545711156)) (node (lf 132504104607919) (lf 598041) (lf 1720444884832075870) (lf 16912449615)))) (node (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 12282388643) (lf 123709890978005) (lf 141304224555201)) (node (lf 46732801187861) (lf 69823350956079) (lf 1603340847750594628) (lf 3457393)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 132507057823917) (lf 17046683672)) (node (lf 129204361715875) (lf 123709085556881) (lf 1728691) (lf 125356808634426))) (node (node (lf 1630343) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3195163)) (node (lf 118209782210711) (lf 105015911309487) (lf 128108608413863) (lf 3408255)) (node (lf 55528357404677) (lf 8560226109437932765320) (lf 69826572574767) (lf 98967589650476)) (node (lf 8707709974640019669132) (lf 5704933445) (lf 8523833403) (lf 1597519))) (node (node (lf 647215) (lf 105016045559979) (lf 9371954918371161129118) (lf 3440955)) (node (lf 1286173) (lf 106115691421857) (lf 16175145161) (lf 1105999)) (node (lf 125906229436549) (lf 1925339) (lf 1657386792662171696) (lf 102266661453876)) (node (lf 1450033) (lf 5839167561) (lf 208915598770268) (lf 126457259802696))) (node (node (lf 14027071633) (lf 103916399599773) (lf 9445746397716005126304) (lf 3539291)) (node (lf 10671579287) (lf 55530505183301) (lf 68727060930667) (lf 12080021528)) (node (lf 11879637129) (lf 778319) (lf 9445818464107209818288) (lf 13087719478)) (node (lf 106114751766673) (lf 104576584825608357357961242) (lf 141304358985919) (lf 117661971955796))))) (node (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 132504104607889) (lf 14967070931) (lf 9445881521099197104318)) (node (lf 10134659219) (lf 106115557073053) (lf 7181475939) (lf 3424613)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 68727060930605) (lf 1597464)) (node (lf 127555161342088) (lf 1958095) (lf 811059) (lf 117659958689846))) (node (node (node (lf 13221601413) (lf 139653278580836) (lf 13221601413) (lf 13221601413)) (lf 1387137825643986964) (lf 139103322218709) (lf 3162371)) (node (lf 117108525670533) (lf 69823216672815) (lf 130307497435301) (lf 3449251)) (node (lf 2885984291) (lf 7896134315035445444742) (lf 139104127590573) (lf 105563585773596)) (node (lf 26941055131685) (lf 8855378520966094717072) (lf 16577781975) (lf 12885549120))) (node (node (lf 24740957921293) (lf 450613) (lf 69825498701855) (lf 3326251)) (node (lf 32437673631771) (lf 140200551833775) (lf 9076870068535266164902) (lf 1105944)) (node (lf 125905692565667) (lf 745549) (lf 140203907735727) (lf 109962706092076)) (node (lf 7449468967) (lf 120960574963860) (lf 17114816747) (lf 15301640259))) (node (node (lf 1433735) (lf 9224227824150620029082) (lf 123710025212113) (lf 3178821)) (node (lf 88521223348365) (lf 9445602264933595480224) (lf 15906726115) (lf 14362402902)) (node (lf 10847144907794593103878) (lf 100344827939109294114897932) (lf 132507192107217) (lf 13893009460)) (node (lf 62125695672337) (lf 712777) (lf 139104127525053) (lf 14228774996)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 3959840803) (lf 16846119067) (lf 141304359002337)) (node (lf 10403111059) (lf 139100905971885) (lf 15772459235) (lf 3408231)) (node (lf 35736342732817) (lf 112713432342661) (lf 139104396091627) (lf 14227767320)) (node (lf 32438613270563) (lf 62127843418129) (lf 2023635) (lf 131953610063926))) (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517749035156) (lf 139103322218653) (lf 3350935)) (node (lf 954848892909928580) (lf 106115691405471) (lf 1062975421309026468) (lf 3391869)) (node (lf 11476983971) (lf 4899528773) (lf 9298240007368015970476) (lf 116558702215196)) (node (lf 103915728511147) (lf 14430150867) (lf 2056315) (lf 123158187999296))) (node (node (lf 95118293082253) (lf 532533) (lf 140202833862875) (lf 3375413)) (node (lf 102815008792731) (lf 9371810785588483047582) (lf 15638257893) (lf 12214255623)) (node (lf 15369347237) (lf 1695949) (lf 8855513644349823500462) (lf 123156845821996)) (node (lf 16040468655) (lf 6376054807) (lf 16846119099) (lf 16913031292))) (node (node (lf 1187857) (lf 106115557187765) (lf 141302345490593) (lf 3195211)) (node (lf 8117414157133615890572) (lf 581699) (lf 16846282987) (lf 15301927012)) (node (lf 12282355879) (lf 14832738501) (lf 132507057856721) (lf 125356405981236)) (node (lf 106114751783085) (lf 696345) (lf 1139548160517701820) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 68725987057693) (lf 141304358772929)) (node (lf 1220629) (lf 1564735) (lf 15772442787) (lf 3375473)) (node (lf 106113677893777) (lf 125908377247941) (lf 139104127639725) (lf 15435874328)) (node (lf 102815948431523) (lf 123709085556937) (lf 2056371) (lf 109963645616186))) (node (node (lf 1122439) (lf 11437260579116744491030) (lf 8265136760400524181660) (lf 3211535)) (node (lf 1237015) (lf 140200686117047) (lf 1612349146651181094) (lf 3539325)) (node (lf 1351717) (lf 128106595147913) (lf 69826572574827) (lf 131951865233436)) (node (lf 8707709976289488486564) (lf 14430134419) (lf 8389615675) (lf 138551351017536))) (node (node (lf 918828892453707908) (lf 1531963) (lf 140202833862815) (lf 3359031)) (node (lf 981871590655615122) (lf 4362592289) (lf 132506789388489) (lf 1597575)) (node (lf 99517413499013) (lf 1794255) (lf 62129856946257) (lf 138550008840236)) (node (lf 12819226791) (lf 1108007568553951382) (lf 208915598884972) (lf 117661166649416))) (node (node (lf 11879456905) (lf 103916399665325) (lf 1153045214564942032) (lf 3244369)) (node (lf 10805829783) (lf 1728707) (lf 9224444023324234498218) (lf 17046757502)) (node (lf 8486322024707295297670) (lf 14832738445) (lf 9445818464107210014928) (lf 139650057355316)) (node (lf 12953460909) (lf 6241869907) (lf 1720444884832075838) (lf 16913129596)))) (node (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 12282388627) (lf 139103322218715) (lf 141303419248833)) (node (lf 99516339626131) (lf 69823350956063) (lf 1603340847750594596) (lf 3482023)) (node (lf 864779649745649808) (lf 8412670172895966150788) (lf 139104396091597) (lf 94568469331996)) (node (lf 1053937981860438178) (lf 132506252353737) (lf 1126035161941164210) (lf 126456320278586))) (node (node (lf 9731907717) (lf 1107989974220161190) (lf 9298167940976408625308) (lf 3522845)) (node (lf 819742003734659206) (lf 105015911309471) (lf 9076870068535266394310) (lf 3441023)) (node (lf 11611185315) (lf 1044945627757707400) (lf 132507192090855) (lf 100067101294636)) (node (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 17114833147) (lf 14228676692))) (node (node (lf 9961593105864873607174) (lf 138001528627387) (lf 9371950412022486253726) (lf 3522875)) (node (lf 10478164982626875818004) (lf 141300197744829) (lf 1080992019110461640) (lf 1695879)) (node (lf 8412526040113556504708) (lf 1053962173398220994) (lf 1657386792661942320) (lf 105565196386356)) (node (lf 62125695688749) (lf 712789) (lf 141304224768189) (lf 131954818023496))) (node (node (lf 14027202705) (lf 139100906021037) (lf 1153045214564843680) (lf 3244383)) (node (lf 12819095707) (lf 55531042054213) (lf 62129722712109) (lf 12214255640)) (node (lf 15637733513) (lf 909391) (lf 9445818464106941382832) (lf 109963377180726)) (node (lf 132504104607917) (lf 14967087323) (lf 140203773386943) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 3959857203) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 10403094675) (lf 139101174472877) (lf 6778806307) (lf 3457381)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 62129722466349) (lf 13422362648)) (node (lf 127555161325704) (lf 1712209) (lf 1666398938913718322) (lf 123157516910646))) (node (node (node (lf 11074183301) (lf 138553901154406) (lf 11074183301) (lf 11074183301)) (lf 103915996881045) (lf 123709890928797) (lf 3195139)) (node (lf 117110136348821) (lf 69823216672799) (lf 1062977070778040516) (lf 3187075)) (node (lf 2886000675) (lf 8486430125394151096454) (lf 139104127393965) (lf 13087506460)) (node (lf 11068532859376786292772) (lf 8855446076609906966672) (lf 16577781943) (lf 13893107776))) (node (node (lf 24740957888517) (lf 532535) (lf 69825364451415) (lf 3522861)) (node (lf 32437539397651) (lf 140200551833759) (lf 9076870067985174806694) (lf 10470088732)) (node (lf 125906229436579) (lf 745551) (lf 140203773485287) (lf 11543371820)) (node (lf 11879702699) (lf 117112082825364) (lf 17114816731) (lf 15302418532))) (node (node (lf 1433759) (lf 9224227824150619963546) (lf 141302345490653) (lf 3227973)) (node (lf 103914654638229) (lf 1153027620231053472) (lf 16846266603) (lf 15033171975)) (node (lf 11745419427) (lf 14027432133) (lf 132507192107185) (lf 116560312827956)) (node (lf 62126769446929) (lf 712729) (lf 1153060609606910172) (lf 14362001487)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 9224371956933029675162) (lf 141304359002305)) (node (lf 12013723795) (lf 139100905971869) (lf 15369789603) (lf 3424615)) (node (lf 106113677910173) (lf 125908377215173) (lf 132507057873069) (lf 14362001432)) (node (lf 58827831877675) (lf 62127843385361) (lf 2023603) (lf 138550679928886))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 103366241058964) (lf 139103053717709) (lf 3449251)) (node (lf 954862087519248530) (lf 140200686117051) (lf 1062977070777794724) (lf 3416479)) (node (lf 15235080355) (lf 5436416069) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 130304812884133) (lf 14698586323) (lf 8523849851) (lf 125357211287616))) (node (node (lf 112711552966797) (lf 434201) (lf 123710025195679) (lf 3424565)) (node (lf 102814874558611) (lf 9371806279240076607646) (lf 132506789404873) (lf 12214919222)) (node (lf 12148056197) (lf 1679555) (lf 9372026984762365821102) (lf 125355869110316)) (node (lf 11745452199) (lf 122609976533143) (lf 9372081034554964132026) (lf 17047249022))) (node (node (lf 5436219409) (lf 106115557187757) (lf 141302345474257) (lf 3244363)) (node (lf 6375596059) (lf 811075) (lf 16040943787) (lf 15436144742)) (node (lf 15503581351) (lf 15906480325) (lf 132507057856689) (lf 126455917625396)) (node (lf 12953460911) (lf 794697) (lf 1153060608667254972) (lf 15435874383)))) (node (node (node (node (lf 873787397950718084) (lf 126458870415456) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170899) (lf 68725718556701) (lf 141304224686305)) (node (lf 29139004497941) (lf 69823350956091) (lf 8634112179769926238370) (lf 3408241)) (node (lf 123705863938193) (lf 125908377182341) (lf 139104396091621) (lf 16107044888)) (node (lf 129204227498147) (lf 132505178579145) (lf 1859795) (lf 116560715481146))) (node (node (lf 1237127) (lf 105015642841239) (lf 9298167940976811344028) (lf 3244303)) (node (lf 100615985488019) (lf 140200686117039) (lf 1612345298024710182) (lf 3359103)) (node (lf 55528357404707) (lf 1044949476249747652) (lf 69826572574823) (lf 138548935098396)) (node (lf 8707655931444491223180) (lf 14698569875) (lf 8523833451) (lf 139650862661696))) (node (node (lf 647185) (lf 11585104751532957909034) (lf 140202699612375) (lf 3178809)) (node (lf 981886983952629915) (lf 1441187619047604256) (lf 16175145189) (lf 13422362631)) (node (lf 125906229502117) (lf 1794243) (lf 62129856716849) (lf 139649520484396)) (node (lf 16040452263) (lf 1108003719927611542) (lf 208915598884956) (lf 123158724870216))) (node (node (lf 14026940553) (lf 103916399665309) (lf 1013431976714698912) (lf 3342673)) (node (lf 12819112095) (lf 1859779) (lf 1941613) (lf 10469212184)) (node (lf 11208532105) (lf 663631) (lf 9445818464107210014896) (lf 102266795671606)) (node (lf 11879686289) (lf 6241869851) (lf 1720444884831944766) (lf 17046683727)))) (node (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 12550824099) (lf 123709890977949) (lf 1157564759124345056)) (node (lf 117108525670547) (lf 69823216705591) (lf 1603336999258325028) (lf 3359091)) (node (lf 1008894837821505680) (lf 1630279) (lf 139104396091565) (lf 98966515908636)) (node (lf 1053944579064430763) (lf 123709085524113) (lf 17114783975) (lf 139650460008506))) (node (node (lf 13490004101) (lf 1107989974220161174) (lf 1826911) (lf 3162407)) (node (lf 963857191810515078) (lf 140200551866551) (lf 9076870068535266394278) (lf 3473791)) (node (lf 12148056227) (lf 1044949476249747592) (lf 140203907735787) (lf 102266124582956)) (node (lf 3154468903) (lf 117112149942421) (lf 16980599019) (lf 14362001475))) (node (node (lf 1302673) (lf 105015911211163) (lf 1843297) (lf 3350935)) (node (lf 10478164982626875768844) (lf 869299194305052832) (lf 7449960491) (lf 14227767303)) (node (lf 1368103) (lf 1679437) (lf 1657386792527724592) (lf 13087703092)) (node (lf 62126769446959) (lf 5839167513) (lf 139105067180253) (lf 138551887888456))) (node (node (lf 7674638256168252833928) (lf 106115557138605) (lf 1153045214430625952) (lf 3342687)) (node (lf 14966579355) (lf 55530236715013) (lf 68727060930661) (lf 12482723864)) (node (lf 96768164659336) (lf 1712335) (lf 9445818463007429755056) (lf 12214460470)) (node (lf 12953460881) (lf 14832853203) (lf 9445881521099734106334) (lf 125358553464916))))))
set_option maxRecDepth 524288 in
private def p2459767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c38285a509a60c8c49d89c512fa0d7427584c302e2181a4e2c36d06d20cda4c3c9870e2a169419188e707b2165c21f85f30a62134c25e49878a6e17cc2fa843f052a091437e85a9130d21c629888709387134c191833d07a20be41d483bc93830acc158806a93770be419b49b985e20bcc19b483f93620fb40d185d1044626e42d189bb0e0a1c04362870b056a270430185950b9220fc11e842b02da0a4c43082e2938311a422a82e7137f07fc46144ed8b46181430183850b2a13b411e81710a9926f616282c700d526ee30a870093730fb4303c2450df9181630385890c0926de1f58706936b0fb438049b387d61e8a327c3530c9d26c61f489aa935f0e141bf857c935b1424282882093570fb4388443d89aa129a21bc43d06a210da4a7c03f129d26a617c8340934f10fc1ea49a5891612342a849a38b5216724d0c4ef0339267e09e819503652676101899b808206124ccc2070449265e2d785f68c4b1a9c31280028ccf1a8c33349958b12264e28e85e6932301cc00d8042931f16d44c6c4150bad262e2c683c293131084207498787aa166c11f49858b96255a4c1c22d0b360f1a4c0c589047925fe343849c92fb0c8c49d84bd09220d7217ec2fd12dd25ee2ea89439106157a446c169111923660fd81ed00d519260f4864900b91a1e46c8686909b13fc2ea47f98b7a1fe42df87cf12d6201c42689428fc31f841f9871a92f30dbc1e149058b7a1c6c4b5880707e624143f046358c6a01724bbc3670afd25d61f8871a92e7120c259485190a20892339c593078918ce02e86730d4e18ca4b8c151045119be05c8240869719bc1a5496f8906126a4b6c4d9095125ae2de83ed0e3525a6127871a925b0a540ed82de920b16f43e787f9120a16fc2c9892c92cf05a411e496582be12da494c5931251258e0e7812d0341212e2c8848d1096179a4b0c3130955257e4a08153030612a4255836f003e0c62480c5b5053e24042ea495d899a06024adc5f711fe175a4acc49d0b0217524abc219055209924aac08712a7100c06a495184da22a24a7c1530305253607c894b80f201aa4a1c5931285252618a83c2928f0a0c2f5494589160c3c26584aa92870f0c2df85c1062a0d724a0c153062e12aa49fc53f127b14342ba493b88960ecc1e8493987ce1bda432c8650cb124de1d783c2926b0fb437b493383e201aa498c50b125f1234253492d909a24a2495c4db0afd24a618483c283e708140f9806a924f0e8c23e492580f20734035492389061272490c3910abd247e19484d3064924762d785d490bb081c112885d0ba9246e07e80d281ff03fc204845a923316ec12b49178a8a07c42be490f83ae07340c242bd8d4a19e20c9c19300d6033415e82648327064c48749158a6e1562489c3e90e21244624784a88cdb19b41a5490f8576098a486c5a3047d0b0616082c300d521be10d886e921706541344909875a0f12466c2ab119923de079826504d203dc47b490783d601aa43ac09d045520f6362870510ea20f411449058b7e17041ae490388620a242f549018bee23fe43e86aa91fb0adc15c806a912f225c34548fb855208fa47cc221043e005a47bc1d100d523d60a0818291e7149425448f18a2e12a2477c14903f2061a476c36f06da179a475c28d045123a62de85e691cf0c8c2d283d691cb16bc28485d491c716d42eb48e1847e237e2c4826491bb0f7438748db84fe08a246cc69d0d65235e46887ae91ab0c3c25548d382d2086c12048d18906127a467c2b50b46180245ec8bd002d2336156806a919705b4462c8c50562090e2c78242919305a410d823a918f072c07b806a918b0ac411d463d83de05b40c246318c6218f2461c1ef00d5230634b86838d5e1a0a45fc13f045122f617882f3067922ee10a822891730a0c11448b787d21ffa45ac3af078922ce19184c28c771aa431d48a581422292458c283045522be0fa814902fd22b629285e8915705243a748a9842608a23dec7bd002d229e2cb83c2914b0ec404948a3861e136419e46858d4a1a12450c60d0f59227e0a8822e913b08042bb489b840215f244cc4950b39225e35c8694912b0a7c2fb48938a7214cc448c05d069618d4354866c911f0d6c21c488d847a090408080be91170be41e34889884e0f12443c5bd0bd122161d683d69107216c34b488190fa1a5243fc217014208aa347c6a50d1d21f635c86b690f71a3c35286bc90f3170c2ce48778916133425f4875842e085400b487381f6023405e4871887e17ca437c21d002d21b61088171047a130c262849103b2153a435c6310ca521a61d683d090cf0ad430148658d721aaa34fc69f0b0d218e38383e70fa918b602e862d0c712186089811b00d5217e100818090bb18bc358485b8d5e1ab242cc1510459215e35c868a8cab1ae432a48558256125a429c0df01ba011c06380c50c57000c02e86270d5218d2314c0030c5618a2428c651109f1a7434346618c621982426c421085e0d72425c41d08520d72424c05f00c20b22423c003069618a4351866e908b0a0c2f4464f86b610ea317c62f0c9d210e2da85d48c9318cc353864890830524114483f8b8a171c1ae483d827e053c00b483b89a205c40c2435986b2005a0b0c1610a7212d241cc3e307de1f5241bc3e307e21c3a41ac3e307de1f543fd8833861e0f0a418c2470df9) (ReplayFast.packedGroup 6 0xfc4376c3ef0e0d1ba61e983d50b4a0c82372c48d0b390886110821f06ad1b861b9836f07911b7601e807e8db7163c46f46d9919a01ac06682608dab087c13444c58b260f1a260c4c10b161312369c0130d6d1b462d3886c832709ec0c9406980c601a200bc6f1002d1b2e37487268d931bcc38246c78d8a1b4a354c6cf0d511a9e36886a68d4b1b2c35246b78dc21ef2351c6e50d451a8637786a08d3b1b1c34e469b8dda1a6a349c6f50d251a4636486908cf71b6433d466d8b821faa32fc3810d6d0d7636e835c86531b6c336402f805e197a179c03b05e50c9e1c08328864b0e04192432187020c9a176c37905da0c821aec6d506b9005600a835c8017002c1ae401380260d7200bc7cb002d1c9e3e180168e0b1f3400b46d38e0a005a354c77b002d1a9e3d080168d4b1d7c00b46a38f82005a350c7c9002d1a7639380168d371f1c00b46938f9e005a348c743002d19ee3dc80168cdb1eec00b465f8da6005a1abc357002d0bce179801685eb0bd400b434f869e005a178c2f1002d0bde17b80168c97197c32546438d46190a334c6a30cd1198e354866c80071aa4001463f8d4e18fa323c6630c8d161e352858689c31a7427046718d3a1a6a31bc69d0d21161e350858689c31a4c27043fb8cf60fea1b2c67106c9017631b805c8d5f26bc35748e18016257a0c9c219032501a603488f6906b0fa441a484b85ee212a439c21911c1215626d899c8fd70ebc4c446b98c1624fa35bc2f3123d058e018816282cb00c40b2430785d60c1a224c37b08910c161758304864300cc190439386ee0e4a345c385134919fe15f89ca8cb30e1449243a58706253218cc2f10631010e01a804286ff0dfc1d243a786fe0e9a05fc037017d02f601b80bc818300dc060454d870a15320bac03902e9116e1c1845a86370bc418d454f870a153a329c2f710a9125e17b849688bb0e0c22e432985e60ca2192c2f3064915461c28550864f0bcc193464583a626820c8c0351321038e071895481ff0e0c07f4125806e21ca058c9b5034602c44e1824f07d60fa41ee870b12761bdc38289b10cf21bfc3838417013627342d482070b6a238c4b486ab0d6a1ae433186590d161adc3298999026a049414a82e70c3a1c5c4c380bb0fd6061c0bf84d909a6057c38989cf0e2904962da825704b2265c2fa84df024a070406280c906f60644224867f0c89274615a861305cd273e29b84b5890612d24e6c2b50c2a0b9a4e1c9b504de270c49d40cf8b4a0c8c25e40b1936a099c1dc8223050a093c49d82df0e16033c05849cb8b46172430440b1850a0ac415980b11381270e15482de8c4f062448c40038c4e000a058c04d01d603b404380d901620d6c004814b034206ca493c03d02fd033e14280cf1199065e0cb81b48187238c06186b504b21976331865c920f1ae432c48c780f2231a430c1f7120d21762c2849c84bf02e411f40cf809a097c07680eb004e033c058469f8d721a7a219c5cb04c5097e13d80eb04be06ca133c43304ce244a41fc43f07a1099e49d885d136a07d4133467987ba0fb438746078b5202ec11f44738b2a180a1aac40107fa180a133c6790ba20ee41338437107e17c42398355049e1aac35a86f70d8a1bfc38286b90cc6026c103868b0d6e194c11281350c0e0b9c089886102da05fc1f583dd0e0e1c3c2d487ea8c0f093c38286c50b5e19e42e883b904ce10dc30e871707d60f74383870f130e16a405d87eb0c0e061c0bf871509b2057c29b84b509061c4a239c6790ba20ee421b826f08e520fe33c85d1077210dc41f89690c2a168c173846909da180c0b68595047911ce16f847305c120fe33c85d10772099c21b861d05ce11a44b485a3107e180c01b8595047d19e615482b5052a17441dc8267086e10441aa86ab0d621ae435286b70cf225a42d785f5132e10fc4e5892707d60f741f687070e1e1bdc38b80410b52026c29b89c30e29249e08d861d124d272e4e0824f0d89217649d89b1136a07d4142811905be0a1408c8411052a093c4e682070b6a238c35586b90cb2096412b80c30312272c2da80e9037206cc04a84f7026a21724e6c2a90dfd272e026870b0d8a27024e4c24f0e01271e15a881c93770fac3ca49b987da1c1a33fc65f0cfd1e7e2d2887688770fb436243d98a8e18021e9c3d30b1a0f621aac41111c61e7c1a6c5af0bad099e1a6835508750986133859504c125f6200840304c91abe4dc86ae9277091412786fc863b0bc418e491387da1be2437c0db087520fe234811b10c223f42a2860488670fb441f84330e0221bc4db490f803e12aa47cc31f137521be0d1871b12260e7430e84110b5e175c35586b90d6e1c2c36287050ba2088c26d82010afa1abc298841f0802100c2fa829505ce0b84430829303a6243c135803f11f11fae020803f00d621bc373c16d04791abe2be857f06e6138c1ae443387da1c5c1f68433136d1ab614a86398a6217d2219c3dd082220fc49d85d1077218e41f4880909a6169419189c508660ffe1ff83fd07a118e619585050bb61ab435786970d561ae435b83dd07d2141437387eb103a205c2d78638927720fc1f6845f0656104428285db0d5a1abc34b86ab0d721adc38d86c30e1216bc1ee870f0c72181c38a46398a6e17cc2fa85590ab603c403781dd00ba18e432f867f0cee11241a283928c0f)) (q (ReplayFast.packedGroup 6 0x130c0ff81ef154d22ce05c83b507a900d60b884d3006a22ca4a7c4d9129d00d62cc858b02e2134c01a4aaf89b2129a556c50103ba156a497c30f09b224ba509c4cd14252aae28885e8955314144114aa78b322a8a552c63d02da07bc552801d03010c9601d8324954b0184021863c95472704303806a830701d40218182857708640b682bb04792a8611e8a9f8b360f4254ec1390a02248a01ec1ff007a061a54dc90914020f0a54cc24f04921d6254bc009003628d4014818709560724245817491ff23fc4364a95892605ac25f488d80222232549c241020208f2428c501027221444914a9182720892059c0b30ab12a3e50586f8951b0ec4545859b04592a2e09f814f05e928a61e383c505f21044514849a95130f1c1e2836d06352a1e01b803904812a1614a8966950705b4162823c94e313fc4fb8a6694bb060400e8184911b086c44649678436259a4c2c17104811b66282891c811b023452e4035806a08f40c28041138103ee10c82a904e208fc11e816d02d229c40fa81ff00d61b6407d8985033921c619180cf10e20f42540c03f02a6061a53fc13f029e1a4a45fc215117d29f60518a7694f713fc4fc4a798b86084c13c826494eb1c8414789ef8f8629d410a86a913de29de0a7822e94eb1c843e18229045604fc4f74a738502270a520c4ff1482299a538c27114920b7a537c6bb10b6174a536c3c5078602841784035806a00e40c24a6b85520b82534c2b70a8a1802533c4ff124502de10e89c1016e01aa1c2c385070617fa532c06b11fa0b9c07c860294c7138c2a84a6184120a7c11a40b7816e08fa52fc041030d297607d80be897712ec190495b887e256a3dec5af0a6e24744fc86ab05a61ef24c6c21b05e501d60c080750305026e04d80970e191ee62d7898c8cdf0874337472b8916054c0a082f30985090e39587b88477090c11d494b81e6252a52dc1d103aa04ca4ebc5c70b42275a52cc14711750ede1db8087081d278624289e094af093c37f497f92fe239252ac59f14a9199629f88ce8c4b1894332830494ab152c15b860094a716841e84a5182e2169c11e4a4f837a06cc28781a0949304545244a4d8a7a12440674a4b8a7a124425f4a49821e01aa523c2b50b460b8c17084730cb1291626d857c948713fc48e479b8e7e14243cd4a418d0e247251fc103017922260538888947b1aec341849a941b13fc50649558fd614dc4aa4a3b91fe265a239c0f501f211ca4a1c9430bb528e629d8535112128de43e8996946b006c0138182946713fc4bd4a31875a20ca517c8ff123928b629b8972945710fc4344a298d0e176a513c339144b0be424d4a2384fe218a239c473047d23ae1eb83d10206021405e45b9829223aa2dbc5b70b7128861d683c2888314dc3f585f90b6e11022dcc5b91121287e0ed855c839b15fc2ba81cd0aa127ae280855a912f170421085ea8167225c25940af815e001c05948c3943e27ac4e0810f11860b8250fc115143b07fc1744a1b81f2117250cc317004e12ba50bc28312e1285610a888c942308b44c18217042a2842509c48b098523c626b88f094230c5c1784a0f8b0e1ac2096c1cf025a0672499c20312652836460849a9417052410982750451282601380ac940f084411e48fb843223ea502c39d0681280e1e183c5140300a418d49ff898a0db433949fd8436087417849fb861e12ac2cb83c68e470a0439148818be622042ac49f9923a220e441855a93ef213c35985d48887110c2f949f58baa220c2ac49f383fa09fc17449f18e3e0a1439d49ef8e42028c35449ed81720ed44734893842208b21c8c55f0ab60e441c5889293d7270417149e9876e085c2ce49e78a6217ca4f2c0a3013a1ada4f1c53f0b8a17fa3f7c37d06f2120424584b30fdd27861a584870c51277e2d3849302e612fa46dc15711b5277614f85f493b70fcc3e949d985be181c46c490d856a243238ec28104fe1c723e2c2170d511bae3f687c50dd622424ebc3b30b39261e174898705c5275610786288c67156c2af81c50c660e4a3fac7f5002a002c00986c88da71f9436947bb8b8216fc385800b0f75274e28b85e6854f1cec29385150d490a9615382a50c691eee38585bf0b821eea4e6c09d01461b1a4e5c283051e1c924e1c211045526be307861b1039228645087b6934b0ddc1be855c93430bd417b859c933b14942f6499186fa0dec2f949898b760a8429d85f4930f0acc0f94969887e257e29b85f289f313e4242849c887b0c2c21e49559102156a4a6c5bf0a2217b2369c00b0da524fe14785ea8f930ba417182b311b11e9e3d387c88f73002c3dc492585360a7402e47658a461444352c7650d49247e271854c91ef021405f48df8f02005400580130d512306460855a90eb004400480ac90db16ec3f54863842208a2404c1cd0a991fae29b85f48faf120c25b412b825616723e7c3870abd1f3614387cb8a3e17ba220c441088a2242352c0150026002c35247c9802a004c00586a68f8f08540a182288f87085c43a47c1864612f42cb83d08f7b21f42fa47bb802a004c36347b9802a004c34e46d3802a1b4a315c18b0c550c6625584a906de0c623d0c1f505bd1dee0ca843300291d7e36383e70d451d0e36583f10d8d1c9e41b880907ce1c42382c77d07e61bf237ac86307ca0fcc38746f38de21c441f987d68de3) (q (ReplayFast.packedGroup 6 0x84c14c86fd05a60a54454813502a21c4c47285090d6a1ac43238685034e248c0c4871504c205c40464b53829204fc0a78690951f0a5c54786fe9223051c4884b518f8613d412886fe8f87094438c44f5842613d20a1c28b045208ac3e18027028629a25a7c27502ae08a25a6ca93126605fa5a5c8bf045e08ac0a78149042e1a425a4c2110b712d1e09f814f0d8d03fe2d480fe968b0a3c45f89cc8f9f1a643e74b4387561a7a59dcb3b0d7d066628a819903692d062868b0e967f149c2f64b3d93621ff258dc3f116352bde2468af6965313342554b2387de1e8a585c22d02a22c8a574cb29045d17e61be837b0bf12b0e09f8ac281fb098c07e8268942b0dbc29545b7942a16dc2fa40fd81fa035254fc58f153d2b262108ae8804b009418d470b84261c2a292c52516150cd6544802b078d096e19a8196844305a44b3848f1502019612d813280c714dc1104039806e00e4031806514ca2b2416549a7934e257a59dc63714590f861f087fa967306240994b37861e135419b4b35827a05fc0f581f700d52cce0b6817e966304fc0a786ca965f000c3208162965b04fc0a786a6965704fc0a786b6965304fc0a786a295df2994577823a9617170c58546398b7618e2593c27d13392c962e185e8964708b40a78a8881ff08741da80b901fe024a590c1710422124c09f8a8086770074015833a963f028405489a0963b0fac3864b15962a180a509c3ef0fa523862cc817111c2284a58dc9b10e192c662178b0e915b0a1c4564b0f801600545874b178b8a171c00a43d98b8a0f6258ac45900d5056618b815909592c4e1e3801f151123ce0a688f296230c2c2554b0f80261b1a586c00b0026005434d4b0b84fa17a241dc93310752c2618883c6960f15d403e857691eb05a447a4b058dca2b9a441c8830ba9238626688e09607216c1a644bf87e61f72193c4c7064e12fa580c3f30fbd276e1f689da95ff0fb43fd4afd87da201a57dc60f0b7a291a57cc3ed0ff9230e14488c281f703ec01c8aa695ef14442564af58b3205c42618a5d13192bce47583c695e317143724ae9885e2ba2509c171131a284a577c16d00d52bb61da859c931b08744c64aeb8016004c00a86a295d3004c00580150d952b9e18b831515cb0d74571c013002a0bc2570c013002a002c3504adf891e167256ec08501552b6e2a084cf0ae92b3e00a867a948f291c4674a65806e00e411d4a3f875a29941eb44f3947e0f42166c4f30265013e166804e806b0b3401a49bf859a26fa55bc2cd159d2a8e1668ab692970b344a540fb859a03ea05bc2cd016d29261668aa291870b3446149d9859a29223e4c2cd0f9124ce166893293830b344ec4987859a261a005c2cd0015004e166801291b30b3446c4015859a00524dec2cd1381231e16688c692bb0b344de42c1859a0b0247ec2cd11f907ce16681f290970b3442548cd859a2332368c2cd0da101ae166806a81ff03fc1ea472b8e56257256bc4cd15ad2b661e18029078928061e183c511da280256bc48b0e5623840c14ad580ee01f40c24ad3880e1672568c30f07952b2610c82408a6b084450b44e18c8624921c0c53509c10b361c082cc94e707d40584a098a6e27e24cfc1e30a0a27e2281c1351125106628184190bb5230628285d485570aac132408d847a023411d486182a223c241fc58b02651c2e13c822a87030e0438547e5829208ba1c1c0a714e50e061c0838307ce0fb43f247e98506218c50489c28fcb1fa43f287818b5221a2166c2cd0f011b5626b815110bd13d613c8228859b0924385422183c606ee28088c1153906c65648922809f088413d800f032a013c166899f118e04f40d881bb019a13d2166c27b032a013c1668260844309ec0078009044206540278015059a1b52317c6510c5e213c35889588ef7099c3d444f586e603aa0c9c85710fa28b44af831f107d013e0078009044209ec02781930ef50b3606681b1801e21844cf4193832a003c004822104f6087c027804d002a233416084950daa172c07e8193059a296c0ec81b109e92b3e293851500292b3627f84a095970c4405283c6921717a41b985ea911f0d4c447422184f603442e68221121527be06d89ee959314dc4604ac78afa0dac2bb42e584020b923e2c2150f892b16109822a9587053c3544ac18b22180a55fc20105d11b562e586d49507142c254443389d210ca540ca93047a04cc0e882ca94d326841ac83570b9d29961d6886911d6040c5448007017928e6290850f0fe9269621085e68c6700c4319494f801e253a239c5a308e518ce4d2863290e316944384391934a0e421c2c38514c928561be8a38816f003405b462585d618924a7c01114291dee10f877a91c3253c470472b899a1caa446c00f111911ce1638472828b144c0a2492783ee249a526c4d9150127c63098a6893cb168c541443d8a3210f2034c05f00d119be2d4866e935f133c526471d8e3a27c2450c0a713c91f364d788a08cbf18643e644bb807212ea193c03b0cbd0c8601d8326832f00ec1904145828a065a53ec28114f92af601383c695770c3c1e34ab98a2a17a2512ca2507852ade20d8423002929f63e188bf14fa1a4a155c2ab04d204a40ce4ab582e2169c5094ab383fe297a558c52503792a9e15482190479249e0a58926811b16a4046403589a6169c0b88323006a) (ReplayFast.packedGroup 6 0xc443af4b5f81f22d7a5c5c1290de600e42f886c50e4e16941d6832311ce21a4081845b080e0ff45408af5042a16724ebc8bf13ad2e261f1870e81df0a8c12c80ef0bed2e1e1f58a390e192c961398b249633108458c4b678d8e085c1164af7842221624ebc985045503fe1d88b6701fd268657b89d7095a148c4d04b2d87e21c024e4cb2d054327243ae41c18542095c0e085f4956f17bc2f585c1156d2e161a8835b0a552e0e2e185ea97030d441ad852e965b028459641b18a0206c25bfc3e70f552df621283c29543215c43e89cf145a1fac4af815f063e0a5421f8aa096f705a447b4b6d96da218a07fc0ff0e4d256628489588f37175c2ed85b50f3504ae58b812a96f303d405f438f82a2135c0c3438987120e3c2db4b7787ce20425bac3e7101d2dce1f3874a96e30f9c3c24b6f87ce1fea5b6c87f16a52dae0b88a510b32130a12fc21d04bd2da627f87fe8cdb115c336463980ea18e40c04b67884a2a0254bcae7152d2d960a0818096c70dcc2964aa983c60784554855a96c30ecc22b83d496bf101422e4b5d874224aa5adc5a300d625742a5860096b303dc16448418a3213542ba44ef842221020e9c4ef03a615325abc35d002626825aac7370856206a371c7e70dc522460ab81b48f7f053c44946e38f7e1b8c4484b4f89de04b24c8c9910b5e1fca106c20d031a24625a6c5170bd12b3e2e58ace966b16fc5864b298ede0c8c3b4493f851e24fc4f7c9ef0bdd00e601c870c964f0f943fd4b21936e1c3258dc5e5125d21e62d4887893f70c3c26c8151095627ec2c58591091e2c7a572cad907860c245724af58b2e124c5404acf89d209a251cc5930b7e170451c47cb851a1f2a564c13912fd2a5e28c84a6951f02a405086ca8b9b17345734a8782be273a53cca7907892a0e43f80a90d912a0656c8a6c94f30f0c56c809f05e122260538a8d111129d605480a1002d22861178229042a22824bfc50912fd29962468a8294bf170c5934a3d80560bc251ccae70785281604f80a50d8d27be28e87ba93d7120c51449e18e1602845a34985815202843634143829e050a019c033006212da278c5a7130904c62788131092d268600580151341273653a87589077133441d4221828208822fcc36906d617ba2dbc5f90b6d088610d82209383086c5404965950e2d324adca6513810bbe17789e0924b169c59048f982a62a5a47bc00f166923ce2c78af4833309f40cc48f189162ca2470c58f11c123be14089ee916716a445948a988be2c6a425c42515910f662cf83d88fcb0a0c45f451f84fe1f921b8c51f147100961b880248f8b08443e2483b891623ca3ebc3eb0ec11f065a486fa8da300dc05d806a8c770fb438b463983d601aa31ac4cd091612a2270c7eb090628f214cc15110c5079e272849683bf14dc27f85af123a290414e89f50d56079c0ef837710ae21f44e785f50062048c14c84e08abb004c0058ace824f049c0b2450785d60bbc24d44e189c2058a1dec25100710c76476831c8757136c499830702da0602183c4db1266297c03542d582d20602169ca3503050af62d287c0807300e441841e183c627aa0a1c13f0d91043608681e105ad032e18f8964807326c42f882d1049a1bec0a1871901961c5415e85a7042205c45498241047a00e430b84d110760b5449988f714ba1c2c165806100860e741d540cb82861c6412686fb042226c418387170c2e032c38981510a2e212c47840cb9362050c38c824d0df6084418387170c2e032c2f882d109060fac38384db073a19e42d4803905aa057c0b4816d05a60cfc502831f05f212dc346868f0d061af4468849b026a13dc5a886390ae90eae01c823d152624cc03581d90af90c1e12686fb0e3216e437c80cb1362117c29b81e3060e1c4c0a88b51045216ec436828f12aa1b0435f86f709ee141c33086370ce20b5c2ae810d07ba0fac383839309b219d4254866909020bb4259430783c614044aa81b10b7604d45a84143849a1bec2f882d102861c542d3817100720c1c38b84d105aa19e2183c5f10aa60af61f5870709a61b4419186788287093437d80cb02860af438b42d3807e010416986c6857b16bc10889b10be20ee416886790b5200e41f5870709b60b540b482bd0e26054411689cd07561bdc056841712b622ca15ec4db057a0b562d48211152619bc4998b4703010af61ce84db0b52174410885f102be05a40b682bd0a121be44778a0b007e010453482d380d6114c45942bd8906247435586b110ae1a1425b88f90935050e2d7824d0df6084406585f105a21fac35d885b0cf216a401c85af0ba217c43de85d70a0a13fc20b86f90e261bdc5a78142853b14dc53d40cb819604a612686fa81970a6437e80cb052e0a54108829d0dfe1c6438582790b8629e40138263010e04a4363429d81960a5c37f84f50e310a6e47285090d0e248a06ec14f0d39032e2d78a8f05320a5c14a86ff0dfa084c16982770dee105c2eb86b10d0a032c09a81510e2614244918a510e29032e2d782970dfe2a3c16982770dee105c2eb86b1057a1ad431886ab10ae084c06580950459032e14c86fd0e121b0c16a829d05360a5c14a80df01ba011c0248045124a18d433386690c76032c1de83dd0cf20fac2d4830705da08f40af81710fae1c521d5c01b00522812065c3f90756032a169c2970dfe)))) (q (q (ReplayFast.packedGroup 6 0xb043b5872713621ff41d6881b0e9a1c444a887990b6a230435582490f0e05a42d48a070326271a572c4d9091e1c4446a8af895c713644b04ae194da0f1256dc81b0baa16d43cc821304da08aa40bc4d3102d2b5e2d1881c959f120c564485582e2080442a89bd12892b061b6836906812ae624782f6956b122c2ce46cb9282085410b86ca9547165c2564a958a8217fa40dc81b0f5a2a3612887109037206c160876b05061f9459e894b90fe1b2c59881aa8c4f170c13986270552255c17181ef1295264e18f84b29097212c57248c98a2224ba356c2b31191194e30c89928593124c2a8821b0b390b061278710839718042ff8577160e041416081cb12ba0b220e4c8fd0c05033616f8265019a26fa0b9c1730ca61ab411e40fd85c6072407a807900d5013e0088195009e03f24bcc37312f104be1248716800b001409748c3800a230a3a8c0050ea11bbe00286ee933b00144ce4a8b800a2b8a07fc00501fd28f60028a3c934300144d04a73800a29ca31cc0050c7123ce00288f293f700144fd4a79800a29e2473c00511cd0c1e00283069503001454043ab800a0eaa536c005151929a60028afa948f00145234a63800a2c7a01ac005006929560028a68929700144a54a51800a2a2a525c00514d929260028a48870b00141c249d9800a27624fec00513f91f2600287c8926700144994a11800a28424c3c005130d236600288d885e3001417842f7800a0bda1abc00506ad22f600288bc86b300141ac42f5800a0bd21a7c005069d1ba600286e88163001405849bd800a26f2463c005118d2576002895c8583001416048fd800a23f232cc0050cb107ce00281f2874b00141d248cd800a2332035c00500d526fe00289be93db05ac26049df96d2200a45cc595135e22e435349af84a21b1a404c279170513ce27983d68e87001436382f105ea0fb43a18b7d0d6d1a862a282b70c0912c625886a08c6b12c44044131896204c20e9c4b103a500ae31a802a933b2e3c0154889896222224a2cba70055247e258891e91e72d6c01548f196d600aa3cfc79f0055239e57a802a857b0af401548e1952a00aa0f3c4b103cd13c6278802a914b29440154895956a00aa41dc83b005521de478802a84b712c412d487190ee00aa430c8e1005520a6479802a87b30f64015482795b600aa193c32700551cae395802a903f2b5c0154035806a00aa40bc8710055203652a802a839b12c40e640cf819e00aa400c9af00551b3e525802a8d8b27b4015465393be00aa2d5c9450055169e473802a82df05bc015416b82d600aa0b9c17300550c8e191802a8a87150c015454b8a9600aa2a3c547005514f629e802a8927124c015417182e200aa2cfc59f005516962d2802a89a3134401544cd899a00aa269c4d3005515462d3802a8997132c01544cf899e00aa2a6c4b10a9905d62588174898f131c01544c1898200aa261c4c3005512f625e802a8a83150401544dd8962194a24bc4b1092d1246248802a8917122c015432189620c82264c4b10aa110ee25884dc832f12c40cb403b899200aa01bc4b10b55003e2858574801b183c4a34005800a092436240058d9e2034400800f000a003401b843b0d6d00de01d8037110920362d48801801e0014006875e8d0f1a1c426476f8b6a230238ac12d011900ae38a802b049e1dba3edc5a30b7a0ad430786028f630aa410c82628f3b0a1c55c478b850e26723a8c2e305d2081446646ef8b4223f458a46a18742018426d857d14c62d72313c27314d513d60b48b64880f182c4744383891a2182199c21711490ab62dd8894805700ac38a42ab8b162b02015c02b04921e2a071c2130e1613d415680e3159e0aaa0e3c14f035702a4117419d8356071c0ce412f85d20b8c15989be805700ac40683e70e2900ae400812f005602a405088bf0d4104be01580a901421a841d687150b520844113812f14420fc440b8aa3092a0e0c2ce412f8e2a04bc18487da825f00ac05480a10d420eb42d487b104220ccc41482b515c2281c097859c86670be43d8827f0ea20a0c413826d0f3a00ac11380a901421a842d48211080e0ccc40f44078be20eb42d4848f061e16740cb8869080e173c1c1c16905990cce28488e50d561ac44838685093605a44b384810b0a04cc14a862680570eb43d8838304221bbc4e1822d078e0f1413f802b06da015419980b9027e28f2199c5a9047e22144de82d905b6065c198833300fd1ec638a82510f6120065d4880090cb096443285d495c3171c2e28ae097570fb401c4ba987da1c523edc3f30fb50e0627f849a831f16ec0c78380807b054c01e4ba789a223cc5284ba5882a2a22315c5bb04b2246406280c70c55019603287149747085c0508b0a95c70c441848ae29743010419c4b9f953224ec37d4b9d9732086c0994b9b8f560f9c3804b998b2e12545724b9796e61be25cac2510e350d761ae80150016004c17882f5078527762dd89dc9727021c1324b9184ee1c922e6c5cb0b992e2e50785d8951314142ed49d78cce19d2444c5c904c6074c3004065971600e416885f10d8a093412386fb0dfa084444489d70b4e019457b87bf045a2a345448149168e04fc1e283c7061203fc20d8b0f05221244492c5cb0b3901960b8821114a22614113849300ca24925c7c5a5075a167410a8a80971b0f141e583ad0762) (ReplayFast.packedGroup 6 0x114423a4347874a11d21a1c4550c090ca6191833681670e7419b405b842213340a88971114a05c416c818080af015c3b5405991ce1694191880107fe2a2a02bc78710ca1fcc1a483470686016c02c805706f60df41bb80b31256185430e87f70fe216bc4c8879911021afc3b184f70a0a13fc31b87470dd61fbc46d8157042e08542568317065102ce059893c887b0e74225832310022a2c19b40b3816610f43f688650fe61eb43f887e708a21fdc4c886bb1182216c3d2870904fe23943a347ad816621943f9843d0fda13fc3d687f708a21f9a21ec0b3087a1fc43f187d10fce0c3c3a687990ec621943f983ad146211441e384230fee02a4050881b0f5a0ca424684f7028e12b221ec0b312960c3c26a89310e9a206c21188a708791d361fe8405078502ce059894a8dc7054453240b38dc602cc2d5839d061e135423a89310836206a371c7ed13c6120c4328349068e0d0c02d805900ae1d3434786bd13221fdc53787d107ca065c37183ad14a529be43289e30fda120c3a6868f0d7a26443fb80b30b560e7423a812b0836206c29f8605118e29124f1c8650fe602cc2d589e3099e0e7423a812b0822106c40d86af0a7a231c2ba860509ee1fdc2d78a6f1321278e3e880b30b560d241a3834300b6016402b83e50dc616944f18a8d875a2a6a4f1c0b30b5621943f984110836206c4f187f713222c0c35d45ab8732108c23a40b381661f9a1bcc1510b5502ce3cc87630fe221943f98349068e0d0c02d805900ae23043d283790b1e16942d087f701661eb4375850511b61d1a1bcc7f10f321d8c1d68349068e0d0c02d805900ae21a4546819701661bac518830f0846106c1e3881b015202842468329042a051c37284e7095902ce43287f306fa0de41bb80b2951b0c8c4a54a7386460f4203dc47900f611d2527c5a108a2278a50ac84b102a14342f349c78bd617bc55b85bf147228524d8c4290bdd26ae2128475073a145c2b28a010b1a17fa4c9c39d0afd1dfe1f784248e132afc089811b0e1207cc12482e1137a1dfa432c86512971f8c3e8493d8f321d8a3f3c7e707ce1c22432c86512571e94460c2510e11223e249816b0ff9219643287990ec60a0c3c388730ed5222622885fe90e72054433c4250bd521963c3861a908301ac0f985430af9209e2da8864838316ec0e040ef8b7603ba350c2d114e500c60188b2e8c470d4454b40ed81ee03b21cbc3971081187e30986a088bf117c30f411f88be047a21cc45f087110d622f84348c43117c310447d88be188a1d3c45f074d116e22f845a886f117c21b412b88fa04aa23bc477025511ee23d812a88f311e4095447588ea04aa23fc47f0255046e08d812a822304440954113822604aa225c44b0255107e20f812a883b1074095441b883604aa237c46f025511c6238812a87370e6c09543a3874604aa235c46b02550e7e1cf812a873b0e74095446988d204aa232c4650255114e229812a88db11b4095445588aa04aa227c44f02551136226812a88a31144095446788ce04aa1ccc3990255108e211812a885710ac0954429885204aa1cac39502551846308812a884f109c0954117822e04aa216c42d0255187630e812a884b109409546178c2e04aa306c60d0255185630a812a82330464095461b8c3604aa40ec53d1279206e00a801300160ca240cc035106d20562c985bf0b82212a3fec5a50646130a3b5c76b0e111f8e1f987088f5b0dec1be83770b5e2202059c4ff090602ca3ccc24f0e111e1e1f887088ed70fb43f1474d86f20df42594431886229e2398c24f049a1c02388c011001202aa160c21104fe08aa0fbc1f703d601aa095c12b05821dac38889b1049209443fe87870dde1eb2393c071149d1bce0fa827f05c11bbe0d1827f16d91b2e13f87c681db03d4079887281d3169419188ea8187081c2da80ed01d2104406146ad84320afc2d1888882571c4409588c088b31544553412b8e222be4160876b02561cc4053828106aa252a095c12b10361d34284881509ee1e64160876b09ae2444365412b8f321c4440c812b0402135c27a89c6825720643cc82c10ed62054095881d08b217f609f816b09a2217a22cc81b123a1ac434287990e22248c09a82490e4e1bcc3c383ab01761ab2095c12b10290d5610a813f045904ae3cc861305821dac40c82150022206c06d85d10e4e1bcc1d685a102561bbc1e1841106aa10e41cb8373104e120c2fe84590c0a180c29885ad0bb2216c1e8868d132511663cc861308b207cc49545fd8b42184c15a82b903e602f42bd85fd07a90d562d0835516c20ad415c80bc8ddf16841d6861300220f041848b1713e216743778b9900be115c5b08867017904ae10a83c7061204ac11646cb8f320b043b5815109ae2b942cc86ca90330b043b58a8f1036036c38885d10e4e1bcc5c683ad111e0f1c1888a8b05e20ff445989c68f330b043b5874d10362064282879915ae04d44d587fd151e2cc40a883b1102a2a343d68adb0d621a144458acc93af0d8418289d707252b5e3888af915ae1e64160876b15cb2a3c1164ad785821dac3888211138f09243c344c78a62131a3ccc6f305821dac0088b3105821dac10a881b0e9a206428287110f32092412887870f5a05a45598181137a076c11e88a514122b5a3cccae5102a206438884d30f32230612887ac8f33)) (q (ReplayFast.packedGroup 6 0x3e42c48437081d12c6254857703ae1a2a02dc05b0e190d26226876480b703b412882490f52016c3c140ed8f0e03b41a4870d04921e0c108885509e205c426887d310be2cac05c8b2688e7107421486d286d3044c229812a86931c34076834906d21dfc3d482490f0608444e889e508e601ac454811a86d31c34076820104a21ea21a4c70d0f321f4c076820306920d8612487828407080c2584349900e1e643e987ff090603b4010874911521dfc3d48201137a06841738349022604d41d54349850625fc402432f89b6245a17fc4db04021aba130c47906d204aa0fec4290bcd067609d82ff093d03b6076818880d3084c17082e3137e01a407985cb04c2254445f819c837309b415781a081db06e43cb81fd065e0aa453582e301da26fa197c7a903fa06e43cb852104260afc35688a483fb06e43cb826d0f0d06e645481b910061ffc01087490a0207f43c38283100a16d43b786ab0d621a144608783042222942418a67093604ec09b832f03b60b9c089811b0e1a01ac4f2893c865f1b7c4bd8883053a0d841978531100e18943028451121a020422a80be83fb06e43ff8787100600843a48283100a16d43b786ab1296074615a8188837322a43c381a1031206d64de811b0009031e06380c90fe1068617082e3022626fa0abc35b0869008601084f702ae2014146852682af0084505815704221e1c46d872713bd055e0ab8782831323043c14157848e1ea413f802109ee052437981f501ca0ba207bc28d110d00863c381a10692055c010880281cb06f40da807101ed00860fe827f0292147c0de89f3004201c4072805082af07d413f82e105d20a541a48993100a09fc50587970b6a175435586b1120e1a140ab807111fa03dc4bb889082af06f40dc813502ae06243ff885d04ad06861a4835314161dfc0d087a881ef03dc42341a184fe052437981f5036a074436581a093270a341a485278bd217bc2df85c10da622a421443498692201414685270a2a1b4c2e085eb115210724c8c49d1246120429e4349869223043c1815714461e1a4c3c599042e085457186b686931c340a483490f520924511878292ef201c50587970b6a290c355894b8e1a24f6403824907ce276c3c187fb117700d445cc5a915410d261a48521912a201a1a4c52106e60dac45c87fb11520d22290c5210ba214a436984e30b8a091c3c185a30bfe22ec495c8b90ff522ee45484508a530d441ad85288a4323043c185211176201c2e3878704fe291a45dca0b12561c9e0fc814904fe261c37988bb137a0ac4393492b912a1ea2460c2490e19224644887fe91730f9c38648ab8226046c03548a7889611d244ac2510071220604989d290cb0e8c09548538506024c5a645218a42143c369484783a201aa420c4db132520d62d084510c05206e499857c9003142c28c86d28d83154436047f9883a10a420647f78c3a046c08988408fe70ebc20d8832887b0eb42d2832307a2133c21e453d842215442ce400f8a7a003a3b2c59f1529199e2d283ad14e50d2e141822e860b0c14333834a801b16f4006462991ce26721e4c4230836237a1b6c62900b9024e049836d07921ea42df85c1081a1d942c887f3136518ae03084c90af50db63fc836d079209340a88bab0ecd015e02b862a8fe3015c42342ef80ae0bba324c0570c91110602b8440854b015c152466380ae198a316c0570c590d2e02b834a80bb015c02e47d180ae214a1cdc39b08fd0f861cc847e81271fc43e883e10eca164404987f386162aba049c5dd0fe60f2404987d70ecd1fce3b2859109ae08044bb84a681270f2404987f3048a1df23f9c3eb0f59024e1b6815302820d3c1e480930fba0fac40147e7912a05c4337832481271fe4144836d026a0f242de85c10b7e170c2d685890b2616543f387f3052a0acc15880d70a9e024c360c17110e1024e3f586c110d6089404a809301721bd23f9c25f0de91f461e4876506da17042df85910da6004c00a800b147a2abc1f5867a87c31fc41b6815302820d3c3b287ef079216443f983e1094e0c2c50943e189b205e43e887d30cde0f823f9c76507d21fba3f8c15106d91fbe30d89b08fdb046c4de476586da17043f681510ec91fb629187ec8bbf0a0c431436d8bbe0db42e085bf0d4a16443b284ad06161d841e483eb0ecd0db61b687ed849e1eea1b6c5910a4612b41b6824f06162e1c38347e7840e26ec3cb47e3849a1d9a3e8c7670f5b09143c147a58fa61e661f9870c8bbf0f242ca82290506177c3c3c7a90eff094438645df8b2a08a414185910bbe148c256830b07921fe43b5cbab1365177e2e085bf0026005400588b8881b1e9c0098015001626ba1e4c5df079216fc2e08ae70b221034253476381b602aa2efc77f14710f262df85c115ce164c3b183c9085e004c00a800b0bbd1d8e2c885bf0b822b9c20684ad0ed605043b1476b8b7e1704009842f14711d8e2c885bf0b822b9c20684ad004e177e26c867a881b177c51c4339873e0ce2202c40515a5102e205840d0b391d1e02087068e1316841dfc45107a10d560a888fd03fe0adc15a803d00ea061c0ba807300ee08541aa88bf091e244416e84ab06320dbc1e083bf162e11fc2ce85a110691bae5598706874b0544455437d822601aa1bdc39f023604aa1bbc211027e05a44b38a93137a26fc020817e8693) (q (ReplayFast.packedGroup 6 0x2e8a3e6c2d10e1a1c3c37d85a9075a0f5c449886901762614228896702ae0b2c47282550bc72d4437d45e1939a1e3a08bc5bb04b2083406341118222045a270c5e30bc213843d7874b061e2b4441989c915451d2e3a587a28bbb0544508457b842e0d62270c5e30e621d7457087310eba15ec2ee85e3014202a438086a709c21ecc1f8861689c3015c280870104921de43a082c907e20f9c1e187cd0f560be42dd85a9150a1382428c1e5124120be1278a050eaf050424741cf946220da066c1cf0552086406647558b7e2aaa3a9c5a9111d1d3e09c84a08e970fcc380473d88a220d41bd88fc8df30a0c30d84250b7e17aa02bc6f900ae092439e43ff87fe2422034c26d00d11d2614187458c3621ca39fc31101520f1a391c8ab08f211fc22a87228e77184452746918c860172256c48b095612b401d852c824b0494374406f8ab601bc2ac45d9887e11da105c20b168516c604985ea89bb0a0c4e143a58c3a0b8c1d282e080af244c02b40fd81fa0b821d2c11303e5073e3d8821913b2073c26e40578bb2015c39d82110df20e9421b8b72874b015c39d85d90d221d140ff80410b621d3c1d2882e8b6317640ff806100ae1cec3a485b105061d54136873f0b6a084442888a50df20fc41f38825105a1d2c3ab8753075a16a444848518bb21d2402b873b04220ad415489bd0eae1cfc2dd885105060b743aa8b97075a16a434887450f3e27ec101874f0ea6224642681930d55214602b88508f3f05c4269879e8c931874420406f80de1922430c55102e2218411e488f84362b7a443c61b10cd21764528a870479214e4df88248c3f184c30f88ab08f5199630985c50cc912d60af84b502e1071625984b7038a058a428c7490b621cea423c5930e830eb41d8858d04222944116888d14c51a461f986f88cb7134c447448f891e0f7a2ecc74104a21be22d8c8bf0b62270a248c491124916c643f80a90d2114ce2d8853311050fe621085c1075e28021fbc421126d015e12786f8808b011c022820900ad0fd61fa825907ee0fe45c543f58cb6241c2c386ab07ea1762417c4d9030d209630a8824905b1874412c8ab05cd201e4de82dd040508fe2cd858d07620eb45bc823e86fb186c403837d05cd047e1438ab081eb0a242f082e701ea2de408f80d30896103a409c4250789201e08d861b05cd20060bf801b003e0f1a3f8cad915ba0f1236dc08d0db51fa647f876e8fc308ec1738b79023603d4003801102ba05fc1d580428f6f0b9c170811905250b3624a82cd0b391e7e15989bd137e266a3ccc5230a22004a3c9c13512451b763b38bab0ee91a1e24184ff0b6a1a1c24d41eb83d62cca33fc1d30b46182433f85c512c5008e01186dc8f23081c42847658c3a21944de4057841a015a3acc02913f91c261d687088e4f0ec417a4723873e01aa373c0e702391b3e1cf847e8d971f74357c3f30e2d18ee31d88028d5b0e7423f42e58c3a0b92349c21304da25c2345c68b04da2e42345c7230f2519de0448b928c9f054c5714625891612a22bdc27905061e4a1a7c0a101520d3a0aac7c702a915d61f485278c36149a0dac201036a187417041b58c3a06d20aac87f0d3a05540d5455f8eb223bc39045358c3a227222cc17108b11306266811b0fee044c1ce806b0a8605bc260879f064907ee10b8aec809707ec02581bc8a4b166c10b84f28a43055c3ba44dd855202344ab43df89b223521b3c52514be1884212435580222a020abcb950f6e29f40ab8367105d055e3db835504221c6c29085350bbe0a0c3f288070fd2270c4b5808b010a13c42af83df102616a42ce81e709ba17b41a981568abf0a0c3e68527836a06821b3c7b712ea149c1b3882c886f16a44de86e714910d9e30e83550e360fb43f083e7100e0e74409843706d20d9c2aac2270755149e1aa82110e36149c3ab850507da1f841f38807102627ec1d685a9006a20941bb8483145202a405086928a4f0d5438d86ef15f91486141843689630e7435743678e361f841f88367073a106c17f443790fe22fc53f81ab0d250d9e1f383c5075a204a1b1c42715c10d563c882490e350d0e30e89f285570e1c2aa8a2683a313440b886ce820f10942f340ed8ece093c38640b389b602ca043c9330af5016e3f180218f0e03b401088050126251c14185e90a2222a423940219152021c401805b00421d24076815112a21e5c3b786b30ce21aac43e85b50a0a041c0e8880705560e1c2af855903b614c41a1807b11fa18121a1c45108d61fec17383e511fa0e7c3e942ab88ea114449541d18a6e257c2ac843f070e11d2083c0ed010e200c02d80210e9205444a887970ede0d5439686b30ce21ad431886ab10fa141436f841103a2201c29b8989141221b42ac89dd03b6079414a82a30f060b9c3168af7020e19dc04a870d01be0fcc1b1839283a3074401085d1010e03b402d815106aa193c5b1834305ce11a438682ab12da276a1a1c635068626fa1aac28102a2228208bc11700d5021e0438786840b129c1b38574810f03b402d8087100e08140a884d704020b9c15b835505720c1a102c0ed010e201c10284d71152044c035861f08d6245a102c20500e60e3a043c7a501da17c40a884d70f0e1b5410084b11002214c02d8203130e29343868971045a092414080ad010e022c3c18085137a0eac173823f0226) (ReplayFast.packedGroup 6 0xafc37f82c5052a168c1188703090606dc38c85b50d0e29c442680190d56241c42b8199096e14e40918031041e1a7c0418258836f16f430685ff025614c448f81d3118e01c44b981b710ae015c34a81e080fb01040c3807d0681077e0b884d300e9066638b884d09fe29c402086ab110604d442b81db096a05fa0a6c41d0299056e434870c82af1464102414d88522c3a098c4cf019d04a60ad84cb12c103fe2de81fa80cb0c8c10881710cb6134c2318ad50cde01d419d86c680c7143428e840c804b009409440618b7e1eec58c8928804b009401c85f100c210bc2128b190f7620dc1f783ad0e0e1cfc12386fd0f8a16a42ce8495130a03fc3a1406180c61c5c01c8061106e0fbc1d687071502085409f82470dfa16a40b48a930755018601280630e2e019401c85f105a2185c3e5893f1102015c3898131048e1bf40308815073a080c3a08475023a113c50a406180ca00e41dc870707ca0182098c47f0d5a0e6454686f4804b1c64031871700ca00e42f882d1004a1c4c12386fd026202cc1d685a9078e04a44c28221117d04c626b830f062e0c5438386f5032e0fbc2d48869110a112c05c8b0f0d8e050453240259062018c38b814d0a12015c0fc8039004a04c437a402580c61c5c0a6850900ae07e401c80250263136c0948149112606040b48984804b16a401c83ad00c61c5c0a6850900ae07e427b8065093217c41688197110a0664012824d0df605242778157112606dc13a8239130a04c44e0419980ca053438383ef0b5200e40cb888510d2112c2848057025216a401c83ad029208440ab83c7144208e44c28423059a2c3a0a6c065090616bc03187170072093437d85d50d561ac4123887d0d0a1bf424e849b042204d417c8893130a05a405985a9047a2a4c14a83ab0bee065c51540b38dea0c8441b80b280c701940318719029a077c389414d80c600e40328719048e1bf429b899f00ae17c4168824d0df609942778af70b1208844c2406380ca154c01c80630dfe0a5c43686bf0ce20664389814d01262282132c21115ee27ec3a0889d1309066629b82d103c2091c02b86fd0e621f02031c55300ca00e42f882d10b860d9c38982470dfa018c1328621033217ac2f185e880c709e413e86fb00c6015a132c4af00ca0d9c38982470dfa00e4168826503c6015c5a4812884cb170c44884f70432120c29b855b12aa1a5c14a868304c6099421983f70e290d9e2a982d1007217c41b3805703c605342578065048e1bf420482790251102610c84250b8622444a684f70a46255420682951072099437a819708121e022f1c4e516310fde2128891167e13dc28a840d09360be41fb44af8b761bfc2d7871900720b4439885e313c21bea0a6c71711821c6401c806507de14dc383899f061e136402b814d095e13dc3de48c18be20b443108039118220dc1f783ad0e0e20cc58d8b18918316c43aa8b189143109401c82d10e62091c37d86fd0e8220cc540889d8ea61bd228dc51b00ad226611489c90455224621285ec90f31c044a886fe90e7094437d485387fa04aa41cc3af1065124e00a800b00260bca0e4c6150b8e11340e442f789260bda40fcaff0e1d1e4e0a680568487090c2148b5484871fd421682428eeb14142ad4431873a184423a436983261bea198c209053e24620c9c3f103260cc430d82510eb90cc61f883e70ed20fb43b383f30ec2064c198836908611b961ce88a714290cc640a84250bce13dc3b486e50eea28c43b68a2105f20eb418f8b290662120c23a849b08961a0450a8857145a1dc2218c4251442242440a83ad07a22214475844b0fe21d64425889908611b962128a210b4211443068869066211d20c9c3f30ec20fb43b383e70ed20fc4128875d03261dd430a873d0b8a171c35284231251064e1f6876707ce1da41d683f30ec20fc40c9876d061e1fcc41983c7084e108c352848d125e193c27380ab01121b941b4c5a91531064e3b982510eba0fb43b383e70ed20eb41f9876107e2207c0c987710c3a0e741b481f30f2613dc3244793923a2a6435883ab0d0a1e4a0c9c5af14861aac54c85a90325207e1f3876907e61d84128875d006a2a623e6c7e702e2207a3d8c45510a51e2e217865284df09bc02b45df882211e22bac41108fd118e4ae823c854b19a402e400380060a920e4c37b0391037e23180de81bb22fc06e437589ee14042f4812d850e015a06ac0d50e6e1ccc1ba812c88170a7c3f44375819a1c7c27f86f707ce0fb41f9872f0e5a1ca42d483ad06ee00d439f84830d3a028451440d581aa04b6096872081bb21fc06e81ab0d3904b612486f6823f0fcc39440d585a2033438f87e50bbe272c06e887f0aea1cb2066c24f0ded023629382190552170c3d88957019a02341ba811f025a0d4c1ad8511129a123421a80d5125e20e21bac5c30f62116429381310331035615482190b86255c06685a90c0e097c20580d4833308644548837075a21e208fc78b03ea053408f837504320aa44ab80cd033225f416f80f30026035221dc1070b7e170420642d38a12210a0abc21112ce26145854061848e09341288705032e1264439870d0e1e1bec2d483ad0422224c43480a9130a10fc228844b02d2259c0ab82cd05a60a54587843b0732108c4b28191008611fc03086170f9a28ec38c48738e1a1c3c37d8b47075a))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c30785bd040219944f884db13a22c641c28ab3047e057401383c4808f09cc046403196320fa43864029804a1c6c2de82d10ba21cc437d80290dfe2d4413c870b057e19dc5a34029803220dc012871b05a21cc437d801900520194376402985a21cc437d8b4900ae009438d85bd003200a409a8151027e2d1c38980ff0cde0fbc24b81e702be05e40bb870709d600c438b860b039500c624181e30a02248c34287cf006100a601482d10e621bec12a80250e3616f4108801911262d1445483ef0e82261405087070b3a125448d8b190cda2e62014c2d10e621bec00c89670052097c5a386c7112602a44544029906e0066112809b008e1bf402489050e36038c14187010052006441a80f7052d011e112809b01c60a0c10240298b4620c200cc2250136038c14187010092241438d80f5048e1bf410882c5003200a45788ab5029a15342f385ff0a4611345874029844a026c071828f05061c0412386fd01ee2bdc43a81510e1a012448282110e36165c04586c70052268433c4019844a026c07182830e02091c37e80f70e1a26dc112809b01c60a0c38082470dfa012438d895d01ee1c3438980470102224c147887501161b1c00d802900322572040c211026a2d1c1f580910e0e09041cf804102f2020a023c0c700ae03d438b87130a02012438d82250136038c1418701052a091c37e895d00da08440f182790dfe0a3c37b89050d861c0c2ce8085045a04d45a3899101021a24330864705ae069c0d4810903160634023836c810b089404d80e3044e0214014801b044a026c07182830e02091c37e80f70e1a012438d895d07d61c1c00cc01906710216112809b01c60a3c1418701048e1bf407b8875044e1c34024871b12ba0844482831d0d8e021427881e7092e179c27583eb0bfe1c1c2328019174103de112809b0422031c024890501ea109408387410b3a139407b852b11da1b84510894f130903de3a08af7111e2612071c2250092241438d85e90bd6219c0a6870d09c6038c2ff84510cf1038e2d088dc818f089402489050e36026c07b828d0a2a05342f54049844a026c01287010506149c112809b004a1c04141827d0e2603d438b86fd03420a540638411085210b4212814d0f761bdc386879d0bd20dd402b80e309c6139437f8049026a0c5411483eb0b1e166c10b86790e0e13cc074831f167621b2024c5bb0d861c0c17786810d121a140e0887d0c8e0c0402485f50352155c1b242ef87d61c1c49184d3019e19e2063c0250e02089404d828303420a543f2827d0e2603d438b86c30e06251c40485ef062e16542d687bb0dfe13dc2dc822b04520d7c2fc836f0412015c4c28b45168e1c3437b808107d61c1c0e084f91246128424e84d30606160c24382ef0652045c06384130e1e197422383fa838308243408689120e21f4323825901de070402280c90b6e07940d44317826a089404d87010506251c2ca8228862b089404d8701050604d411742258c1a186c38d81fb804a1c0204dc6fb0e62089449d88c30c4e0c5c2f3809b0e26148c28881fb161d08e63cf886083f707ec33c86f510721c320fdc44b076622cc20784790226034a04dc225062e179c27b873104720a1c02b893b0c4e1bfc46186f701ea1c5c24c8139170a026c3c8899902e21544326865110fa213c24e81fb090216041b5847f08ea044c08d82db087e23cc577871b08ba0f3c26385f283f724ec2a881710e2e14ac27184e5119e1c6c2dd8327062a00d4546870c8137025404d81fb12120f2c2c683b10dea0c444468742862f1cc411c893b0c4e1bfc46186f7044a03d438b85950b26024c3dd8713050e015c0fd8791114a0b6c1cd89bc852f19e438642258e6208942f28238844b10b437b84290f761cc40a6879d00ae109404d870d164a1bfc33c893b040e03d438b82970e3616ec18a8225026a04e4389848d095213644db4315927616a4326887d07d61c1c01a8aa112be1fac389843f052a123432788b312ce1b1a14bc4510fb509f62d88755029907ee04a8813013506de1ce84cf0fed03d60cc871b004a1c040db8617110207ec37d893b01ea09f2132c8070f3d03d60cc871b004a1c04100826504e6185c0db81fb0cbe044c08d82db052e2bbc2ca859b043a179c32980f5168109f60cc871b004a1c040db865f0c2e07ec44086fb127609f423f42978402046c16d88ab086e05b43f0427d8402185c1d1839d137a0b9c1be894508d605b40cb87e104eb2a7c21b42658c2e06dc2f7851d0f7617aa11cc527127507ee4a3828313dd06de0a6850d03321c6c01287010c2e08044208425164106660cc81fb084a0534386873b0d721c3c1ce81b683f7185c0fd851d0a1a2c3c22684750a3a1434587844d0b7a185c1d185650bfe18142d188fd041f1bf4102c2470e0107ee30b88e88333185c0fd81990a1a23a20ccc1fb0c2e06642d18995080e1bf4587856d048e113430f87008333185c2de81fb040a17fc2b0810703321c32102c61708a2113422a870f161e1474102856910820f9438342058732021a0fdc4250e1a053439d870f09b606de1ed870683330fac218870682470544588408382be05c4241803113522342018c68110ae12dc18f833e80332574020831f073e077c19084511166006438984d9068223d418988bc80330ad438082c707561c5c4ae81df073e) (ReplayFast.packedGroup 6 0xfb40cc405b80b61ea2043c50d0a7e185c22a80870a1a1194203436d883a10a4575436585ea0bcc1ee83bf0d450d7e3ae877b0f6900762cc801d121d0a8e05380c280bb1dbc355887d10ae14143f489890a6e2824151808b03ca01721a4c3ad15750cee1a481d0865f030c3938a78825f04bc06141d186be1c6a0aac4270185046608c80c2823f046c43240f78c260e7419782ff0e45037630d810681ab187419d83a4819b085456f40c38dee0fc41ba80cd0e3e035439c86f704921c840618211056a209410080f681ab0dd406e861d0e6a035408f873281ab0dd424c80d481bb0f2c39b8155023e1ccc1b286b10d0a1aac43e850906ea033438f80d50dee1cd412482010e420374449813512460db426881d106e214d456381a081bb09243908375040224d439680cd0e3e037405080a9044e1a740b4818107e6136c394411f926a1cb4066871f02a21bdc124872115ee0284054869d091e047a0aac375019a1c7c49a872d0e3a05521b2c509126a1cb41ba80cd0e3e0b444218364879724d43968375019a1c7c14180dc86eb0dd439243a1929e0e121cdc60d020d0e16128898486fb0eb42d3437584a21bda1b8c5af0a62150c2fa829510590db62d289390e5d0dae11c87cc86cf084407b43658d1603721afc24f0a410d2e10084d7154a20b21a1c55103a10c6e1e18ad906360d441cc85ab143611fa19dc8cd02361d42194c1d505cd0c761f68804862f1c1c1f687d2862b135c5324311862210941e143078aa208443a082c91322298c28142ef84221bf2160c23f0f050a4e0a480fb04510a4605480a114a9026e39383c680af026c02b41a383462e12146c1a309c10a2e0d187b6850f068c256415582aa015a0acc15900ad03960728056850b0b0402b404f809e015a0fbc1f700ad09fe377805684fb1bcc02b427b8f8e015a13cc1a3170109560d1879a84832dec02b423f89de015a112c63900ad08160d18b4e840720ec02b41f99692015a0fac8f700ad07b628f805683d70dc402b4145828a015a0f4c92700ad079e3e48056839f27cc02b41cb8f42015a0e0c8d900ad02c60588056837b068c32241b3915e015a026c04d00ad06b60d68056835f07b402b4055834601520d4c1a30a59069e28980568343068c297419f834614aa0cac19500ad066e0fa805680a7068c029418d8346067a0aec1a302b906160de805682f3068c148417783460a4a0b3c50f00ad058e0d780568297052c02b413d827a015a0a6c1f900ad05260a48056825f0a1402b40ff84f6015a07ec28b00ad03ee13f805681eb0aa455388fb04da03f2071c5a11111005e31d812f0f1a03ec071859b04360874357801716121f72071c0e3025e1e3407a88a50f3e1b2a07ac0f50c761abc3ee80e3025e1e3407d84dd0dde27ec536882b00ae20844d689ea81f71c5c07d84be81eb03d43b840fb81c604bc3c6863b0e2e093c3b88a7506ee16a45ba40f78c2a0ad44f287b109d903d6127871681c71ecc1288716818f1a8402b40c38422279205bca0b00ad026e04988ac812312540b3819b026502360d98056804f093412283e307e20fbc1f487070e021c3441b86fd0b5200d40148719011a1bfc07d88fb05520aec55386f7017602e43688967082a26fc3638a4d0e26009c183871709fe176c359884f0c6e2a7406340278622010405c80bb043216a401487190296009c0bc8057079613141a0833d159e254c13583a1079e19fc38d408d87e2091437e88370b5200a438c83ef0e0e0934380803507d21c341f185b501361bdc20a898f0d561ad4358885710d61a140618713090602dc02b808d0122031c09a814b14e2266424f86c70e2e025417c88b309b60f2c56083fd0871031e383870100ae023404881f5006a120c2d481eb02fe061c0af84b509b612dc38b831f05da13fc29c82ab110a19ac4a186d10c9601b40f440c3875a1c1c1118abb09b202543888999012204d431e83df0dd61664524409b848a1bf42d480290e3216d41268701006a0eb404d8057016e1c4c4178aba816f142409c89f71245026e1d68285011a281404d8437022a01344ad82950185026e10e8acb05e20f1a048c03f00821b1c10e8436811b16a410d896702d210dc159804111ed022e334864305da058c25c40858686015a041c0210ecd020621283ad0dc9019614189c71501018620d87a680bf168c0144047803222a401486fd008e012e14187e510fe26145a3834a808f091437d4029803222a400c80290dda00644648b19039d00a60148701008e1bfc00c871300ca1c6c2dd80830e0e012c4de89671032017c0af816d016e1b1c01f831100c21c5c100861909b60b9c0c3823f157901864e788370d1e0eb436886bd134d017e4de8967140e08f411d86fb0b360874363803f0622017c38b883701020f1c3688057004e07aa02fc20109b62972025c0830e0e00a438081ff0082012c0b884d30309012e014870100ca020c38380850e2e01040ff805f008e1bfc38d85bb00321c4c41b8aa100c21a0434a808b09ee140402b828716f617b4210845b11661b1c0a5804a811714dc4918559026a11840bf85f310f612d2042c61904062152041c3ef0031019600c86ed00521c0453482830df61c4c1438057056a011c37f801900ca1c5c040c967106e00d41d6825f0f221b1c04a8b0880cb0ad44b38a69050e)) (q (ReplayFast.packedGroup 6 0x3424682510f4601943ef81510bba0c541e087dd09560004266400d8dea00342d48080801b012412887a3001a0fc44ed805d002a106c2ae80650dea0eb40448491049e0da45858291027e019a044c7d900ca1f7c12887a3001a07441f889db00ba1bd40cb8869087e114c2348467049e0da400087dd010a07cc47282e70d560a5451b404984a21e8c1f889db00ba109c03286f5075a02240cb886907ae28fc229846908ce0124108821905ce0b8c0bb81c0811316542cc89db0dea0eb4044405d80ba0202045c44b024a103a02ec0150dea276c1d683f1011601740e88709162e065c164405d8116048437a85a9046201943ef801513b60eb41f386d7049e0da454683c3111e17343ca825114b21e8c07d81690f9a017436a87dc81171bd42d4801513b60eb41f88a8d12122b641e18a8114f21d6433d87f111662214225855d01162c12032c0150dea276c1d683f1084a2a344848ad90786024c124877d0b5227f43a98b050e86112c1db4015802a09443d1401593b61bd41d683f1011e1f64211835306a200340e880150fbe093c1b48a8107860be4032850911ca1ac4342813f12a2173c4b7862880cb276c1f886f5049e0da421183ad150203ec13d401593b61bd41d683f108460d4400a861b00ca0f0a047c4231291019603280868117276c0cb85a5075a16542738a8d010e2b645258147122212ec1664089849e0da429e808184921c12033c16b059901260808237011e02f2006c3f307e2185400684510092276c384819700ce020420d84230ab9020630a807b08f223f4455854b0c09019e2e2854701c501261f8800d08a2168430a83ed009207242c985c507a2016c2498423049e020a02dc475072a0d74369400d810e02241f386f500c60fc430a800d0836108c2128aeb01022042006c0630dea016c1f886150e46019c00685c7089a0ebc45a840f06aa029c069400d801a1bd4031808b151500361f3800d10220fc430a86f50e46018c4c583c30b2620344f88001101d022e1f3800d10220fc430a86f500c602061ec8001010102261f382b504921e1202dc3f100b6021e1278368810303dc4074011814202a435140018446000400880808003088c00080890101000611183e707e60fc4000808181020742000c5d10be216bc29b808701f6141450485d5011607940ee86ab0002122442b887d0966257c3f582ed01e20a92043c9c310fe02a41a7835906ae0bcc393875f06ba16a4043846707a10226111801107ce0fcc12487850efa0eb439f86a90f8a02844fd822d0f1204d4520401186d2004404b824915862544044409782420f9c1f983f1011708c429b85af04fe141450489f50baa07940ee86ab10ae21f4045895f0fd619d433e80f107260d14224408982420f9c1f982490d9a1ddc45f805d01f5021e05080a905e60eb4475821101ea0a42040c36907da0fc430a808301020eb42d08709032e012439f81c90b8a2a2c51083c70846028458b82f28103154c1f383f104920d9c3c2405b8c2a06e2024c6150e7900de02d81d1009200dc4ed8015083a185c1ce88a7006e016c0e88063009100e604c80970ecd00de30b8015083a22042e08039128e016c4438903075e0d6c043839d01021ab41888475116a1fc4089811b05b606dc38880ab092e02242028aef006d021e30b8015083a22041fc40398072006403cc25116fd018e1f68b6e807300e400a841d089617041d9840f0c2e11e407085ea8073005420e844b0b820ecc207861708f203cc03d811c802b185c00a80630072109421d81070bde0e64043811f00f203e20ccc16b026503e623a867301f21b9a08fc01500c6185c01c842507c210ea043c617002a018c01c843b0732021c0cc4039802a021c30b8039081a0e6408f819989a215fa08fc015007210343fc861703e20e641a383e08073005402d81d1010e047c0cc803881cf23844f685a50649021e02d80150c2e039c4408425039a021c36e824b0031021e30b805b03a2220421280870f5107360738617002a22041c187f881cf016c30b80e7073a073421286ad142a11d40408b5e839b073430b802107da00620e6c05b002a185c0e683530a1a10ec1b241cd81ce0e7402d80150c2e103428e84db03990d960cc87e30f510c6e40a810681cf016c0e880150c2e065c1b2840d0ff214744ca85ef06ea00e4083859306da0c6c484888507c2039c3f8436d802a0d94206851d0c2e1fe42f7828f06d90dd600a805b03a20ee43b5436d8732147402d87f90c2e0f8423a80f9126618ac08e436580b6074430b83530a1a10ec3b580398f52276c01c419983a2021e1f68048802b016c0e88617002a14342df80dd0092021c4ed411f8c2e0e74267881c810f08044204015802a185c04382830bd217bc3f78595085a10940058013015a08aa043c369049e006200ac51d002a002c009874280b7021c02d8429080d016e02d811f0b7a021c1cd819906ca16841b683dd0da50d962de805b023e021c1cd86d30016005400983648333021c203411f810e107420340878a3a016c2de8617010e047c4d58431083a11cc00a800b00260f741b285a10d45047e228844d002a002c0098aeb05ea0f7442586d2810f147402d808708a2113457583e50ab9021e2de86171356276c00c405b8a7e185c043860500b6047c47e405b8c2e16f4286839b00b6) (q (ReplayFast.packedGroup 6 0x3ac1eb81550486004c35282670d6d026e1af80e31392026a059c37309a2142c24581430a36008c01b8103030e06040b581bd0c3a0494143801f05e202cc00941bd89a2061c01b857d073a0a1c00f8178828702ac203833b068a1012081c50b09a2008c1b98201126615c40798383068a101c1db40f3824a02cc46f82470f4d02ce20d8787077a1c02011c373006e008c0598343047205342b386c1034102ce081803701e6008c1b980b30a36142c20684010806106c1eb878706be084411480db0286142c28d84d70ace13d40c081bd02da09ac1e582be8167040c01b80f300460dcc27b841102f602cc20681a10802106c0a68787046e14c42b08563030205b425a83cb0d1a0b2c34183af05fa0b1c1d58316846f1e1c0a1c237112a26d2059c483006e050c39884f709ce138c2728369042208dc2d785d30d621a1424d841305f21e1c0598847134508de055840e82f71c4c12887ae82f315f40c383a30085040e079837308ce0ff4232840d0686138c11b857d12660414081845304760c840bd833f02f108de07984db02f31bd400681fb012d050e3e187b481e7008c2088037040206d40798143052a08dc0bc843f04eb003438c8a3b069908e62688171030105e60da802302860b6c3b241438402187413482e7105a046c089846902da23141d5817f032e010c0038275017d03ce30e81428047008c30e820101e6050e15a82e7105a11a41ab839881e7008c0da816304020dcc01b80f30342054425281430aa208e40b887e70e55050e26b81b50402187401b82d905ce0d2c145811b08e20cdc10c8437064103ce01181b502c6187409a80370a160d0c08f824f01e60fb404140f3806e04d401181b502c6142c1a1811f049e138c100861d09ee10440a1834d0d621a14491876d034e211c09f822701e60d620a1c023036a080430e80370ee6211c09f8227028603ce0bc856d01e505e6100861d0afa136c19a411f8e320a6c3894023826a0dcc01b841f08361034285834302ce008c06987b505361eba011c2cb0156142c27384e302ce0e6c1db82c5058e1194234809700d624cc0bc888d00460574108811e883f0dcc01b878706be05240a881a109ce138c20980ab05960edc04b867888270ef44da440f85960eda1afc0e306bd0b664de82b105b20e8c1e5857c88130b2c15a83ae8367136c36a81a103da06440d94407868a16441888305080b124c25e43958fae020a1bec37d072a199a1fdc3f1008d0cf6127871284d308044a241958496064a061c04d0185038615f839a81a30cf419b8041074d013e0708195009e034413443f9854a0afc0e843f7875a25e4546439582060f3a186c395061a0d021fac39f00fd05e64998a4481b7036c0bc43e181b610d20bbc0db087103ae06d8176815b036c056405581b60152029c0db00a5014606d805081af036c06b40af81b602ba061c0eb018503f607e80c287b710b406143d98856030a1ebc41f0185043e08780c2809b013406140a5814a030a051c0a30185045608a80c284e309c4061428f851e030a144c28901850a0614080c2813f027c061409d813a030a068c0d101850f562f8845e859f17c416743cf8be2116a1e5c5f109910f062f8854e877f17c422e41d18c1207421dbc5ff03a10ebe30181d0873718040e843998c0a07421c1c45503a10dd630a81d086db151c0e843678a920742161c2c303a10ae615c81d0856f0adc0e842c5858a0742163c2c703a10d9622b81d086c7152c0e842af855e074215ac2b503a10d5e2a281d086ab15040e842bf857e07421a9c61303a10d462fd81d0868f183c0e843458b3e0742188c5c703a10c162e281d085d716840e842cb8b460742152c5c903a105ce10d8172852316cc1fa427789f614ca033c2dd00cd09965368b0a84bf0bac1824237856a0992110c5010e9d07c62c78524839b16bc2fa41c98aa223c20e0c3b11745063e27e818e81030524040404f843e013a094c48b025100ee1008648801f00ec00741bf89ae1b8a072c8c701c906e63938a4a80cb123403240f1883a03c20d3c0a90f7d049e0df812682b316a412f414784222292092c251024900361f9800c822304443da412389b2048a090c5950b12164c05080a90e021a9c092894f02d22a4c0a38b23024104961248778824316242ca83ad017605645858ba3024202a4353808f162e04920acc5951132205439f81470ce627fc1168363083605243d385cb02f1051e2ca88990b1216444e480a10d4e05a44b382cd0266296c12e818d00d601040fa4121875a02ec2ca88990b1216445858ba3139202a4353816912ce0b3452d825d02420b2c035842308a217ec03d41258e021cc4124875d0ef227ec5d18af70152226411086a68243164c3d384011405047e3a0894f14c62c2a08ec34f0dc1044601b801681ff1eac422876881f3044406140f7889a074205dc5a90176114c1ea405f84a200940e8805f106103d630681d081e72a045d1841b096103c630d85c1128d038e126887281c303fc06140d584ee030a069c251004902ae30881d0814f1fcc187839d09aa2cdc49884930c46165c0474099941e175204bc45103a102262ca8980810f0fb43ff408181f6066c0464067937a0b641d1857e80cb069c0ac405d84da0352024c1b30336258c04640158e0e0036043801507e2276c02e841b0aba) (ReplayFast.packedGroup 6 0x6b44498205070a05a44b388d3129e2a4c04b81410da207d4020819100ee096c09583510591013612380ba80471e1c1f6801901761e1c1f68087009a093410e86fb07d60c5c08382eb012e02cc10888b3040a09bc5a3806b075601b41cf81df0082005c06a8023018503560f1848304220fb410e83eb0a121b0c38180f901aa11dc37f841105a616d434389430d6229c4180830307760e4c09b858713aa19d2011c2a50045030e20b8087090614240f18a8912861aac35a86b10d66215c33086850ce2126c55483010a620aac0e8831f052a12dc16b810d021218ca046c8830b022832026c787020e025c0268017029a02ac027c16700c1013605d878707da021c08380b30aa6038c0a4821104de08140fb806b02be03f407c804d1696061404680a3013a14a427486c7161e013c1ec80d90185057e1f6821d09fe105c2ed80610d561ac402081df10ae1a140bf84830936057c17c84b7063e0ce20b3c39d05fe2102083c81f07ba1e1a05dc0bb0e0202cc16582a9020e03d41f682a10f0d041e05d823d07720b0c4828037084a041c0d18b9b012e059c12083f6858708f415480b3059602ec150cb9b012e22cc15081a70422226435380db057e259a154c23d02aa02cc380824f0eba0a8c42383c484df0b1c303420585960812120c4e300b508661f687868207025c17582a502ce08641d740bb847a0a840a480b3034e224c423826f014204840a080bb02061a9c0fb82f70476096c120426f834e224c165894f01421a9a102c16d040908f64da878681c314c4070421d80321c62070c2a501c1013e152804e84330764161806a817f0aa413781cb043222aa002c08905aa00140cd89bf01d60e0c152840881130ad41ba82cb022622ac0b688cb047a022410e8409012e02fa17fc00708e90b96165837502320ad41738201137e0e0c1d783990b2a0c1431a88a485bb1ab4006421f82320abc13882e483cf165c3fe417b852a21b43cf40cf89ca138c067404f843e013a0a7c3230b4a134c26184bd02de138c1e04087810e0cf43b6411d8b822692043c17b0f5e0b744118283029e03c430d8087108a1fbc59a408782f61ebc16e8823029e1c4c078811d161a1be4043411d82f61ebc16e8823029e186c14187130fca242c2c9811d010d06ae0f387ed0355053e45b817b0f5e0b744118283029d095607d826d04a90b7616e871284c7080404841d3854a0e6413183af03a60d1216ec08702f61ebc17f83f1029e187416e882104921e24000814686771e7c0a342ff84920fc40bd87af0f12084400683ed07ce1ffc40585a9075a10dc01a837706f60e7c0008a8108960bfc41041af822a01aa0d5c2e105c606bc455414f90fe22fc0a781ab0d350cd608d8a1c858b068c1f0422581760eaa0a7c14f027e1a6a102c2c50479035606a82a5057e0fe41318205047905ee168817a835b0524108823f11260e140b4823b044a06b441f8a9286530c141d742f3842a085c17882f30422166c2c78af30ebd0c9604b83ae832b166c16883ed0f0e065410b8215135e1cfc00642fd89160d1431281a906da0c1417ac4bd02ce0c9216ac2b506ea0b9a15dc3b50c9e0bd210cc21902da1b6c15d429b917e2a0a143c2a307890096006802484d70fc40fd4243917e0e1211dc13f05a908ae10980d5045508de1f88718841f001c2bb846f0af1075600681fa837b1eac1f381fa8367104c3c341a180c21e920c3c3ed0efd05f62c98311060a124c04b82eb07a1059e04b82eb076d050604b82eb10d1038616580e0820708444d1409b801a1c62030c9db136d008e06d8228800f0dcc01b8023000e15842b184e30ace159403081410302075c01b80b301ce22ac048885310dd0216455808480c3008c5cf400786e600dc003809b00c202f4011809b006e0dcc003806105a2040c01b861d00c105060a881a10291026e003809b00460dcc01b80b30c3a08040a088ab08e215f426b81b30342075413e4141817a080430e803705ce02140d084d702a21b540bc81d5001205d2073c41b07920924587400780460dcc01b835b173e02cc30e82010122001c437409182320a041744007804602cc100861d173e039c00384e909ca059c1b98155038201541ac8215027e05e409980910ada05f441688ab00fe04ac082806a81e70ae415b806a81cf02cc05ec4db073a187444d400781ce136c01180b30136065c073856f0ad6001c01180f3022611a405e83d30de903ce17482e70282002401181750a160d6c1b9803701e50506285835b00460dcc01b81d501e72e7c140814f10de08dc0bf40e78012026c01180e70c3a08042be8a5d08e20ca40ba40e7804602ce092820e8137008c04d861d028202aa04dc0b309ce0d6c04d84d100460dcc01b80f3037a15cc238839d01ce0504174818706b22e7c14081c110dd061e5cf8281029e21bc0c38237815229b458941bd89a215f41008141824a07ea079c4d1068a0edc1cd8465020a206a059c4d106e602cc05584070676050c005801305ed02ce04d803706e606840a684d1004602cc0c0816f01e60b4430e88ab0afa02141ce837302070504081841b0792091435241418f1e09143b94103872a091413387828167008c0a48b9e80c30d7c0718060813713441b980370a36142c059815102a612940a0809b05a2187410084c105d20b9c2be83a3119a)))) (q (q (ReplayFast.packedGroup 6 0x21f442b8907082a0fbc2848483124600cc283849b026a0be44a889830dfe1c1c04a898509b608ec37e829f055a011406f408180421864402407b908e08442d4807b045a0f1c09a82f911ad01ee1088899034e028411386a70756259c08088d280970fc401c83e90e1a0164025871880e7082414f833100e6277202dc3f10072016c014405983f6000201cc36900720164043800100e2174456780170e622e7c0da845901d501c601c807080e7137c08b405986d2000404380590b5e2b3c47286ab10fa005c3988b9f0aa20804268817102e608e452e815c80e3093c10e4059802e00040698027006e08743da861d023200dc1f6880502aa0b72014c26b0001008e175831106ca0eba000c00107e200a402c802301f6000445481ed117e2612018c149033603ec13e82e9055e03cc072807100e6020427480488047008c03d803100b2000437884d307c60fc4454870f0cce196c19183ad06ca2a044e281768133082406282348113043c0d74031810e008c02c848300520b440008031002e140403d8237174a10541f883ef115220dc35586b50d621acc38186c30e0e0bac1d6890710ae18c434286711452299c4288095130a028409a813706ee13cc43c86fd063e16d41048161096e1f44119810b0522095c0d2839080f70004014805907e2016e14083e90e1a0a8c43f8b47045d00c61f883530062120c38c8509082a0fbc45488370bb61c1c17583ad0d56136c5148857130a0ddc09f88eb0196217a018c281006207fc4df80f3021e0b8a018c28105c201ec1744023920a00a402c8283068e242c42280010062067c02d802307e2012a018c347120a211428683f1068e2414018894680f70454079405b85061f9402d88b114ee15ea02dc09d01460d6202cc0010073009c1b44029805200e437880008073000404380e30072016c02c85530a020fc4004847d0e3201ec12388a90d661bf433880f903c2038406d40598002021c071805b002e002402c8509046d016626d80890f0e02641a2835511c20e1402c409981121e1c2418237016620dc07c8211108e28a4137855481130ee4454400984a20024059403980022cb401c85d10002038c111828f115203e412385e08073016c00080870072005c01482370a12038c04488a9054602642418a6d14510266151835500b3016441b4089811a0a8c1f780890e0d0236030878680b30eb40988059078d00e60438001005208dc126836911520a8c123822b07e200e437f86fd026a2d1c2da8a7102e219bc41b4089832a099202dc00107e2016a03dc4150bb5016e014800101c602cc0a48211040a22a4449804d070a09bc0b4806b03ea0fbc3a340398546224c41840298e020fc40004023921617a416285ea80130b2c01440018046000402d828300f600240448a988013000401b890500460dd400480dd00720b9c4df81ef07060e641d7891f068900e601183750002002403d842502be03ca004c023000201ec043805b05060a2401c8273025604b401b8017120a0dd4168800900da0b9c4df81ef07060e641d78345123e1e4407f83dd010500261ba80f30012018a03dc0190001016e1ba833501e624141ba82e3021a0e6423485ea8003008c000837500f61c641f3881105d6025c1d78311060a016a03dc02300020dd4079807b10220f9c10e407b812e02ec38c406d85d60c92004c09701750006011808700120004172808905aa066c1008017011a040a000c00900460dd40008017040220b41ab80c300da0e62000c00900460dd404380c101ae039c0818113115626fc1458099073214c41b1836700020bac1d785930b5a2134355885707a20c7c4b9400186ea19e4000807b004102664558375012e11a4000c4ff0cf20084083848300021bf437f82090b6a210c04c86b107521a1451241038012008c1ba82e705c6076c4df80eb07060e6429887750d2e216c2ef825481cf09f45cf40d786ea01a45cf408d854a0dd403484ff03b607fc4df810307060e641d78531068a1dd4441808d04ee06ec34b85b30ed21a0c42d83e514ce2a2420c813b082e097a060c4ff06ea046406081db033626fc1c18399021214c43ba82e30d2e0a04341885b1086256409c875a81830464173400980460dd4079811b018200240bf407b8846039a004c12702ea021c28480c1004603cc08d82b705720ad4157837500f6046c00480d7080611e2095ca570eb501ee175807b04c204ac20883870bb61acc33885590a6205f41db417f90ca005a060c02301e60ae415b82b5055e0dd404b80f7024e035c0ba8009866a03ac004824916e1002608d89bf11ba008406083330dea2d1c195839f008200243754175804603cc1ba8335056a03ec5cf415f8d9e0032093c02306ea0ae415a89bf01222e7a086c2e305c2044c32c410986ea0a94138821f075e163c0e940c584ae09640c58127018a1a42083c34511ce0d8c0b7832681870d5c05e400988fe01fc0bf84d3084605d4004805480b71fd41f6805b0846201202dc05b001902ee1bd800c80db025c37a405f868a0c141b6839a804702ec02f8022809b0b2c1d08892804702ec12880230176021c38c804d0dfa0b2c036850901861bec108884701b203e406d82a5057e16744b38481070a28a207cc243138503660aa828681ab0f9438740c3849a02ea036c2cb049a1bec0a48211108e) (q (ReplayFast.packedGroup 6 0x1aac37a8907075a22e40b8866f006a086c363814b100100d60b8866f0006000421b88a503d20a5436382f7123204f459c402f805e02cc00b803509b6000401781fb000600e412581ad06d100e600b802f000200d40de8003075a01c40a48224806b000401781d480670e14353402f802e1874001814d000200bc2d78033007602f40b384f70a6210fc51785f28067005c0018033006a003437d40358c3a03ec0f6814900ba016c0e7833504f602a4050834f03220d6402880488067005c111800d0e0e2e7c06a80030c3a00cc0cb81b50002053401b83ad0b5222141e880b9087e00d414a82db137a09d41d18574806b16a41d6861d05ce259c2348ad90d8d00ce0da814d09a209a411c816300cd00be00b800101a6044401b8719160200dc001861d073a00ec00381eb08ea112c5bb402981f60a6c0f64011956610da001c045005e00a4001832b05a2000400885af0072021c1f783f3038200d442680470dea1b0c5a383ad0b4a21e44a880330e0a08440a381a702e20ac436382f702660b340c640478d621a143558857002200e40008087090628b41968380808b00bc001832b000200442d78039010e14041b486f502722b241d6862f0b0a213454886b1012a1a1444582208067021c00080110b5e00e442686b30ce2011c28086b10d0a141c355887d120e1954001832b12020a7c104843f104e03bc37480c9071202d451981e5013100be00183f31639000e014802f000600cc03f8001002216bc01c80870a022134355887d008a00341f3824906761e141d680e9102e12045144045805e000c0148033006a01fc168870709a60cec37e804510f21bfc09f826d130a2b12022c6c3010e000400885af007221343598671008e140435886850a0e1aac43e89070caa240414f820900f2012c10688270e1e03241e68a61013205940f2864112f60e343314035854629b406c4033805e000c01983f1106e0f8c38380bb0cb62612019c001002216bc01c80870a0214dc241804510ae21f451689cf0066110c4af87eb05da070c222866b0c5a07944fc4003805e00a400187d30e1a00d419d8360806b000c00080390aa60044039804e8007000401c8553002201cc0308001002216bc01c8087109a1aac1f6867910fa000c269833b0b4a0c8c02586fd052a0a7c37f826d00d200d4455846d02de079c1e840358002004401c80870b5e2134355887d09a6012c14a808105be14c44df84530579000e00080110b5e021c01c83ed0d861c0c33c884d0d56000c45c86fc805f00a401a80c3005e0242061c761049e1c1a048c4d3000200442d78039010e21345cf86ab0d620da40b885510f3e215c342885d039208842cd898d05f228d41e3403580520c5c0008011010e2e7c1b48acf049e00d414b4081810e000400885af00722134355887d14f624b40e640738ba20fa41ea80208053000401483f303f500a6014800100e207ec039807f04a200341f387ab075a196c39f86a70d8a049203fc3b9009e0042039c1b3000101c6000805983f61cc40c9402f802200040438acf06d10046008802f0101011e01c80010122021a017c3ef00230164023801100e200bc3ef878f042208741f68805034e211c1f380d9102216a421b8377023607fc1cf8041150201fc211805480b30044124821c805f011c00880710506186c01780210e8a0162023c01100e2000406980390aa61ed43d180470ef2084410e83ed0f0e069c4238425113206e41e1828d027e05a4184831b033e068c2748b9c808f08c4059402f80f6004611b8011005220dc1f880470b521bf2008c237005201c414183e30fca0fa401780110ff500be3f2828300e61b7c36b83ad10fe1cfc0174073850601cc09a82290b1e0fea048c53b155901ce048807307e21c0a048c5a507f502061f9821c80e301c41b4407b87da087203cc0390002021c242818e80e700e400080870a0206c449181dd03ca1a04342885710fa1a644e7891504660e2c220401190fe004457440598fbe0a0c3f2887f038e19ea027c0010b5e00e4043884d0d621a142808537090629c414e89f5093604ec0f289d6809716bc4cb85f5087e14c415e4003800216bc01c8087109a1aac43e848314e20a743f5820b026e04ec0f28002808b021c01c80010a021aac48e4039802e013c00680450096187401c822300b2030c041405b8c3a098a025c04f001a013c02280590f0e012c21e8078809700e402c878700960004027808711ca1ac41f38251024a1a1403d87aa80b30fb4027c04b0002011402c861d05a200e411180870402017404888e50d5621f437f804f0106030c38383e50e1e0eb402d84d10bfa0dc41078a8080b70004043804b11ca1ac438186c30d0a1aac43e8857120e14242e880390446120c08f819d093604dc17d832d00e60714129863f0cad013e0228059010e012c000861d04022394355887d0b5e0ee41f58707017a14c42f9843f009d012e00b80450002034c088803900b60204061800d0095030e022861d006e00041ce80bd0076001c13c84e30d5a11d4545811314420efa060c05d040218741ce81b7017a00ec42a82e7000e150c23d8105059d016e1f6804b843a011600b803900b60fa402583f100520fbc38680450bfa26141f180bb80021c1c38785a506fa0c8c1ff40458402021c00087b90d621a1435a86310d56) (ReplayFast.packedGroup 6 0x124c07983288073000c2d7834d0d5621f43f58295049e2c3c5cf806302b200de072876280570144080802b0b1616442cc8a630459009601288368023084401480510021009645480350049000639f8000806b0eb439f811700030284000802b80a203aa012c8a9173e003c08b80b5005e00a40128763012a00fc04e803d06e60d0410083a6804b056445982b3056a1d341e7400f8056003c0128719063a055406b8101008d009600782d106d22e7c012803504ce000c08c82e50b5e00dc00b85050a6e27d448e83870d5621f42ec85f2806b093c386815501ae040401a4025804a2e7a01bc003005200ec0da861d0402020c16c82e680570a0406282810052014404c80850b3201fa012c12f0052066c0888181156605b44de80890395003e00788a8803f162c2c8859900c62d5a007c10107e220dc01a81168007003c046800f003e04d4001878700be19e200fc0030366003e0128135001e2e7c09b8037012603640868051005603540388081003e0d1407a80df0152063405580b705e2041c005841d01ee0ebc4248b59007102de04989e9020902ae02880d9042a0662054c213101210740544061812601c40fe405581ca015402083f480bf196c09540578c36024c1ed82890bd500c630d8056801f000c09a8b9f003e003c3c3802b01c20364028807f06de0f7440f8031081a033c030403180061e1c1a28311076603340958060801f00ac07080d900a201fc1b7800f06ea00c40948ab300be06a200fcb9f026a000c44a80b70f061de400f83eb01561df205bc24903f603e400f83eb0191007e02880d901c201fc00180c1040202dc00f80ca81f3000c0c440c9937202ae099802a81330a0404c400f81b20d5426880ab01f20e74064800f0285017e079805e81f304e406c8355015603e42034139868a03641aa80ab05e90236001808c82570d1406c8097064604ac1e84133826619e204cc085012222fc10b809905e1037e1a2836301bd04de14180e1010e1f940488051042e026417880d4805701440154135800622a2099c0d9029d02a604980a881bf05bc06f40a980e202045ab4003800602a40128730826302041ae412d80ba005a054c93b000500ce05480a10065000655c800082570aec000412985fa0002047c08f000101960328000814f029c000401d803a0002093c3150001048e3498000823f216400041178692000208ac34b00010336066800082231e4c000410f91920002086c2030001015e02b80008217048c000410995760002083c129000104163cc80008207223c00041018eae000207fc7550001024e049800081f3055c00040ef8fe60002075c3df0001003e007800081d306fc00040e790660002072c64f00010386266800081bf21c4000402b8056000206cc48b0001035e568800081ab21dc00040d395ee0002065c38f000100f601e800081930e5c00040c793f60002062c299000102ee4518000816f0c6400040b594620002052c6d50001028e4978000813f0514000409d949a000204cc8f90001025650c80008123227c0004087942e0002042c9710001020e285800081031444000407f8956000203dc153000101e626a800080e70c4c00040718a460002037c4a7000101a6251800080c71234000405d89ae000202dc517000101460a88000808b0c2c000402f861e0002014c4d90001009e20888e2804b00042a8836a80070094001800106f2000424584cd128205440c1816b130a2d9a012c6fb000700040c98379001900060008027004900060178045004a000c00083f10df603ec014402f91520092000c025000209ac0178003173e03ec0c4804f90fe2d4c13d8229045e261405482490f89011600081fb07e2009201ac0a5013e1b1a017c3e9004b009401a870d004a00d43c38003005e04bc127824905821d9a003c007007500e61bf847a806b00042098035005e046403d8003018e0da201ac0010826000c01780fd047e000c07e82230abe09240f6809d014620f2017c035004a03b401a80250e1a009401a8039100a00bc010861d13be200c00085af010e000c1248783017e1e5c42186ab001a01140314039805e000c0128035025a186c29387ad010500d60178003006a03ec03d8417009e0fb401c8003033600042d780fb010e13fc1ee85d30e1e1aac43e804b052a0b7c08d80b70dfe0a7c37e82ef086d012e2d787eb09a6012a027c02500c1011645c833a8073005c1d2808503b202f201ac07b005e00940018035002e2e7c1f580c307da18740d586fb018e00ec0898163075500d620b80010b5e021c27f85d3173e1aac03088bb0cf100be0008025036500a6142827b13090096000802503f600bc0018087006a16bc27f8029109a094405986ab0d620f9c1b482110d0a1eac0a4822d1172048418340358002009400180d30f6a00a43ae81f9016500a639880258006066c1688025005e0004043802909fe00e401a827f06d2093c36186ff040e210c35586b3120e21f4338898901de05ec037853709a620a44524039800602fc01ac039173d00a60018025043a00a4127804480531d2401440258002009401a8049801a0872023c09f014a1b22022c773025a186c2128897054e17ba01ac0350e9600e6001814901f607b411480a905e500d6000802f010e13fc2d78003173e0da4398824f033602fc37f82071086))) (q (ReplayFast.packedGroup 5 0xc2d7800b002608441498001032e006436c86f50342004635580110f010066002861d002d00560008014800f002c009800100a2049c052820100ba032c0698007003615f403b80428027004c0008005001d004e00980010092004c1f183ef0006002c00081970fbe1f540f880868027006400087050006002c091801308160072009c00b000203ec009401d84921bfa00cc0050016000400b861d00a204b409380a50402032c00381790036007408f4007800e000a009c04f0341002e002800b0002003e00181970dea05040d0400b80021bd40058369000a000400780490006065c2d786d90d5621f45cf80c3049e257c1f585a9087e056a008c87d12d1003e00081a1001e0014018800b0002026c0018005075a023c00081970b5e00345cf85a9017e1e0444286ff087e112c05c895f161e1aec032885b0ec6009c484400f800a0da409780310002066c007809b0336046400082d101621e92007c003032e0eb40aa808f15b20cbc04f835d089621a43c085890115002e00b8005025a2e7c30e8001022a06d400182d90106019a002c6f100030004049800500ae186c030800f00220a0c078884501fe041400580ad0121004600080050032003c1f68012801f000430d8061012603bc212813101b90016454802f000200a40028837021e00a401780b5084210bc24980d0800b024c30c805b0f1601bc08e801e8003000438c831d0056000438c824f0ee500060008005001e00941ba80210cf20fb404b837b01e6008c0368591060a042c587400f800a0004001800f006e005c01683ed007219e409180110dfe102c37e403983da0a4c2cc821701ca02b2016c189002200b201bc025000603a405280bd000f075c1e54005804a001c1ba800f000a2e7a003c001000e00b633c892a800f00940078b9f0052001c022807313fa10dc0ff8ab3023604440348054800f000c014800f004a00042d78037000e02bc1a686ab06d221f412782450096257c37e8295087e16a445989670d8e027401e807b007e0c340cd80530059001e01b85af004a005c1ce8079069a1aac43e80070c3a11d423f843f022607cc4f3857c806f0004007841701d9004e1278766800300ac00180010642003c01c8037004a108c1ba80ef005e003c014810101760cdc020803f08ca03cc393839902121d8c00984e3014500e60018025014e005c0008321001e16bc29b80370822175c355887d0fd60a543598671014e005c0178029066e0e1c238846f143e0b9a01bc0e701ae165c1d880368003009405380ef001e0eb408b808f0076000405a8411022e005c01c836880770eb404780ef06ea050404b82eb06f6) (q (ReplayFast.packedGroup 3 0x144059886301a6001416580070012211c1c282a312ce040c12e80da8007000400580b301a600140288863042203f400680030f0e0f7440f809704de07dc0d088b3013a02b2001c0010006002c02880b3000e0014015804d032e0502006c8a90de2002c1f880351711002e0718007800200143808731024a1d7416582190002034c42380330242040a002c00103f600140ca8187000e031c006400780020162002c00103f6001410c800100561d2a002c0010eba093c0fd4001800e001410e80010019001e0008005001e000c005801304220a4c00c80150b5e00040cb83eb0042001c36c80110de9001e00b80070033) (ReplayFast.packedGroup 1 0x800b000a02cc0288211040a000c3c3800d0cf2068404b826f005222cc035807d00ea010403981691179000e00080030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459767 : (runProg 6 (evenMask 217) (s2459767,get4 s2459767 0) p2459767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459767 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4135,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z1226 84),(R u101 Z2310 101),Z3259⟩,⟨Z387,Z1538,Z2488,Z3775⟩,⟨(R u71 Z748 71),Z1729,Z2766,(R Z3945 u76 76)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z4040⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4154,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1280 121),Z2361,(R Z3315 u124 124)⟩,⟨Z476,Z1568,(R (R Z2567 u52 52) u58 58),Z3837⟩,⟨Z811,Z1787,Z2795,Z3963⟩,⟨(R Z1075 u69 69),Z2056,(R u121 Z3037 121),Z4066⟩⟩,⟨⟨(R u84 Z186 84),(R Z1391 u92 92),Z2385,Z3500⟩,⟨(R Z544 u76 76),Z1594,Z2643,Z3886⟩,⟨(R u84 Z894 84),(R Z1870 u108 108),Z2837,Z4002⟩,⟨(R u7 Z1145 7),Z2161,(R u121 Z3137 121),Z4088⟩⟩,⟨⟨(R u71 Z321 71),Z1494,(R u44 Z2440 44),Z3619⟩,⟨Z681,(R Z1654 u92 92),Z2722,Z3922⟩,⟨Z935,(R u37 Z1906 37),Z2886,Z4022⟩,⟨Z1196,(R u44 Z2228 44),Z3199,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3263⟩,⟨(R u65 Z421 65),Z1542,(R u57 Z2503 57),Z3783⟩,⟨Z761,Z1749,Z2771,(R Z3949 u76 76)⟩,⟨Z1023,Z2023,(R u121 Z2935 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1336 u92 92) u122 122),Z2369,Z3321⟩,⟨Z486,Z1580,(R Z2589 u122 122),Z3868⟩,⟨(R u65 Z843 65),Z1817,Z2800,Z3968⟩,⟨(R Z1102 u30 30),Z2064,(R u121 Z3041 121),Z4070⟩⟩,⟨⟨Z267,(R u60 (R u28 Z1404 28) 60),Z2404,Z3545⟩,⟨Z609,Z1600,Z2674,Z3902⟩,⟨(R u84 Z901 84),(R u37 Z1880 37),Z2847,Z4008⟩,⟨(R u71 Z1161 71),(R Z2168 u122 122),(R u121 Z3144 121),Z4094⟩⟩,⟨⟨(R u71 Z331 71),Z1498,Z2465,Z3645⟩,⟨Z699,(R Z1658 u92 92),(R u101 Z2736 101),Z3926⟩,⟨(R u84 Z945 84),(R u101 Z1933 101),Z2892,Z4026⟩,⟨(R Z1203 u20 20),(R u60 (R u44 Z2235 44) 60),(R Z3206 u122 122),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1265 121),Z2329,Z3298⟩,⟨(R u65 Z428 65),Z1550,(R u121 Z2525 121),Z3789⟩,⟨Z788,Z1753,Z2784,(R Z3953 u76 76)⟩,⟨(R Z1046 u5 5),Z2031,(R u121 Z2939 121),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1341,Z2374,Z3339⟩,⟨(R Z490 u76 76),Z1584,Z2594,Z3876⟩,⟨(R u65 Z856 65),Z1845,Z2806,Z3973⟩,⟨Z1121,(R u121 Z2100 121),(R u57 Z3110 57),Z4074⟩⟩,⟨⟨(R Z295 u69 69),(R u60 (R u28 Z1413 28) 60),Z2414,Z3568⟩,⟨Z635,Z1606,(R u84 Z2680 84),Z3910⟩,⟨(R u84 Z905 84),(R u101 Z1891 101),Z2858,Z4012⟩,⟨(R u71 Z1169 71),(R Z2217 u108 108),Z3158,Z4103⟩⟩,⟨⟨(R u71 Z362 71),Z1529,Z2476,Z3674⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2745 101),Z3932⟩,⟨(R u84 Z952 84),(R u101 Z1938 101),Z2900,Z4030⟩,⟨(R u84 Z1215 84),(R u60 (R u44 Z2242 44) 60),Z3211,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1274 121),Z2349,Z3305⟩,⟨Z453,Z1560,Z2541,Z3828⟩,⟨Z800,Z1760,Z2791,(R Z3958 u76 76)⟩,⟨Z1058,Z2051,(R u121 Z2943 121),Z4058⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1384,Z2379,Z3390⟩,⟨Z535,Z1589,(R (R Z2619 u52 52) u59 59),Z3881⟩,⟨Z882,(R Z1866 u108 108),Z2813,Z3979⟩,⟨Z1126,Z2117,(R u57 Z3117 57),Z4080⟩⟩,⟨⟨(R u7 Z315 7),(R Z1470 u30 30),Z2427,Z3589⟩,⟨(R Z651 u69 69),Z1634,(R u84 Z2689 84),Z3916⟩,⟨Z909,(R u101 Z1899 101),(R (R Z2880 u52 52) u64 64),Z4017⟩,⟨(R u71 Z1175 71),(R Z2221 u108 108),(R (R Z3183 u30 30) u58 58),Z4108⟩⟩,⟨⟨(R u71 Z368 71),Z1533,(R Z2484 u108 108),Z3710⟩,⟨(R u71 Z740 71),Z1712,Z2754,(R Z3941 u76 76)⟩,⟨(R u84 Z1000 84),(R u37 (R u7 Z1971 7) 37),Z2908,Z4035⟩,⟨(R u84 Z1221 84),(R u37 Z2294 37),(R (R Z3236 u59 59) u64 64),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1227 84),(R u101 Z2311 101),Z3260⟩,⟨(R u1 Z405 1),Z1539,(R u57 Z2490 57),Z3776⟩,⟨(R u71 Z749 71),Z1732,Z2767,(R Z3946 u76 76)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),Z4041⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1288,Z2366,(R Z3316 u124 124)⟩,⟨Z483,Z1569,Z2577,Z3854⟩,⟨(R u1 Z814 1),Z1799,Z2796,Z3964⟩,⟨Z1076,Z2057,(R u121 Z3038 121),Z4067⟩⟩,⟨⟨(R Z189 u76 76),(R Z1392 u92 92),Z2388,Z3501⟩,⟨Z599,Z1595,Z2644,(R Z3895 u76 76)⟩,⟨Z895,(R u37 Z1873 37),Z2839,Z4004⟩,⟨(R u7 Z1146 7),(R (R Z2164 u108 108) u122 122),(R u121 Z3138 121),Z4090⟩⟩,⟨⟨(R u71 Z327 71),Z1495,(R u44 Z2442 44),Z3620⟩,⟨Z685,(R Z1655 u92 92),(R u101 Z2729 101),Z3923⟩,⟨(R Z938 u20 20),(R u37 Z1909 37),Z2887,Z4023⟩,⟨Z1197,(R u60 (R u44 Z2229 44) 60),Z3200,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3292⟩,⟨(R u65 Z422 65),Z1543,(R u121 Z2516 121),Z3784⟩,⟨Z762,Z1750,Z2780,(R Z3950 u76 76)⟩,⟨Z1025,Z2025,(R u121 Z2936 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1337 u92 92) u122 122),Z2370,Z3322⟩,⟨(R Z487 u76 76),Z1581,(R Z2591 u122 122),Z3873⟩,⟨(R u65 Z847 65),Z1818,Z2802,Z3970⟩,⟨Z1103,(R u57 Z2074 57),(R Z3050 u124 124),Z4071⟩⟩,⟨⟨Z285,(R u28 Z1406 28),Z2409,Z3551⟩,⟨(R Z625 u5 5),Z1603,Z2676,Z3904⟩,⟨(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),Z2850,Z4009⟩,⟨(R u71 Z1163 71),(R (R Z2169 u108 108) u122 122),(R u121 Z3149 121),Z4096⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1499,Z2470,Z3651⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),(R u101 Z2738 101),Z3927⟩,⟨(R u84 Z947 84),(R u101 Z1934 101),Z2896,Z4027⟩,⟨(R u84 Z1209 84),(R u60 (R u44 Z2237 44) 60),(R Z3207 u122 122),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1268 121),Z2336,Z3299⟩,⟨Z436,Z1551,(R u121 Z2529 121),Z3806⟩,⟨Z794,Z1754,Z2786,(R Z3954 u76 76)⟩,⟨Z1051,Z2033,(R u121 Z2940 121),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u28 Z1346 28),Z2376,Z3382⟩,⟨(R Z492 u76 76),Z1585,(R (R Z2615 u52 52) u59 59),Z3877⟩,⟨Z859,Z1848,Z2807,Z3974⟩,⟨Z1123,(R u121 Z2102 121),(R u57 Z3111 57),Z4075⟩⟩,⟨⟨(R Z297 u69 69),(R u28 (R Z1415 u20 20) 28),Z2415,Z3570⟩,⟨(R Z646 u69 69),(R u28 Z1611 28),(R u84 Z2683 84),Z3912⟩,⟨(R u84 Z906 84),(R u101 Z1892 101),Z2859,Z4013⟩,⟨(R u71 Z1171 71),(R Z2218 u108 108),(R (R Z3179 u58 58) u64 64),Z4105⟩⟩,⟨⟨(R u71 Z365 71),Z1530,Z2477,Z3689⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),(R u101 Z2746 101),Z3936⟩,⟨Z958,(R u101 Z1939 101),Z2901,Z4032⟩,⟨Z1217,(R u60 (R u44 Z2243 44) 60),(R (R Z3232 u59 59) u64 64),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1276 121),Z2356,Z3306⟩,⟨Z459,Z1562,(R (R Z2562 u52 52) u58 58),Z3829⟩,⟨Z804,Z1761,Z2792,(R Z3959 u76 76)⟩,⟨Z1062,Z2052,(R u121 Z2944 121),Z4059⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1388 u92 92),Z2380,Z3443⟩,⟨Z538,Z1590,Z2630,Z3882⟩,⟨Z883,Z1867,Z2815,Z3999⟩,⟨Z1127,(R u44 Z2119 44),(R u57 Z3118 57),Z4083⟩⟩,⟨⟨(R u7 Z316 7),Z1475,Z2432,Z3593⟩,⟨Z652,Z1635,(R u84 Z2692 84),Z3919⟩,⟨Z910,(R u101 Z1901 101),(R (R Z2881 u52 52) u64 64),Z4018⟩,⟨Z1182,(R u44 Z2225 44),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4109⟩⟩,⟨⟨(R u71 Z369 71),Z1534,Z2485,Z3741⟩,⟨(R u71 Z742 71),Z1724,Z2755,(R Z3942 u76 76)⟩,⟨(R u84 Z1002 84),(R u37 (R u7 Z1973 7) 37),Z2909,Z4037⟩,⟨Z1222,Z2299,Z3241,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1228,(R u101 Z2313 101),Z3261⟩,⟨(R u65 Z415 65),Z1540,(R u57 Z2493 57),Z3778⟩,⟨(R u71 Z751 71),Z1734,Z2768,(R Z3947 u76 76)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4157,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1313 u30 30) u58 58),Z2367,Z3317⟩,⟨Z484,Z1571,Z2586,Z3861⟩,⟨(R u1 Z817 1),Z1813,Z2797,Z3965⟩,⟨Z1077,Z2060,(R u121 Z3039 121),Z4068⟩⟩,⟨⟨Z261,(R u60 (R u28 Z1398 28) 60),Z2392,Z3525⟩,⟨Z602,Z1597,Z2645,(R Z3896 u76 76)⟩,⟨Z897,(R u37 Z1875 37),Z2841,Z4005⟩,⟨(R u7 Z1148 7),(R (R Z2166 u108 108) u122 122),(R u121 Z3142 121),Z4091⟩⟩,⟨⟨(R u71 Z328 71),Z1496,Z2463,Z3632⟩,⟨Z689,Z1656,(R u101 Z2732 101),Z3924⟩,⟨(R Z940 u20 20),Z1931,Z2888,Z4024⟩,⟨Z1198,(R u60 (R u44 Z2231 44) 60),Z3204,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1253 57),(R u101 Z2322 101),Z3293⟩,⟨(R u65 Z424 65),Z1544,(R u121 Z2519 121),Z3786⟩,⟨Z772,Z1751,Z2781,(R Z3951 u76 76)⟩,⟨Z1028,Z2027,(R u121 Z2937 121),Z4046⟩⟩,⟨⟨⟨Z87,Z4164,Z87,Z87⟩,(R (R Z1338 u92 92) u122 122),Z2371,Z3328⟩,⟨(R Z488 u76 76),Z1582,(R Z2592 u122 122),Z3874⟩,⟨(R u65 Z849 65),(R u44 Z1820 44),Z2803,Z3971⟩,⟨Z1104,(R u121 Z2093 121),Z3105,Z4072⟩⟩,⟨⟨Z287,(R u60 (R u28 Z1407 28) 60),Z2411,Z3563⟩,⟨Z628,Z1604,(R u84 Z2677 84),Z3905⟩,⟨(R u84 Z903 84),(R u101 Z1889 101),Z2855,Z4010⟩,⟨(R u71 Z1165 71),(R u44 Z2177 44),(R u121 Z3150 121),Z4100⟩⟩,⟨⟨Z334,Z1527,Z2471,Z3663⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3928⟩,⟨(R u84 Z948 84),(R u101 Z1936 101),Z2897,Z4028⟩,⟨Z1210,(R u60 (R u44 Z2239 44) 60),(R Z3209 u122 122),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4147,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1270 121),Z2345,Z3300⟩,⟨Z440,Z1553,(R u121 Z2532 121),Z3826⟩,⟨Z798,Z1755,Z2788,(R Z3955 u76 76)⟩,⟨Z1054,Z2048,(R u121 Z2941 121),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1367 u59 59),Z2377,Z3384⟩,⟨Z493,Z1586,(R (R Z2616 u52 52) u59 59),Z3879⟩,⟨Z864,Z1854,Z2808,Z3976⟩,⟨Z1124,(R u121 Z2106 121),(R u57 Z3112 57),Z4077⟩⟩,⟨⟨(R Z298 u69 69),Z1447,Z2418,Z3572⟩,⟨(R Z647 u69 69),(R u28 Z1612 28),Z2685,Z3914⟩,⟨Z907,(R u101 Z1895 101),Z2862,Z4015⟩,⟨(R u71 Z1172 71),(R Z2219 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4106⟩⟩,⟨⟨(R u71 Z366 71),Z1531,(R Z2482 u108 108),Z3691⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),Z2748,Z3938⟩,⟨Z969,(R u101 Z1940 101),Z2906,Z4033⟩,⟨(R u84 Z1219 84),(R u37 Z2281 37),(R (R Z3233 u59 59) u64 64),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1277 121),Z2358,Z3310⟩,⟨Z472,Z1563,(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨(R Z805 u76 76),Z1763,Z2793,Z3961⟩,⟨(R Z1072 u69 69),Z2054,(R (R u121 Z2945 121) u122 122),Z4060⟩⟩,⟨⟨(R u84 Z179 84),(R Z1389 u92 92),Z2381,Z3458⟩,⟨(R Z540 u76 76),Z1591,Z2641,Z3883⟩,⟨(R u84 Z891 84),(R Z1868 u108 108),Z2833,Z4000⟩,⟨Z1128,(R Z2142 u58 58),(R u121 Z3132 121),Z4086⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1477,Z2434,Z3596⟩,⟨(R Z675 u30 30),Z1636,(R Z2694 u124 124),Z3920⟩,⟨Z915,(R u101 (R Z1904 u69 69) 101),(R (R Z2884 u52 52) u64 64),Z4019⟩,⟨Z1186,(R u60 (R u44 Z2226 44) 60),Z3188,Z4110⟩⟩,⟨⟨(R u71 Z370 71),Z1535,(R Z2486 u108 108),Z3753⟩,⟨(R u71 Z745 71),Z1726,Z2757,(R Z3943 u76 76)⟩,⟨(R u84 Z1006 84),(R u37 (R u7 Z1974 7) 37),Z2910,Z4038⟩,⟨Z1223,(R u101 Z2304 101),Z3257,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1242 57),(R u101 Z2316 101),Z3262⟩,⟨(R u65 Z418 65),Z1541,(R u57 Z2497 57),Z3780⟩,⟨Z758,Z1735,Z2769,(R Z3948 u76 76)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4043⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1331,Z2368,Z3319⟩,⟨Z485,Z1572,(R Z2588 u122 122),Z3866⟩,⟨(R u1 Z823 1),Z1814,Z2799,Z3967⟩,⟨(R Z1098 u30 30),Z2061,(R u121 Z3040 121),Z4069⟩⟩,⟨⟨Z264,(R u60 (R u28 Z1401 28) 60),Z2394,Z3534⟩,⟨Z605,Z1598,Z2646,Z3898⟩,⟨Z899,(R u37 Z1879 37),Z2843,Z4006⟩,⟨(R u71 Z1158 71),(R (R Z2167 u108 108) u122 122),(R u121 Z3143 121),Z4092⟩⟩,⟨⟨(R u71 Z330 71),Z1497,Z2464,Z3635⟩,⟨Z690,(R Z1657 u92 92),(R u101 Z2734 101),Z3925⟩,⟨(R u84 Z944 84),(R u101 Z1932 101),Z2889,Z4025⟩,⟨Z1202,(R u60 (R u44 Z2233 44) 60),(R Z3205 u122 122),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1254 57),Z2325,Z3294⟩,⟨(R u65 Z427 65),Z1545,(R u121 Z2523 121),Z3787⟩,⟨Z787,Z1752,Z2783,(R Z3952 u76 76)⟩,⟨Z1032,Z2030,(R u121 Z2938 121),Z4048⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R (R Z1340 u92 92) u122 122),Z2372,Z3333⟩,⟨(R Z489 u76 76),Z1583,(R Z2593 u122 122),Z3875⟩,⟨(R u65 Z853 65),(R u44 Z1829 44),Z2804,Z3972⟩,⟨Z1120,(R u121 Z2096 121),(R u57 Z3106 57),Z4073⟩⟩,⟨⟨Z293,(R u60 (R u28 Z1410 28) 60),Z2412,Z3566⟩,⟨Z631,Z1605,Z2679,Z3906⟩,⟨(R u84 Z904 84),(R u101 Z1890 101),Z2856,Z4011⟩,⟨(R u71 Z1167 71),Z2214,Z3155,Z4102⟩⟩,⟨⟨(R u7 Z344 7),Z1528,Z2475,Z3665⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2742 101),Z3930⟩,⟨(R u84 Z950 84),(R u101 Z1937 101),Z2898,Z4029⟩,⟨(R u84 Z1213 84),(R u60 (R u44 Z2240 44) 60),(R Z3210 u122 122),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1271 121),Z2348,Z3304⟩,⟨Z452,Z1557,Z2537,Z3827⟩,⟨Z799,Z1758,Z2790,(R Z3956 u76 76)⟩,⟨Z1056,Z2049,(R u121 Z2942 121),Z4056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1379,Z2378,Z3385⟩,⟨Z531,Z1588,(R (R Z2618 u52 52) u59 59),Z3880⟩,⟨Z871,(R Z1865 u108 108),Z2811,Z3978⟩,⟨Z1125,(R u121 Z2109 121),(R u57 Z3116 57),Z4078⟩⟩,⟨⟨(R u7 Z306 7),(R Z1469 u30 30),Z2420,Z3581⟩,⟨(R Z649 u69 69),(R (R Z1630 u30 30) u64 64),(R u84 Z2686 84),Z3915⟩,⟨Z908,(R u101 Z1898 101),Z2869,Z4016⟩,⟨(R u71 Z1174 71),(R Z2220 u108 108),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4107⟩⟩,⟨⟨(R u71 Z367 71),Z1532,(R Z2483 u108 108),Z3696⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),Z2753,(R Z3939 u76 76)⟩,⟨(R u84 Z999 84),(R u37 (R u7 Z1962 7) 37),Z2907,Z4034⟩,⟨(R u84 Z1220 84),(R u37 Z2285 37),(R (R Z3234 u59 59) u64 64),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1279 121),Z2359,(R Z3311 u124 124)⟩,⟨Z473,Z1566,(R (R Z2565 u52 52) u58 58),Z3833⟩,⟨(R Z806 u76 76),Z1765,Z2794,Z3962⟩,⟨(R Z1073 u69 69),Z2055,(R u121 Z3036 121),Z4064⟩⟩,⟨⟨(R u84 Z183 84),(R Z1390 u92 92),Z2382,Z3498⟩,⟨(R Z541 u76 76),Z1592,Z2642,Z3884⟩,⟨(R u84 Z892 84),(R Z1869 u108 108),Z2834,Z4001⟩,⟨(R u7 Z1141 7),Z2152,(R u121 Z3136 121),Z4087⟩⟩,⟨⟨(R u71 Z320 71),Z1487,Z2435,Z3613⟩,⟨(R Z678 u30 30),(R Z1653 u92 92),(R u37 Z2716 37),Z3921⟩,⟨Z917,Z1905,(R (R Z2885 u52 52) u64 64),Z4021⟩,⟨Z1191,(R u44 Z2227 44),Z3192,Z4112⟩⟩,⟨⟨Z386,Z1537,(R Z2487 u108 108),Z3757⟩,⟨(R u71 Z746 71),Z1728,Z2764,(R Z3944 u76 76)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1988 71) 101),Z2911,Z4039⟩,⟨(R u84 Z1225 84),(R u101 Z2307 101),Z3258,Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459767 ok2459767)
