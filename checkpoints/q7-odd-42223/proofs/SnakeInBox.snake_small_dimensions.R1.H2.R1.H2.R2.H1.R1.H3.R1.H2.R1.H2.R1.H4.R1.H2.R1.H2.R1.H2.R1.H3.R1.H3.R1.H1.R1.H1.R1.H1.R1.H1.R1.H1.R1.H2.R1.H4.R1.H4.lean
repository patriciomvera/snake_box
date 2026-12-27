import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962437656616) (lf 57349) (lf 57349)) (lf 123708011454617) (lf 105015911309487) (lf 57731273269289)) (node (node (lf 7379454317793297612932) (lf 704591) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486322024707362447494) (lf 3837319128084159971396) (lf 1153052362330144976)) (node (lf 10268876933) (lf 11879702695) (lf 15101206673) (lf 3293455)) (node (lf 103914386186381) (lf 855785096552431766) (lf 1843297) (lf 10200743943))) (node (node (node (lf 1409392645) (lf 123157382692916) (lf 1409392645) (lf 1409392645)) (lf 2751766563) (lf 106115691421881) (lf 1925227)) (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (lf 92919941079177) (lf 630851) (lf 8523833403)) (node (lf 84023517546408279848181766) (lf 35737416572945) (lf 6510288983) (lf 3244321)) (node (lf 6375596055) (lf 864792845361676440) (lf 9445746397716005191888) (lf 13422362631))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 125906229436579) (lf 9445602264933595545776) (lf 893029)) (node (lf 5436088337) (lf 3959808043) (lf 6241755149) (lf 140203773386943)) (node (lf 101715094462613) (lf 3691405331) (lf 6241869851) (lf 3342661)) (node (lf 35736342749213) (lf 105565801365660) (lf 468429893160960036) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 126456722931776) (lf 40134926082057) (lf 40134926082057)) (lf 56628540137507) (lf 13490495621) (lf 140203773485231)) (node (lf 225194276496244755) (lf 7315169293) (lf 909391) (lf 3252619)) (node (lf 32437539397651) (lf 103366241058964) (lf 123160135041180) (lf 3277149)) (node (lf 87046200935750735069642768) (lf 69823216705583) (lf 61029808136231) (lf 102265050841116)))) (node (node (node (node (lf 548883) (lf 123156577386536) (lf 548883) (lf 548883)) (lf 1335331) (lf 140200551866527) (lf 7047028777)) (node (node (lf 86321394720901) (lf 15301640271) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 3837319128084159954952) (lf 1153052362061512880)) (node (lf 12147990677) (lf 12819226795) (lf 1810629) (lf 3227925)) (node (lf 8117414157133615939732) (lf 101717107974297) (lf 436900847076180000) (lf 11274616839))) (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (lf 55528894275619) (lf 106115691389105) (lf 7449960547)) (node (lf 1302663) (lf 101716168335497) (lf 12175328519692063703106) (lf 999532)) (node (lf 100066162565254) (lf 12953460911) (lf 5973401625) (lf 3309863)) (node (lf 10805829783) (lf 549473243359428634) (lf 9445746397715736690848) (lf 1695879))) (node (node (node (lf 581639) (lf 12482953274) (lf 581639) (lf 581639)) (lf 125906229436549) (lf 9445602263833815416992) (lf 130307833233612)) (node (lf 10805715081) (lf 102816082649251) (lf 15906513101) (lf 1153061708313116862)) (node (lf 119307280507017) (lf 1482805) (lf 6510321755) (lf 3342663)) (node (lf 53330676293663) (lf 35738356244535) (lf 128108474179749) (lf 105563317338136))) (node (node (node (lf 84122371432581) (lf 704579) (lf 84122371432581) (lf 84122371432581)) (lf 88859811120685952352403462) (lf 15369543813) (lf 16040960209)) (node (lf 29139004465171) (lf 59376849420300) (lf 1958095) (lf 3350935)) (node (lf 102815008792731) (lf 30239992635415) (lf 69825498701911) (lf 3318163)) (node (lf 123705863954589) (lf 96111964126363120197550110) (lf 495453140528185382) (lf 10469629980)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 3422871587) (lf 9371810785588751483038) (lf 15638257865)) (node (node (lf 112160656195725) (lf 17046683727) (lf 112160656195725) (lf 112160656195725)) (lf 216195324652584968) (lf 114912455598217) (lf 811059)) (node (lf 47830433718291) (lf 16040583343) (lf 120960776175764) (lf 3227927)) (node (lf 2214846491) (lf 106115288703145) (lf 123710025212113) (lf 12214255623))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 106115557171377) (lf 15906726059)) (node (lf 1695919) (lf 128105521160329) (lf 15705161932) (lf 2089087)) (node (lf 18143619768329) (lf 12953460881) (lf 5973286937) (lf 3277107)) (node (lf 12819095707) (lf 104466222637210) (lf 6778806307) (lf 15033491552))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (lf 1026919682161262724) (lf 1613893) (lf 13503516619794991923246)) (node (lf 14027071633) (lf 102266259726498) (lf 15906611405) (lf 17249067201)) (node (lf 119309428072601) (lf 3557064724) (lf 53332555702301) (lf 3260747)) (node (lf 35736342732817) (lf 35738356211759) (lf 129757741613220) (lf 10201251864))) (node (node (node (lf 110512261111941) (lf 17046683715) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 98530627489893313900199942) (lf 17248936145)) (node (lf 29139004465157) (lf 4228259887) (lf 53331750363153) (lf 3293449)) (node (lf 18143888236565) (lf 30239925518358) (lf 69825364418591) (lf 3211631)) (node (lf 88521223381137) (lf 106115691405487) (lf 127558852591782) (lf 125354795368476)))) (node (node (node (node (lf 872488965) (lf 109963242962996) (lf 872488965) (lf 872488965)) (lf 11476967587) (lf 4362584112) (lf 15638241449)) (node (node (lf 385041) (lf 15435874390) (lf 385041) (lf 385041)) (lf 468400752277372936) (lf 8560226109437932765320) (lf 1007707)) (node (lf 47832446984211) (lf 35737416622121) (lf 48384350666774) (lf 3244315)) (node (lf 2080595991) (lf 864792845495992488) (lf 123710025113761) (lf 12885426183))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 6778298373) (lf 141300197695665) (lf 7315742821)) (node (lf 2214731785) (lf 8560118005452542083208) (lf 7315529805) (lf 69827176546366)) (node (lf 396334361072549896) (lf 3557187619) (lf 123709622395033) (lf 3326271)) (node (lf 14966841503) (lf 106115557187741) (lf 1876069) (lf 15436144742))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 56627600613411) (lf 11953940561512599404548) (lf 17114718439)) (node (lf 1812111379) (lf 7315267627) (lf 1695823) (lf 3162371)) (node (lf 7969822186296669536392) (lf 846777897163456660) (lf 15101305037) (lf 3211601)) (node (lf 53328528744465) (lf 69823350956063) (lf 57731273252903) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 126457663250566) (lf 17248919729)) (node (lf 86321931657349) (lf 4228243495) (lf 15101206733) (lf 3162383)) (node (lf 51129505521677) (lf 855785096552431766) (lf 140202833862815) (lf 3342703)) (node (lf 123705863938193) (lf 106115691372703) (lf 57731273498697) (lf 100066832859176))))) (node (node (node (node (node (lf 286725) (lf 11274936360) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 105015911309471) (lf 7047258185)) (node (node (lf 7379454317793767399558) (lf 1695830) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8486322024707295297670) (lf 3246987285079943315464) (lf 1153052362330144944)) (node (lf 12147957909) (lf 12819243183) (lf 8265082710607389065360) (lf 3326223)) (node (lf 121506572181645) (lf 104465886920854) (lf 53332690051105) (lf 10201653272))) (node (node (node (lf 2483134469) (lf 125356405981236) (lf 2483134469) (lf 2483134469)) (lf 29139809902627) (lf 106115691421873) (lf 7449976939)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 128104447402149) (lf 745549) (lf 8255266875)) (node (lf 84023517546408279781031942) (lf 11215908654132681310224) (lf 53332287348761) (lf 3277089)) (node (lf 6375858207) (lf 1531963) (lf 8302034753247350751392) (lf 13422878792))) (node (node (node (lf 73735) (lf 109963645616186) (lf 73735) (lf 73735)) (lf 99517145063557) (lf 9445602264933595545760) (lf 893005)) (node (lf 5436219409) (lf 3959775267) (lf 7315496973) (lf 140754603065566)) (node (lf 119307280507029) (lf 3959840803) (lf 8255168603) (lf 3211591)) (node (lf 53328528793629) (lf 103916332548252) (lf 486444291670442020) (lf 98966247473176))) (node (node (node (lf 79790579942186610048679940) (lf 139650862661696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628540203047) (lf 125907571875973) (lf 9372022478413690945710)) (node (lf 1220629) (lf 26391097933836) (lf 1712335) (lf 3260675)) (node (lf 50031738707987) (lf 1499191) (lf 1826911) (lf 3342685)) (node (lf 87046201075363972919820304) (lf 69823216705567) (lf 495453140528414790) (lf 105563585773596)))) (node (node (node (node (lf 548899) (lf 125355600674856) (lf 548899) (lf 548899)) (lf 2617548835) (lf 140200551833775) (lf 15638257893)) (node (node (lf 112710479126669) (lf 15302516836) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241189) (lf 114912455614661) (lf 1153051262549885104)) (node (lf 12147925125) (lf 16040452267) (lf 1613973) (lf 3277077)) (node (lf 8117414157133615939724) (lf 106115288719529) (lf 436900846807679008) (lf 11275395112))) (node (node (node (lf 2508919334607006007301) (lf 105565330604086) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3557105701) (lf 106115691389089) (lf 8255299691)) (node (lf 1433735) (lf 128104447402121) (lf 1695949) (lf 999516)) (node (lf 1253401) (lf 106114751733905) (lf 6510288969) (lf 3326247)) (node (lf 12819112095) (lf 549471593488007194) (lf 9445746396616225063072) (lf 704519))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 810740302977712260) (lf 565315) (lf 1957999)) (node (lf 11879456905) (lf 129204361715875) (lf 14027432077) (lf 1153061708313116862)) (node (lf 88520954912905) (lf 3557179428) (lf 53332555816989) (lf 3162443)) (node (lf 18143888220177) (lf 35738356244527) (lf 129757943210180) (lf 10201096216))) (node (node (node (lf 92918464454789) (lf 15033172035) (lf 92918464454789) (lf 92918464454789)) (lf 96218610196643) (lf 1026932878649892996) (lf 16040960177)) (node (lf 15944596496389) (lf 1433647) (lf 1712209) (lf 3178761)) (node (lf 10604478619) (lf 34638307581975) (lf 53332690001951) (lf 3342687)) (node (lf 106113677910169) (lf 96114251527134608856825886) (lf 130857454854342) (lf 13892812828)))) (node (node (node (node (lf 1335431) (lf 102266661453876) (lf 1335431) (lf 1335431)) (lf 6644097059) (lf 9371806279240076607646) (lf 15638257833)) (node (node (lf 112160656171140) (lf 17047347326) (lf 112160656171140) (lf 112160656171140)) (lf 468400752277372964) (lf 128107668971721) (lf 8188084274)) (node (lf 30238650343447) (lf 1450033) (lf 52232641372183) (lf 3277079)) (node (lf 2214846487) (lf 106115288703129) (lf 141302345490649) (lf 12214919222))) (node (node (node (lf 10000375941) (lf 13893025846) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 106115557105825) (lf 16040943787)) (node (lf 927837191354318982) (lf 6789194545579406164104) (lf 1679437) (lf 69827243663423)) (node (lf 18143619751945) (lf 864788446912512144) (lf 15101272265) (lf 3211583)) (node (lf 14966579355) (lf 103366643761306) (lf 7181492323) (lf 15301640199))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 1026919682362613892) (lf 55530505183301) (lf 13503584176538449985582)) (node (lf 14027202705) (lf 128654538793122) (lf 14832738445) (lf 141304358772929)) (node (lf 6789122479188201341064) (lf 103916265447589) (lf 6510321693) (lf 3293515)) (node (lf 53328528777233) (lf 35738356211743) (lf 1062977070777794724) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 13422420040) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 98531217785703672605851654) (lf 16040730801)) (node (lf 10182728842672787832836) (lf 7449485359) (lf 12396576851988690042896) (lf 3178765)) (node (lf 51129505521691) (lf 34088551759894) (lf 105784551419033653416149022) (lf 3244399)) (node (lf 106113677893785) (lf 106115691405471) (lf 130857387475110) (lf 126454307012636)))) (node (node (node (node (lf 1409359877) (lf 12080242740) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 4362584096) (lf 128108474212521)) (node (node (lf 253959) (lf 17046683734) (lf 253959) (lf 253959)) (lf 468400752277356552) (lf 8560262138234951729288) (lf 1007675)) (node (lf 47832447049751) (lf 4362477609) (lf 423386749323493398) (lf 3277083)) (node (lf 4228112411) (lf 864792845495992472) (lf 141302345490593) (lf 12886007872))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 55528894275589) (lf 141300197695649) (lf 7315742821)) (node (lf 3288473609) (lf 8560118009301034123400) (lf 6241755205) (lf 69827176415294)) (node (lf 396334361072533512) (lf 3557187603) (lf 123159866572952) (lf 3350935)) (node (lf 8191210140627843104918) (lf 103916399665309) (lf 59930162520101) (lf 17046683655))) (node (node (node (lf 22541666230281) (lf 12885606464) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 13758963909) (lf 16040911023)) (node (lf 3422724115) (lf 7315218469) (lf 663631) (lf 3187075)) (node (lf 7969822190145161576584) (lf 103366442524836) (lf 15101304989) (lf 3293521)) (node (lf 53330676293657) (lf 34638576148527) (lf 61029808365639) (lf 92369446043676))) (node (node (node (lf 6198790635083801870468) (lf 125357748158536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 1646665) (lf 17248886993)) (node (lf 99516339658901) (lf 7449468967) (lf 15101206729) (lf 3211535)) (node (lf 414348759850500108) (lf 104465954168998) (lf 139653010940110) (lf 3252619)) (node (lf 123708011454621) (lf 140200686117047) (lf 57731273498665) (lf 102265856147496))))) (node (node (node (node (node (lf 548869) (lf 13892911144) (lf 548869) (lf 548869)) (lf 7084274890716363292816) (lf 140200551866551) (lf 7047258153)) (node (node (lf 1946263557) (lf 15033172047) (lf 1946263557) (lf 1946263557)) (lf 1384489) (lf 3837319124235667931144) (lf 1071986469257216176)) (node (lf 99516339626117) (lf 16040468655) (lf 1810649) (lf 3178773)) (node (lf 6936696433977169445004) (lf 106115288719541) (lf 53332555735073) (lf 10469212167))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 3557072931) (lf 106115691421857) (lf 7315742819)) (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (lf 101716705222823) (lf 876611) (lf 8255283293)) (node (lf 100615985504407) (lf 106114751783081) (lf 5973401673) (lf 3211559)) (node (lf 3468267126628559306774) (lf 549473243359494186) (lf 9445746397716005191840) (lf 1695751))) (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 125906229469349) (lf 9445602264933595480224) (lf 15906726117)) (node (lf 2951695242168969035784) (lf 7181131819) (lf 14027432133) (lf 140754603065534)) (node (lf 88520954929289) (lf 3959840787) (lf 6376087579) (lf 3227975)) (node (lf 35736342749209) (lf 105565801316508) (lf 486445941139210276) (lf 100065759117336))) (node (node (node (lf 79791760533807327459983364) (lf 13422362691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88858040197222780681601030) (lf 15369609413) (lf 16040960233)) (node (lf 15944596496403) (lf 59376849469476) (lf 1695943) (lf 3285391)) (node (lf 10404368998033204142098) (lf 34638307680295) (lf 53332690034775) (lf 3211615)) (node (lf 88521357631641) (lf 69823216672815) (lf 495453140528414758) (lf 10469531676)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2885984291) (lf 140200551833759) (lf 128108608659657)) (node (node (lf 112710479093893) (lf 15435874383) (lf 112710479093893) (lf 112710479093893)) (lf 57727649128487) (lf 114912455614601) (lf 1007715)) (node (lf 1237015) (lf 12819226791) (lf 14832836757) (lf 3326229)) (node (lf 8117414155484147122316) (lf 106115288719513) (lf 436899747296051232) (lf 12080021511))) (node (node (node (lf 10000343173) (lf 12214362166) (lf 10000343173) (lf 10000343173)) (lf 2751766533) (lf 141300197744825) (lf 7449960491)) (node (lf 1433759) (lf 128104984289445) (lf 1925325) (lf 8188166236)) (node (lf 18143619768341) (lf 12953460905) (lf 53332287234073) (lf 3195179)) (node (lf 14966595743) (lf 105015911211163) (lf 6913040483) (lf 1106006))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 1026919682362613922) (lf 581699) (lf 69826438324327)) (node (lf 14026940553) (lf 129205167055019) (lf 15906480325) (lf 140203706269886)) (node (lf 101715094446217) (lf 3557179412) (lf 6241869853) (lf 3195211)) (node (lf 35736342732825) (lf 35738356244511) (lf 129757943210148) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 15301640259) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707747) (lf 1630279) (lf 17248936169)) (node (lf 29139004497941) (lf 3288719403) (lf 53331750395977) (lf 3211529)) (node (lf 12483543195) (lf 34088551858214) (lf 69825498701855) (lf 3309923)) (node (lf 123705863954585) (lf 96114251522628260181950494) (lf 130857454854310) (lf 10469687324)))) (node (node (node (node (lf 10872733828) (lf 105565196386356) (lf 10872733828) (lf 10872733828)) (lf 3615787041520735256611) (lf 1581121) (lf 128108608430249)) (node (node (lf 139271) (lf 15033172054) (lf 139271) (lf 139271)) (lf 3837138962656239321096) (lf 128107668906121) (lf 1040507)) (node (lf 47830836387863) (lf 3288719401) (lf 51682952798278) (lf 3326231)) (node (lf 4228128799) (lf 101716973658265) (lf 123710025179297) (lf 12482723847))) (node (node (node (lf 11074117765) (lf 12214517814) (lf 11074117765) (lf 11074117765)) (lf 3557072901) (lf 141300197728433) (lf 130857723322538)) (node (lf 1187857) (lf 8560118009301034123428) (lf 5436448837) (lf 69826438225983)) (node (lf 396334361072549908) (lf 3691421747) (lf 15101272217) (lf 3244351)) (node (lf 12819095703) (lf 104466155389082) (lf 6913024035) (lf 15301927012))) (node (node (node (lf 22541666164741) (lf 109964048269376) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 55530236715013) (lf 16040943847)) (node (lf 7674638256168252833928) (lf 128655344124075) (lf 15906480269) (lf 17248821441)) (node (lf 7969714099905612644488) (lf 101716973625493) (lf 6241755165) (lf 3342667)) (node (lf 53330676293661) (lf 69823350956087) (lf 1892455) (lf 125354526933016))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 98531217821735768159698950) (lf 17248919785)) (node (lf 10182836931262867980292) (lf 4228243499) (lf 12396644407632502292496) (lf 3195149)) (node (lf 51129237069845) (lf 105015777091751) (lf 105785658228184424664121374) (lf 3285391)) (node (lf 123705863938201) (lf 140200686117051) (lf 1908841) (lf 139648446742556)))) (node (node (node (node (lf 2483101701) (lf 13893009460) (lf 2483101701) (lf 2483101701)) (lf 93469629776035) (lf 35738289045536) (lf 15638012073)) (node (node (lf 385031) (lf 125359358771296) (lf 385031) (lf 385031)) (lf 97318121824421) (lf 8560262142083443769480) (lf 8523833451)) (node (lf 84022336846697872777953286) (lf 3288670225) (lf 1777753) (lf 3326235)) (node (lf 6375596059) (lf 833265998702641304) (lf 123709890961617) (lf 548871))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 99517145063587) (lf 141300197630113) (lf 893035)) (node (lf 5435957257) (lf 8560118009301034107016) (lf 7315497029) (lf 69826371108926)) (node (lf 88520954929301) (lf 3959873587) (lf 6376104027) (lf 3178821)) (node (lf 1318945) (lf 106115557138589) (lf 486445941139456068) (lf 17046757502))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 125907840344261) (lf 17114718383)) (node (lf 1812127763) (lf 7315267621) (lf 647239) (lf 3195139)) (node (lf 7969822190145161560200) (lf 103366442524820) (lf 123709890863261) (lf 3342673)) (node (lf 53330676293649) (lf 34638576148511) (lf 61029808365607) (lf 98966515908636))) (node (node (node (lf 7379382255801213173892) (lf 126457259802696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6715398561535624495238) (lf 44535120453701) (lf 17248886961)) (node (lf 10537345173) (lf 7449600047) (lf 123709085524113) (lf 3244303)) (node (lf 88521223397525) (lf 104465954168982) (lf 123160269275294) (lf 3187075)) (node (lf 106113677861009) (lf 140200686117039) (lf 7047274569) (lf 105564391079976))))) (node (node (node (node (node (lf 286739) (lf 11274993704) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 140200551866543) (lf 57731139051561)) (node (node (lf 9887797112474236461060) (lf 15034081376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786663461) (lf 3837319128084159971336) (lf 1153052362329948336)) (node (lf 10537312389) (lf 11745452199) (lf 1777861) (lf 3195157)) (node (lf 8117288054694580748428) (lf 101717107974313) (lf 436900847076180048) (lf 10470088732))) (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 6778298403) (lf 141300197744829) (lf 7315742763)) (node (node (lf 1695889) (lf 139653412798566) (lf 1695889) (lf 1695889)) (lf 97318121824393) (lf 876635) (lf 8188166236)) (node (lf 86871620378758) (lf 11879702697) (lf 48934106505241) (lf 3227943)) (node (lf 10805829787) (lf 549473243359494170) (lf 9445746397716005126304) (lf 1105999))) (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 125905424130181) (lf 9445602264933327044768) (lf 15906676941)) (node (lf 14026940557) (lf 10994736881380318601250) (lf 14832771277) (lf 140754602934462)) (node (lf 119307817394327) (lf 92484965266054652776169490) (lf 1810525) (lf 3293511)) (node (lf 53328528793625) (lf 1564735) (lf 130307766132933) (lf 102264782405656))) (node (node (node (lf 79791760605864921497911300) (lf 1695811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811084653856798556166) (lf 13758931077) (lf 17248936173)) (node (lf 29138736029715) (lf 59376849469452) (lf 1827023) (lf 3326211)) (node (lf 10404369013426501156891) (lf 34638307680279) (lf 69825498701915) (lf 3277151)) (node (lf 106113677910173) (lf 69823216672799) (lf 468430992672604198) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 7084410014100092207262) (lf 128108608659625)) (node (node (lf 112159850864772) (lf 15436734566) (lf 112159850864772) (lf 112159850864772)) (lf 26940786647049) (lf 128107132035269) (lf 1007667)) (node (lf 30238247673875) (lf 16040452263) (lf 14832672917) (lf 3211543)) (node (lf 8117414157133615890572) (lf 101717107875993) (lf 123710025212121) (lf 12080701492))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 6778331173) (lf 141300197744817) (lf 16040960235)) (node (lf 1695903) (lf 128105521160357) (lf 1925327) (lf 884828)) (node (lf 13745439023113) (lf 11879653521) (lf 6510288921) (lf 3309873)) (node (lf 10671579287) (lf 104466222637226) (lf 7181475939) (lf 15033171975))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 1026913085091496068) (lf 811075) (lf 69826438291503)) (node (lf 11879587985) (lf 129205167022243) (lf 13758931085) (lf 17249067233)) (node (lf 119307280490633) (lf 29140413874196) (lf 6510321741) (lf 3244363)) (node (lf 53328528777241) (lf 69823350956091) (lf 127558718357668) (lf 13892780056))) (node (node (node (lf 110511187370117) (lf 15435874371) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774371) (lf 56630687899719) (lf 16040927409)) (node (lf 29138736029701) (lf 3288719399) (lf 53331750395921) (lf 3227913)) (node (lf 1286173) (lf 34088551858198) (lf 69825364451415) (lf 3342691)) (node (lf 123708011454623) (lf 106115691405495) (lf 1071984270166769830) (lf 123155772080156)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 35738356162593) (lf 15638241481)) (node (node (lf 253969) (lf 15301640278) (lf 253969) (lf 253969)) (lf 468396903785332744) (lf 8560262142083443769540) (lf 1007723)) (node (lf 47832447000599) (lf 4362477615) (lf 51682952798230) (lf 3195163)) (node (lf 6375612447) (lf 106115288604825) (lf 141302345490641) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (lf 6778429477) (lf 106115288670369) (lf 1941613)) (node (lf 2214731789) (lf 8560081976655523119240) (lf 6241787981) (lf 69827176546398)) (node (lf 396330512580509704) (lf 3959857203) (lf 14564270233) (lf 3277119)) (node (lf 14966579351) (lf 106115557187765) (lf 106993846205060452603936802) (lf 15435874311))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546787) (lf 11953832472922519257092) (lf 17114718443)) (node (lf 1543675923) (lf 3288686629) (lf 8707854109071898083468) (lf 141304291655872)) (node (lf 7969822190145161576596) (lf 103915996881045) (lf 12839366271999406604316) (lf 3178833)) (node (lf 35736342700049) (lf 69823350956079) (lf 61029942616135) (lf 126454038577176))) (node (node (node (lf 110512261177481) (lf 13422477384) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360931) (lf 113263121064070) (lf 17248919761)) (node (lf 10182836931263069331460) (lf 7449468971) (lf 14027432137) (lf 3326221)) (node (lf 51129505521685) (lf 105015642742935) (lf 105785658223678075989245982) (lf 3309935)) (node (lf 106113677893777) (lf 106115691372719) (lf 7047274597) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 12080300084) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 4362469408) (lf 1049465172316979368)) (node (node (lf 9961593105864873607174) (lf 126458870415456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716168335525) (lf 8560262142083443753096) (lf 8523833435)) (node (lf 84023517438318590189256710) (lf 4362477585) (lf 53332287348809) (lf 3178785)) (node (lf 4228112407) (lf 864792845495894168) (lf 123709622460577) (lf 1105987))) (node (node (node (lf 7231862348606289805445) (lf 105565599039546) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130211) (lf 7121298999747529801888) (lf 7315693645)) (node (lf 3288604689) (lf 1400875) (lf 7315628109) (lf 141304358756543)) (node (lf 84122774184073) (lf 3691405347) (lf 8255152219) (lf 3227973)) (node (lf 18144022470681) (lf 105565801365684) (lf 486445941139456036) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 125357211287616) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 15369576645) (lf 140203773485287)) (node (lf 3422740499) (lf 7315267597) (lf 778319) (lf 3227907)) (node (lf 1269787) (lf 101167217803412) (lf 14832738461) (lf 3244381)) (node (lf 87045020344130017658339344) (lf 69823216705591) (lf 56631493189671) (lf 100066027552796))) (node (node (node (lf 7379454313395251101828) (lf 139651399532616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 40136939708425) (lf 15638077617)) (node (lf 99516071190661) (lf 11879702699) (lf 14027399313) (lf 3260687)) (node (lf 86322065875085) (lf 101167352037526) (lf 139652943691934) (lf 3219847)) (node (lf 123705863905425) (lf 140200686117023) (lf 7047274537) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22a641a8521106d 0x22ae290852f0fa1 0x22b644a852510f1 0x22b4290852b10ed) (w 0x152c2b28588915b 0x46c2b58516915f 0x45c29185189163 0x22d612180149167)) (q (w 0x179445bc69106d9 0x86400a48b984be 0x184c13a82ba9177 0x22d611e88b4917b) (w 0x22fe0fc81e90165 0x230600686e90dcd 0xa0a461c69b0d51 0x231615d82bd042e))) (q (q (w 0x12a436f877b0e9d 0xcd41a648c7801a 0x232e19b834a9193 0x3436fc6e10dbd) (w 0x1b743bf86fa8dc3 0x1a2a466c00d013e 0x186419782bd019a 0x234628085a6919f)) (q (w 0x12c2467c245119d 0xcdc1a648d38ab2 0x235e0ed841a91ab 0x231246cc2330695) (w 0xffc19680b300e6 0x1aa416c8418918b 0xe5c46242d9874a 0x236e12f836c918b)))) (q (q (q (w 0x23760f782030165 0xd2a46fc2370695 0x154c2c448e18456 0x27c374870291c7) (w 0x1aba381c7490dd3 0xdc2472c6370a8e 0xd82473c5e50d22 0x4241b048e98776)) (q (w 0x23b60b483b091d7 0x19c37c877d0dd5 0x7ac2234067813e 0x87c2e646eb865a) (w 0xc4c337866b0526 0x23161fd88c48cd7 0x2ca477c5ff10f9 0x40c1af48f183fe))) (q (q (w 0x23d631b86a891e7 0x106a47bc52910ed 0x92400a48f9837a 0x97c2f248fb8482) (w 0x23fe0e6841e91fb 0x145a480c5690b11 0x14242e849038ad2 0x186412285cc920b)) (q (w 0x24260af83a6920f 0x1742485c4690ba1 0xf5420c490d8a16 0x244628385ce921f) (w 0xdec1bf81b5024d 0x24563bf874c9227 0x245e04f84a90df6 0x5aa48cc3df0d75))))) (q (q (q (q (w 0x23ec1b0491b8366 0x17762ee86b8923b 0x1ff248fc32d0d11 0x562490c393072a) (w 0x2022491c1030a6e 0x21ea492c7fd0402 0x208a493c8010c32 0xcb434149298c2e)) (q (w 0x24b608185109257 0x24be42f82011139 0x22d2498c7970029 0x1e6c00a49338f46) (w 0x24de27d85aa926b 0x172a49cc5370daa 0x13ec24e493b88be 0xe541cb8814927b))) (q (q (w 0x250622f85ce927f 0x1dfc39649438c36 0x25163c780148e5b 0x1c5a4a3c53702b5) (w 0x18bc25847178efe 0x252e10c824e9293 0x25024a6c20102a9 0xfd41d8494f8c2e)) (q (w 0x254e11e835a92a3 0xaea4aac3250165 0xde24abc32504e2 0x9b41bf495987ee) (w 0x25760d580b292b7 0x9b41bc495f8606 0x2566138895892c3 0x1b124b1c3f30165)))) (q (q (q (w 0x17dc2e0496587f6 0xcd41a749678b5a 0x25ae13682b292d3 0xaf44b6c2170029) (w 0xfec1be496f8576 0x25ce34d86aa92e3 0x1aa24bac3270165 0x25e634a89778c82)) (q (w 0x40c4bdc8b506bd 0x1964362497d872a 0x260632e80b292ff 0xdf24c1c2750571) (w 0x8fc15c4985881a 0xc2618480b2930f 0x2ca4c4c01b06a1 0xfbc1be498b84e2))) (q (q (w 0xaec10b82bc931b 0xff41ff80b2931f 0x13ec29c85aa9323 0x2656290885a9327) (w 0xb1a4cbc45f0a21 0xba617182e90c4e 0x266629b80fd02a9 0xde24cdc6410d5d)) (q (w 0xdf24cec2710802 0x6ac184499f880a 0x69c184c3b10766 0x26862b486ba834f) (w 0xeba4b1c3f112c5 0x100c1be49a38592 0x269e0fa8154934b 0x218a364c6c91125)))))) (q (q (q (q (q (w 0x102405949a987be 0x9141af49ab880e 0x26be05d841e935b 0x8724d8c74d0951) (w 0x18dc2e549b384d6 0xcb421f49b588be 0x5a420183b0936f 0x26ee34786aa9373)) (q (w 0xdba4dec64d0d6d 0x7d442e49bf87be 0xc9c34449c183e6 0x1a3c35d49c38cba) (w 0x271e35083a4938b 0x272624280bd0901 0x272e31186290b79 0x2736144820b04c9))) (q (q (w 0x1aa24e7c30b075d 0x185423b49d18d2a 0x1dfc36e49d388f2 0x275e2d685be93ab) (w 0x1b6e36d874b0951 0x1d2e06783050165 0x276619883290165 0x1fb24bfc3fb12fd)) (q (w 0x118424d49db8a42 0x19142e549dd80de 0x278632a85ec93bf 0x16aa4f1c21f0695) (w 0x2ca4f2c6d50402 0x19542f549e7824a 0x7bc101898093d3 0x27ae2bc86ca9303)))) (q (q (q (w 0x27b632c84770bd5 0x27be12384690b9d 0x1c124f8c60d1281 0x3407986d90efa) (w 0x6b406780b28e0b 0x1bfc3ba873693e7 0x27de04f83ed13eb 0xe4c4fcc3b706b5)) (q (w 0xcac1cb844693f7 0x4412949fd83fa 0xfbc1d8424d849a 0x97c300829684a7) (w 0x16fc34686a893ff 0x11402383709403 0x281608b889a9407 0x2382478c1ed11e1))) (q (q (w 0x1a342df4a07866e 0x14c409b4a098d5a 0x6bc0b64a0b80c2 0x12a43728750941b) (w 0xa6a3a8c7610dcb 0x9b41bd4a0f845a 0x284e30e868a9423 0x17320a2c1450565)) (q (w 0x18409d4a158c1e 0xdea50cc1cf142f 0x73420d4a1b878e 0x1d3e3a784a8943b) (w 0xa6a50fc60b0b99 0x133c2e84a218636 0x9141c8835a9447 0x289e0ea841e944b))))) (q (q (q (q (w 0x5b2514c27506f5 0x4241ae4a2b8366 0x28be081835c945b 0x178a518c31b083d) (w 0x1bec04f4a338b5a 0x14b62968a188df7 0x179a50cc1cf0b19 0x45c1b74a3588de)) (q (w 0x244e1368912946f 0x233251cc23312d1 0xd2a51dc113021e 0x16d44634a3d866a) (w 0x1a3c3564a3f8b66 0x290e1de83589483 0x2572522c27106f5 0xc361bf837d061a))) (q (q (w 0x14424aec4f1090d 0x4e2523c55b0a66 0x148444d4a49940a 0x14a444d4a4b9142) (w 0x28da527c7d9149b 0xcd41b84a518792 0x295612a838294a7 0x12a252bc62f0d11)) (q (w 0xe441ac47558eaa 0x296e2a986aa94b3 0x14ec2884a5d8d36 0xb40a5807c94bf) (w 0xe2c4ac414b8192 0x298632c85ea92b3 0x1462377c77b0ddd 0xf1c1b64a63821a)))) (q (q (q (w 0x1cfe3bd873e94cb 0x1b663be86d90019 0x1452533c6950d75 0x26ec1a64a698aca) (w 0xcbc03b82ba94d7 0x29be31982d294db 0x111a3cbc7970165 0x1a543554a71865a)) (q (w 0x29d630b85ca94e7 0x1a2253bc9bb11c1 0x35253cc4e909c6 0x10340594a7b80e6) (w 0xcac4aa4a7d8816 0x1e2c30487a292ab 0x27ae4c889ea94ff 0x2032477c8ef1001))) (q (q (w 0x23be47786090bfa 0x1a1a540c33511c1 0x1b4c2c8857913b2 0x13c27289ec9507) (w 0x196430585ed14c2 0x8dc115880a93db 0x2906520834a950b 0x223c36583c711b5)) (q (w 0x13a42738833100a 0x2a261dc87de950f 0x2a2e1fc83f70165 0x2ca546c10d0a2d) (w 0x192c35c4a8f836a 0x13444a44a91878e 0x174a4a4c6890d16 0x4944c54a938c32))))))) (q (q (q (q (q (q (w 0x29924c5c37d06f6 0xcd446c4a6584aa 0x2a5e1cb8448952b 0x1a2254cc1bd0889) (w 0x111254dc6110cb2 0x15a44244a9d87ea 0x10fa54fc84b10a2 0x184441d4aa1873a)) (q (w 0x2a9628985e69547 0x1bfa553c36b0a31 0x27d404f46ff8eea 0x552554c3eb13eb) (w 0x138c2d44aab80a6 0x28c2094aad89ce 0x1df438f4413814a 0x27c0ef871f8df2))) (q (q (w 0x1c7e38f809e955f 0x2ac636886590d05 0xfd41dc88ed13b1 0x2ad631b86869567) (w 0x2ade2b8856f122d 0xec255cc3f50d95 0x2acc54e4abb82d6 0x14043434a9d8772)) (q (w 0x18bc3624abd8662 0x131c2688686957f 0x2b0e34a86ac9583 0x572562c6570d89) (w 0x211c3cb4ac780f2 0x13402783788f2f 0x2b2e32e86869593 0x2b36026804f0705)))) (q (q (q (w 0x24a567c4ad05a5 0x5742698ad18066 0x1dc2269c07314f6 0x12a4328874d0efe) (w 0x3436f87188e9b 0x1cec3b746df82ca 0x1b9e00685b70dce 0x1b2a38cc1650755)) (q (w 0x15e42d38ad38ce6 0x2b5e34885be95ab 0x17924afc0cf12bd 0x97c14b4ad98c96) (w 0x1b7636e800c95b7 0x245625489150ec9 0xfa256ec11706e1 0x8c437049f593ea))) (q (q (w 0x1b3256fc33b0672 0x27543874ae18c96 0x1bfc04f49d5801a 0x2b8e08b85168dff) (w 0x111a572c5ad0bc9 0x2ca573c3fb0da2 0x12c0a54ae989fa 0x29be1858a6e8297)) (q (w 0x198a040c04b0101 0x139c2bd466389d2 0x15f6273857c8af7 0xa0a2bfc4e70afd) (w 0x13c13e4283809e 0x9fe027827e84fb 0x4a2140c04f0501 0x1340934129809a))))) (q (q (q (q (w 0x140e2718502824f 0x1f2041c04b0105 0x12c03d407d8096 0x1fe025807e80f7) (w 0x1d2a4f9c4e713e5 0x1014366474b89d2 0x47e022811e95d7 0x48a090c0450241)) (q (w 0x136c27a4123808a 0x11c6024847089eb 0x11d2239c04908e5 0x10c03144758092) (w 0x196021806480c7 0x116222bc44b08ad 0x137c2ba44598896 0x15ce26f85728aeb))) (q (q (w 0x19422bbc4df0aed 0x136c279465189c2 0x194e270865289e7 0x99a2dbc44f0b6d) (w 0x11408e4267808e 0x9960238264823b 0x255a134c04704d1 0xcf44df49578716)) (q (w 0x275e2fb89d6937f 0x27724e6c0431399 0x80449c49dd8a6e 0x29b630e8a6c9273) (w 0x19a375c3970dd5 0x2bc0d340678086 0x69e2278a3e815f 0x28ea3a6c4e10e99)))) (q (q (q (w 0x29e44a44a3b808a 0x262e1c7898a9293 0x3251fc4e71505 0x1bf404f400d8dc6) (w 0x1be637c809e8dc7 0xd1a04fc701013d 0x1d4c25443478e62 0x1bf63b785b68953)) (q (w 0x1be22dbc76d0b6d 0x1dfc37a46f98efa 0x1c063bf87068deb 0x26c236ec77f0db9) (w 0x1dec3a247078efe 0x1c263bd87088e63 0x1c9a388c77b0e21 0x1dd400647278ef6))) (q (q (w 0x1d163b48746801b 0x1d6a378c7690de1 0x1da404f47478ed2 0x12a63b484a8813f) (w 0x1c3237bc73b0ded 0x1cec38a470d8e76 0x1c7639d871c8e2b 0x1ce2395c73b0e55)) (q (w 0x113423847398e76 0x11ce226847288e3 0x11c223ac44d08e9 0x1374239447189ba) (w 0x11d626e847488e7 0x11da39dc7a90029 0x139423c447789ca 0x1d4e3cf801488f3)))))) (q (q (q (q (q (w 0x523adc0510029 0x1e9c00a47698082 0x1dbe3d484b08edb 0x523bac4e513a5) (w 0x1e2c00a477b8f46 0x1dfe3de80148efb 0x523d4c7b50029 0x1ee400a47878f0e)) (q (w 0x274e3d680149363 0x52541c7930029 0x1ec400a4aed8f06 0x2be05480ae95df) (w 0x231254ec6d11539 0xcd41b648c587fa 0x2bce19a836e95e3 0x1d3a57ac12902a5))) (q (q (w 0x1aa42a685550d2e 0x1ac06a4af78d5e 0x2bee20283ae95f3 0x2bf619c833b0dc1) (w 0x2bfe03a84ff01a9 0x1f32580c4050769 0x21e2581c52f0a56 0x2c1658187d30a62)) (q (w 0x2c1e29285310fa1 0x23de58388f70f99 0x2c1e3ec853110fd 0x2c2641785310f89) (w 0x1f4a585c5211105 0x2c3645588950a52 0x2c3e41b852f0f89 0x2c46576852913a5)))) (q (q (q (w 0x2c4e43a852b110d 0x1f3a585cb0b110d 0x233258ac8870a5e 0x1a2a58bc7530eda) (w 0x16aa58cc5010d9e 0x233258dc5010d9e 0x2c7643588850f5e 0x202258fc1af0251)) (q (w 0x17aa590c89d0c0a 0x96c1b64b238cbe 0x8bc14d4b25867a 0x13743818474964f) (w 0x95c110829688eb 0x96c18a82988e07 0x95c51d4b299476 0x2c961ed8b249657))) (q (q (w 0x15ca596c5630d8d 0x96c5954b2f8ece 0x2cc618d84189657 0x1942484c9090311) (w 0x18b4599c09f0eee 0xb0c2da8214966b 0x4d402d8a3a966f 0x76409d4b398276)) (q (w 0x15b448b4b3b80b6 0x16b42f34b3d8ace 0x1b8c3988472967f 0x2d0e4d088349683) (w 0x12c25a2c6a11341 0x7343f74b479066 0x43409b4b4983b6 0xd7c1bf8b4b81c6))))) (q (q (q (q (w 0xa6c14c821f04aa 0x2d3e11785be969b 0x26825a8c81d0961 0x1d5a5a9c6a1079e) (w 0x1b8a5aac4f30db6 0xd425abc3d707b2 0x192c2f54b598456 0x10c09b4b5b88da)) (q (w 0x21642584b5d808a 0x954086838296bf 0xa4c12a85ec96c3 0x117430685ca96c7) (w 0x117622e8a7496cb 0x1ca25b3c3e30d75 0xfe44ec47478e8e 0x2dae1e786ba96d3))) (q (q (w 0x2d9a5b6c8050961 0x1a4a5b7c6a10ada 0x137c35b4b71889e 0x1c7c0f14b7389c2) (w 0x6540cb86ba96eb 0x1a840d08b6696ef 0x1a845bb813516cf 0x2dee3b2857296f3)) (q (w 0x2df618c83cb0831 0x2dfe0e283cd0835 0xa6a5c0c3130525 0x162a5c1c0550052) (w 0xd725c2c4db09be 0x10c09c4b87870a 0xcf44164b89808a 0x18414b4b8b96e2)))) (q (q (q (w 0x2e3e1e78b30971b 0x2e46149801d0531 0xe9a5c9c1d50835 0x87c1494b95866e) (w 0x29561e38a54972f 0x71c5ccc19f0269 0x2e761c2835a9737 0x1bea5cfcafd0e9d)) (q (w 0x1b125d0c3e707ca 0x4341be4ba3878e 0xc4c2224ba58a2e 0x2ea627d85a6974f) (w 0x4ea5d5c2550bc9 0x169a5d6c05b0396 0xc7414d4baf89f2 0xe141fd837a9763))) (q (q (w 0x2ed61ee836e9767 0xa625b0cb610531 0x82c14c4bb784d2 0x71420d4bb98536) (w 0x2ef60eb86e29777 0x2efe11082570525 0x2b562228ad513b1 0x1b84507c055141d)) (q (w 0x2da42214bc1977e 0x4ea5b4c3850892 0x1ecc48b4bc380ba 0x1e425e2c88910da) (w 0x137c2c34bc79406 0x6641d344db89b6 0x1d463a885569793 0x2f2e44e86cf1149)))))))) (q (q (q (q (q (q (q (w 0xc845e6c1d7083d 0x1ebc4358916979f 0x1eec438891697a3 0x2f5605f813a97a7) (w 0x236a5ebc3df0d71 0x197c3664bd9867a 0x2f7611186dc97b7 0x18445efc2790bd9)) (q (w 0xc641eb841897c3 0x2f961b5829897c7 0x2f9e3c287e5122d 0x2fa63a785b10dc1) (w 0x2ed25f5c25506f5 0x1d325dac33d0226 0x6441d34bed85e6 0xbec17982928323))) (q (q (w 0x2fc629e8a6697df 0x6461e681910835 0x2d3a5f9c3410d25 0x22145e84bf58b5e) (w 0x2fde32586b697a3 0x1a025fcc08f031d 0x18a4349448b8916 0x1f9c082877a97f7)) (q (w 0x1f7c0828a8297fb 0x30062b1851497ff 0x189c0b2871d0ea9 0x374313c3a5074e) (w 0x19045a7471d874e 0x8b418e8a3a9807 0x27fc38183710532 0x3016030860104be)))) (q (q (q (w 0x2d6e28a8b5b0d6d 0x1f82603c5690d6d 0x10145624c09877a 0x97c2f34c0b8d9e) (w 0x303434888da981b 0x45c1b94c0d8c02 0xcfc1a086dc981f 0x45408888cc9823)) (q (w 0x3056167821c9827 0x2fd260bc38906fd 0x9ec4f34bf58c76 0xe34545837b06fa) (w 0x306634786b893cf 0x4ea60dc0ed0699 0x2ba260ec05501d6 0x2ba62d285ab0af2))) (q (q (w 0x307e2ac84f90b55 0xdba610c2551435 0x25d2611c33507aa 0x86c1694975865e) (w 0xd3e11d834e984b 0x11c2612c3071849 0x106a613c6dd0e86 0x30ae1e98c298392)) (q (w 0xed41d783b902d5 0x30be34d8828985b 0x2962618c0610911 0x8f44984a59848a) (w 0x11bc6064c338486 0x30d60e78134981b 0x146261bc3871225 0x45c2938c3988de))))) (q (q (q (q (w 0x7dc19584489877 0x30fe0ed841e987b 0x15f2620c21f06bd 0x310e36186c50372) (w 0x146a622c46f0bc5 0xc143314c4788da 0x145a182c68b0d02 0xaca624c1170a46)) (q (w 0x31360298c4b8626 0x107a627c69f122d 0x1a746274c5183ba 0x1be43798086989f) (w 0x314e115829a8de7 0xd8262ac6590be5 0x9e41c14c57843e 0x15a42b589f698b3))) (q (q (w 0x317634686ac98b7 0x17a262fc0d70239 0x73c4714c6184aa 0xb401c82b898c7) (w 0xd4456f834c98cb 0xf5c1ec891695bf 0x31a6071835098cf 0x27c42888c6b843e)) (q (w 0x87c1a84c6d88be 0x2eae3258baa98df 0xdf2638c6390e9d 0x2b5c1a54c738352) (w 0x2bf4073834c95af 0x31d637d86e30dba 0xd2c63bc0ef15f9 0x2fbc3294c7986a2)))) (q (q (q (w 0x31f619c834a98f7 0x245a63fc68d0b79 0x3142640c56b0aca 0x77448b4c838642) (w 0x107c61583d1190b 0x6f421f4c878832 0x160c5334c89878e 0x32362c186aa9917)) (q (w 0xa1e1b682870695 0x12fc647c5490e9d 0x1aaa648c6ab0d52 0x32562a48c938d32) (w 0x325e22885470a21 0x32660f980fd02ad 0x1aba64dcb1f0311 0x324c6434c9d8a92))) (q (q (w 0xcd41438418993f 0x32861ea8af0850f 0xdc2651c68f0d51 0x3943704ca59822) (w 0x2f965f28138994f 0x1a2a654cc110df5 0xa2409b4cab8a06 0x96c12b88cc995b)) (q (w 0x15242a78706995f 0x32ce3b285749963 0x145a65ac46f0a35 0x71c09c4cb7832e) (w 0x32ee2a789169973 0x213265ec335146d 0x6f42234cbf8c82 0x82c3704cc1878e)))))) (q (q (q (q (q (w 0x190c48b4cc38e9e 0x1aac35786970d32 0x1a5c31e86a8998b 0x15242a78755198f) (w 0xf441e986e9198a 0x3326105834a998b 0x260622389810d95 0xcc44ec866f13d5)) (q (w 0x332e3478a3693d7 0x260446e85991595 0x16643654981888e 0x166646e865d0d0e) (w 0x1452565c5bb0d25 0x2e42c54ccd88de 0x6e43624ccf817a 0x321a668c6590d86))) (q (q (w 0x327a669c5490a9e 0x1aac35786970c86 0x1aa264fccc719a6 0x182c5304c7f98fe) (w 0x335600f845899a7 0xd6a66bc1f3152d 0x79c0594cd9848a 0xcb41c882b499b7)) (q (w 0x336e0fb8cda99bb 0x170266fc2290dc1 0x2122670c34b0d22 0x3a41a64ce38a2e) (w 0x8ec57e86dd19cb 0x1a4446c42298452 0x9d41c7837a91b3 0xbcc17785e499cf)))) (q (q (q (w 0x30c0d186e299d3 0x33ae178858d0b12 0x5740ac81a912e9 0x33b61c782750576) (w 0x33be0ae81a902b1 0x17b2678c1b70af9 0x4940ad4cf38cb2 0xe3c4c14cf5871e)) (q (w 0x33de4dd834a9307 0x1b6636c873d08ad 0xd4267cc65712c9 0x33f60768cfb846e) (w 0x8dc3208ca30695 0x15342aa8c7099ff 0xce44dd86e10d52 0xd2c07480f10d1e))) (q (q (w 0x15346494c7186a2 0x154c0768a6a9927 0x340e2a9899a9a03 0xe02682c33511bd) (w 0x2a2c0598381824a 0x341e1cb832b064a 0xdfa2d7c5af17d1 0x159c2c44be984ea)) (q (w 0x11dc530454b8a96 0x342611b8ad694c3 0x18e43544d0b8c82 0x32b41b84d0d8d2e) (w 0x24de2998936995b 0xd6a687c22b0ff1 0x13545114d118482 0x344e1ea86ba9447))))) (q (q (q (q (w 0x15a42f1868d0d6d 0xf400a4d1588de 0x1fae3f584b09a2f 0x17c268cc4050781) (w 0x346e123823f0eb6 0xae268ec69514b5 0x56a68fc2b50196 0x56a690c157005a)) (q (w 0x9e41bf4d2380fe 0x3f429b85109a4b 0x34a60d781269a4f 0x245c0b286a3074d) (w 0x23320b2c6ff0e36 0x105c1d2820d05da 0x139c36142ed83ba 0x15b435d4d2b89d2))) (q (q (w 0x2a32696cba10df6 0x19743624d2f8ac6 0x1102699c3fd1a63 0x13ac2c34d3587de) (w 0xee466d843e9a6f 0x34ee1de8b869a73 0x1dfa69ec3bb06b9 0x250269fc23d0486)) (q (w 0x90c5764d41848a 0x3516266868a9a87 0x1c46a3c2470579 0x352e32786b89a93) (w 0x6bc1294d4d87ae 0x9c469c832b0166 0xfbc1dc837d06f6 0x353e11286e0835f)))) (q (q (q (w 0x1c603884630931 0xdea6a8c6370b99 0x526a9c2710816 0x13c1bf4d558216) (w 0x87c6254d57809a 0x35660858aec9897 0x336a6adc46f0fa1 0x3576224844107fa)) (q (w 0x1ada6afc4050d89 0x6d41bd4d618d2a 0x15a428a4d6386fe 0x114c22a88c69acb) (w 0x35a66868c909acf 0x28d62fc85ad1469 0x16326b5c4f10b15 0x2cfa6b6c4f103ba))) (q (q (w 0x9bc2f64b3f8bf2 0x35c6085835e9adf 0x1104221832519b5 0xcac03582bc9ae7) (w 0x9c4200837a9aeb 0x35e61f7837a9aef 0x35ee68f807d0571 0x35f6052807d12ad)) (q (w 0x11da6bfc9ef1361 0xbc15a447780a2 0x255c13883251afa 0x360630785f09afb) (w 0x17e42df4d8384ea 0x224c2584d858b5a 0x17c02c88cc9b0f 0x362e31b86ae9b13))))))) (q (q (q (q (q (q (w 0x2f725ecc3c917b1 0x2f761a6834b01e2 0x30d26c6c3c90835 0x1c1261ac1170a46) (w 0x32403f4d8f8036 0x364667781288193 0x3fc6c9c24306bd 0x16c02a8ca89b2b)) (q (w 0x365e10d827e9953 0x107c1e581dd0dc5 0x14423c4d998832 0x1dd6028877488f3) (w 0x2ba6cdc8470961 0x12423a40af8146 0x1176323845c88eb 0x3522699c6d11a65))) (q (q (w 0x186c0384d498c36 0x2cde1a18b3680e3 0x31ca6cec3371835 0x186c6a04d9f881a) (w 0x35f61c58d7c9a83 0x346a489c0131225 0x355c1864d1b8c1e 0x2f9e3f48be6861b)) (q (w 0x27aa5e9c89117a5 0x112c36c49eb8cfa 0x6be1c581ae8db3 0x2c5a59ec4df1679) (w 0x14bc5cd47698ed2 0x2ab65568ae8962f 0x304a55bc4df156d 0x11c6574ae9808a)))) (q (q (q (w 0x304e26f8c809737 0x359a62dc4df18b5 0x10c6544c818896 0x2b5636a8ad49953) (w 0x1662657c61319d9 0x1b544c045998daa 0x33ae5c28cea9303 0x54a61bc013186d)) (q (w 0x2c9a676c39700e6 0x271446d46078c0e 0x78638f81e0964f 0x2d3a38fc38d06f9) (w 0x88c3704d678b5a 0x3ec69e4da18462 0xd2c63b8d689a7b 0x153c3574c7786a2))) (q (q (w 0x300a6d2c63f1b47 0x16b43fc8da78bf6 0xc0c0658a8e9b53 0x2a3e02584490886) (w 0x36ae0fb8089031d 0x297a6d6c631075d 0x1a243028d671546 0x2a8e1c8843b0ff2)) (q (w 0x17326b3c0fd0739 0x19142e84daf8c8a 0xebc1678a829b63 0x36d64b988289b67) (w 0xeba6dbca731079 0x36e64b182cd859a 0x20f46ddc54714e5 0x36f454e8db49b7b))))) (q (q (q (q (w 0x36d62a387931066 0x20ba5a1c6951685 0x17d4228848f1862 0x2d0c41e448f89d6) (w 0xd82618c3c7106e 0xcc44c84dbd8492 0x36da6dfc4490886 0x20cc6da8cdb1a66)) (q (w 0xb326dac5470f26 0x27c3bb42cd87e2 0x36de02d813887e3 0xbf435b4dc183b2) (w 0x79c4ec4dc38d76 0x35763688d5d1b7e 0x371636886570d95 0xd846e3ca071021))) (q (q (w 0xcb46e4c7f91052 0xd646e34dcb888a 0x371e19684390ff2 0x1d3c1d582c30dc1) (w 0x29cc073854f0a92 0x20443e28337069a 0x10fc6e48391072e 0x372c36a88371b8e)) (q (w 0x18846e2883d0d42 0x5a40d88829168e 0x20c43c8882d0366 0xd400b818902be) (w 0x5b26e3cdb5031e 0x2cc6da81891b72 0x36e65a388330f26 0x372637086430e9d)))) (q (q (q (w 0x63c0478dc71b71 0x11744174db99b6a 0x331c3a6883908de 0x14546038dc312f2) (w 0x20d453985690a92 0x20f441b85110a3a 0x12cc41686d10daa 0x9041b04dc78d36)) (q (w 0x25e440888391b97 0x20e26e6c83d140e 0x196441d8da90b96 0x1fe46e686cb0cde) (w 0x2a0c6e38445065a 0x6240b681b30362 0x36e426a808d099e 0x6c64148db5031e))) (q (q (w 0x5a405989a31505 0x1e4c41981b112c6 0x36d40c7808d0312 0x276421f41b19b72) (w 0x2042337c96302d2 0x36a6071810911aa 0x4244084db98362 0x258c33783b09b8f)) (q (w 0x1e4c4198db91052 0x38c67d8dc68cdf 0x5a44d180b29b73 0x268e3c988330762) (w 0x371e3228647168d 0xe401d8a930739 0x5bc5418bff01f2 0x36e441c89a31b8e)))))) (q (q (q (q (q (w 0x6c43c9883312c6 0x3e41ce466f8cde 0x268e0b78a8317fe 0x20a25ffc1091acd) (w 0x6c60d8866f1b52 0x19be32286570d0d 0x20cc54e88d51051 0xeca6b3c0e30f26)) (q (w 0x186433189a3059e 0xece343868b0c16 0xecc4d1c645168d 0x5fc0638cfb1072) (w 0x104c07180a50116 0x359c0d88331088a 0xaa410e40c79022 0x20e4541839d047e))) (q (q (w 0x35467d814d005a 0x53640880e30662 0x5fe648823515f9 0x5342808b43106d) (w 0x104c063818b075a 0xcc46da8445078e 0x20446b3883d0362 0xd44663817e818f)) (q (w 0x1b5441b814d869a 0x359c41e8695018e 0x20c43c8882d1022 0x2042063c10901c6) (w 0x1e444168109029a 0x20dc34a80e31062 0x3574224883d0daa 0xcc43c98833018e)))) (q (q (q (w 0x36cc5a340c78362 0xd2c16d86a8829b 0x5320bfc3370756 0x63c04586b11862) (w 0x6c46da80c71b56 0xf8416083a88553 0x331c2a4854f122e 0xb0634a8b6f14e6)) (q (w 0x20b416082a91051 0x6c405a88310f22 0x36d4063818902be 0x15fc46842a9906e) (w 0x36d405182a90daa 0x5b2154c6b10362 0x624154883d153a 0x20cc0d880a3018e))) (q (q (w 0x2352063cdb50f26 0x196c41d41b181c6 0xaa62fa85f70d12 0x275c41d865b1545) (w 0x20441c887f9045e 0xaa621d82a91a16 0xaa46ae89791079 0x191c26684c91072)) (q (w 0x36d431b8dad168e 0x79c4ec81fb03e6 0x5f43c9883319b6 0x29d452f42a9818e) (w 0x1194234814c8583 0x53667f88390582 0x36d40a6835d1021 0x31c0be81fb03e6))))) (q (q (q (q (w 0x124c52f43a98552 0x1a1c341848f0a22 0x1fe44e78b0f0f8a 0x27640a688110722) (w 0x20cc66d81f302fa 0x10ec0f381fb0f26 0x36d415480c70752 0x1a242648682829b)) (q (w 0x1e4c419830882fb 0xe7430c88388553 0xc262fa83491a16 0x31c0a681f70551) (w 0x8943708c90829b 0x3bc073834b198e 0x1e444168337069a 0xaa635087c51062))) (q (q (w 0x2a0a1d4cda906b9 0x20421d6c23d0486 0x357441e82a90752 0x1e4c41981fb106e) (w 0x53441480c703e6 0x39c0d386928753 0xd342a4854f01de 0x196c41e883b14e6)) (q (w 0x30bc18486830cba 0xcdc3e288310f22 0x18dc46143099052 0x204441b83090767) (w 0x336c47583099052 0x20cc3c981e713b2 0x10ec0a681fb03e6 0x32aa209c0c70752)))) (q (q (q (w 0xb042e4846508be 0x123c4bb8838891f 0xc26617830906aa 0xc2431b8c2f0d51) (w 0x5341d4843b0826 0x336c0fb81e713b2 0x7cc0fd87931066 0x14420a6cdb5018e)) (q (w 0xaa44084309898a 0x20a40fd883703e6 0x5344c8883d12c6 0x20cc06381f70f26) (w 0x5342158a2c8553 0xeba063c2a9018e 0x904541414d87ea 0xd561b082a98492))) (q (q (w 0xdb21d4c0f115f9 0x1ad428a441387be 0x11bc29288db0bd2 0x257221dc60104be) (w 0x151c520448f80be 0x132634a89a08927 0xa52266c9d518bd 0xdea14ac2fb05e6)) (q (w 0x50613c8c590282 0x257645182331049 0x273e41186050fed 0xee461e89631ae5) (w 0x104e19e841293ab 0x7cc44385530fd5 0x2a0e25784ab0402 0x224a551c1171105))))))))) (q (q (q (q (q (q (q (q (w 0x19d45a1c9d11a56 0x30f64e888929863 0x17aa62cc5291105 0x2742272c4e909ca) (w 0x43c1b84cab8c6e 0x13a455c4d5d8682 0x18dc6184ab989ce 0x359e3688c3c9863)) (q (w 0xcb453c4d738c6e 0x154c3574da98c32 0x5e426086f29b57 0x2dc0ca83d1045a) (w 0xb9417386af1066 0x224c575841f0832 0x13a4354831b0d2a 0x5e63d284d909ce))) (q (q (w 0x130627384e90d99 0x13046d6c3c70831 0x32ea260c90f1126 0x1a6436788871856) (w 0x1abc3548cc71126 0xc5c18f868913a2 0x138c27484c10626 0x186443387a509b2)) (q (w 0x275a0bcc179100a 0x45c61c44c1846e 0x36ce121873a9977 0x10644e883c70d91) (w 0x3372364c4e709d2 0x36a26dac619048a 0x1f3a6b3c6371ace 0x5e26dcc88711ae)))) (q (q (q (w 0x2bac20c883305ae 0x1b341a58d9b078e 0x1aa4449868f0d36 0x139c25584e913a2) (w 0x359c42c8637095e 0x5e625784ab0c92 0x1b3c6dc83c70d99 0xad41ca89d11126)) (q (w 0x18dc27384e90cf2 0x19e66d6837a85af 0x1b2653c83130d91 0x18dc0bc881d05ae) (w 0x19246b388590c32 0x13220bcc4af0956 0x91c39d42d7878e 0x12ac3248179047e))) (q (q (w 0x16e43244179895e 0x1b226b3c4af0956 0x18dc6b3888b0c32 0x21646d486488d93) (w 0x1b2625784ab0d92 0xf446b3c31f122d 0x20cc1b68c2b190e 0x366c4438aeb0a9e)) (q (w 0x1a3c34d86990d9e 0x1aa466386af1126 0x139c25584e913a2 0x219c3d284d9095e) (w 0x35cc12a88590c6e 0x5e640281790d92 0x211a364c0d706e1 0xfec3654d739186))))) (q (q (q (q (w 0x36e610f89d69b53 0x1a546cd8aeb1125 0x139c25584e90d36 0x1b4455c4dc7895e) (w 0x373e11982969b9b 0x243a6e8c27f0705 0x2ae46b94dd38636 0x35ce4e888930da2)) (q (w 0x1aa46e38c9f1065 0x1e9426c86cf110e 0x29e461e831b10ce 0x29c6b988590666) (w 0x5e414286370162 0x1396272888e82f3 0x36a253cc9d71115 0x211a61ec4e709d2))) (q (q (w 0x20cc55c8a87067a 0x2ae612a85f2950f 0xa5a0bccc3102f1 0x145c28a836b08fe) (w 0x1a3444185691342 0x2d3c2e288751626 0x221c4eb888f0c22 0x275a618c22f0bea)) (q (w 0x3ec69d4d73845e 0x12ac2a987eb1bab 0x32242c44dd7895e 0x10fa644c5691342) (w 0x26841e38c891506 0x281c4234c898d2a 0x37663f5881d0772 0x322453985531bae)))) (q (q (q (w 0x19f436888931106 0x221c1c684af0956 0x3764221467d9616 0xf1c54185531bae) (w 0x12bc25584c914e6 0x30f44498887071a 0x224a33ec67d1106 0x80461e85a71b76)) (q (w 0x138c273867d0daa 0xd6c21985a68cfb 0x207453983850a8e 0x18414d821f0456) (w 0x1904445861710ea 0xc4c27184e713a2 0x17d436a8c3d1126 0x1b54343867d0f9e))) (q (q (w 0x2a0e271817909d2 0x331c2a4854f173d 0x1e9426c8a7711c2 0x42469d4b9f90ce) (w 0x36a269dc7eb187b 0x36a627384e90da2 0x12bc2558c631a75 0x36a4449856918b2)) (q (w 0x375e07783509a77 0x27d26ecc22b173e 0x136459d88d5162e 0x13644fa4b178f4a) (w 0x19343834ddb8f4a 0x13cc3088759111e 0x15242a7806110ea 0x4542c4858b0272)))))) (q (q (q (q (q (w 0x219c26c8ddb038e 0x368414d4ddb8ad2 0xfa42c587350186 0x376c04b805b03b2) (w 0x15a42fa88670f4a 0x188c6d08c909bb7 0x376c19b89d10696 0x35846e18b1701ce)) (q (w 0x34ec40e8dc70992 0x220c6d488930ad2 0x1f3c62c8a83110e 0x1e9426c83630cfa) (w 0x220a33ec85910ce 0x34aa541c3df168a 0x20cc54188930da2 0x32a44fd87ce9507))) (q (q (w 0x20741498299043e 0x219c26c833506ca 0x21d403087ce962f 0x222c40e861713f6) (w 0xa6410f822f0456 0x27ee18985f50526 0x182c44586411861 0x224c4fd825f111e)) (q (w 0xdac28b4c319b9a 0x2c4c44189a10ad2 0x1a5412f888f0c22 0x2a0c6cd8dcd1126) (w 0x20cc2c084af0956 0x3ca695c8590cfa 0x17c06b8d2d0e02 0x8cc638837100b2)))) (q (q (q (w 0x136419a8a391b9e 0x1c0634a88670f4a 0x28e61db83931911 0x1844445870110e9) (w 0x1c0609585f50c16 0x185c44585ad0d25 0x1c04447843b10ea 0xf9451c881d066a)) (q (w 0x224c34a85211342 0x21642c08c311b9a 0x12ac5418d9b1106 0x216433e8833095e) (w 0xa5c01281368e03 0xf9c6968ca91822 0xdc41b98dc107ca 0x2a8c43387a509b2))) (q (q (w 0x34ac38087cf162a 0x366c6e688930d2a 0x17d425784ab1506 0x160433e883310b2) (w 0x27ec20988468e03 0x27ec543889293f7 0xa14305888f04be 0x2d0a4fdc6d51066)) (q (w 0x1b544fd888b0c82 0x1c0444386d50d0e 0x5e427184e90cfa 0x25e4449467d90b2) (w 0xcb444586870da2 0x216433e88050c32 0x19f60bc84e309d2 0xcca380c3891a79))))) (q (q (q (q (w 0x29c4bc888b0c32 0xdca4fdc4150162 0x27ec3434a3984be 0x138c27486b10dae) (w 0x160433e841502f2 0x2a0e6e3897693f7 0x1a6448b8ce9190d 0x1abc3558d6d0c7e)) (q (w 0x16b443387a509b2 0x15da543cc2b1a1a 0x30c2f1858b08de 0x1dc4374865303ba) (w 0x1d543838ce90eca 0x2a1c2a4854f190e 0x1e9426c8d0d1856 0x2a0c41985ad10ce))) (q (q (w 0x222c44788751626 0x17d430c86130c3a 0xf1c5984a838b02 0x139c27486cd150f) (w 0x27ec4498a83100a 0x77437449fb8cfa 0x2a8e08488e89507 0x36b2589c31b187d)) (q (w 0x1a1c3658b158626 0x138c27384e90d9e 0x87c5514b4382f2 0x18447f829b0fd6) (w 0x14d429987cf10ea 0xf3c0de8d9b0b46 0x139c2558419083e 0x221c18d84af09c6)))) (q (q (q (w 0x17d46e386ab0a8e 0x30c64438b431126 0x201430c89771115 0x27ec33e8dc71862) (w 0x2ddc05f89169863 0x188c17984bf0a7a 0x1ae44e88a730836 0x1a541ea890f0d76)) (q (w 0x1e9426c8b431126 0x221c618883310ce 0xd2a4fdc67d13f6 0x18943494c3195fa) (w 0x4ec00e835098e3 0xf646c44c8981de 0xce419d84190536 0x2f8c11588e10636))) (q (q (w 0x186430b880510ea 0x2d0c67f88931116 0x17d443387a509b2 0x2e7c02c829a9687) (w 0x201443a822b0636 0x33fc44586190c2e 0x20745a188870bea 0x314233ec67d13f6)) (q (w 0x8f46d949fb863e 0x3641764b4386be 0xe9c01284190836 0x232c46a83cf0d42) (w 0xa62176c33716de 0xe241ae4c5184ba 0x222c3208a789a57 0x1cec5ef8d11111e))))))) (q (q (q (q (q (q (w 0x34ac1ad80ff043e 0x1faa39dc4e90712 0x38c535855301fa 0x222e44384af0956) (w 0x1fac35585470311 0x5fc0de81d502be 0x1b5c5758847083e 0x12ac274832d10b2)) (q (w 0x221c18984af09ce 0x5c5fc415f9b8e 0x12ac1998b9f087a 0x1fac40280b1014e) (w 0x12ac35585470aa6 0x57c6e38887095e 0x1cec40e415f9116 0x3ec5a1415f82be))) (q (q (w 0x29c1c483330782 0x145a053c4350162 0x220c388858318be 0xd340e48d990d56) (w 0x29c40e8337083e 0x216436b8aeb108e 0x371c585815f086a 0x136427384e906c6)) (q (w 0x221c09583130f4a 0x2c61898418814f 0x219c3d284d9193d 0x32620afc8870626) (w 0x154c3f580fd1936 0x12bc2558a730a8e 0x2c5c21d84e48e77 0xf941ef83e71b36)))) (q (q (q (w 0x220c43a84c90c12 0x20cc25784ab0a6e 0x201444988870e76 0x10d421e84390da2) (w 0x20cc0af8859065a 0x1a043428313014e 0x13a427181790cfa 0x57e1c4835e814f)) (q (w 0x107c2a381bd0b45 0x10f627184e714e6 0x14d444988590626 0x1a1405386d50d9e) (w 0x138c0bc867d0d02 0x11bc32840a789d2 0x220c43a86b70a2a 0x155c29984a70a7a))) (q (q (w 0x1ba43b187790b02 0x10644e883d70c86 0x107c0e681d7038a 0x1a5462c843d14e6) (w 0x1b5436788591126 0x1a1418987a509b2 0x138c0bc867d0d02 0x10f605387cf09d2)) (q (w 0x1faa26cc313187d 0x376440e8d1d145a 0x10e436888051126 0x136442c832d086a) (w 0x10f444384af0956 0x5e433e86810d0a 0x29c3e784e909c6 0x5e629e86aa814f))))) (q (q (q (q (w 0x290a21cc21b04f9 0x3fc1ac443d81f6 0xea61d483508957 0xe34257c1f3087d) (w 0x138e1c98a2e89b3 0x5b2272cb9b06e1 0x46436e44e78746 0x19f62aa86ae89d3)) (q (w 0x5239dc20b1199 0x23023b1c35f047a 0x10623d2c0e701de 0x45c28c47cf8792) (w 0x20761e7841a900b 0x20ce2c484b70b15 0x63a423c4630029 0x39c460485983f2))) (q (q (w 0x33406982ba90cf 0x346c4f78d7a90eb 0xc423548838c1e 0x170c2288510910f) (w 0x12c605384b08b87 0x222e08384670a21 0x1c1a447c16d0309 0x29c45f48938a92)) (q (w 0x2ce05380b2917f 0x258a462c0a71189 0x29c46e48cd814e 0x23c605388f091bb) (w 0xc324b1c0a713b1 0x29c4c5430d814e 0x27660538a9c9317 0x264253cc0a71565)))) (q (q (q (w 0x29c4d54991814e 0x29f60538a7c9357 0x2a2a4afc0a712bd 0x29c5b44a8b814e) (w 0x2ace0538ad4953b 0x279a4bac0a712e9 0x29c66d49e7814e 0x2bae0538cae95ab)) (q (w 0x16624f5c0a713d5 0x29c4c04599814e 0x6be05381ae9303 0x34e2585c0a71a0d) (w 0x29c4694b17814e 0x2d0e0538dbe91a7 0x2a3a4aac0a712a9 0x29c4ea4a8f814e))) (q (q (w 0x275623284b0814f 0x11442e74b698a22 0x163429e8576973f 0x3166459857697f3) (w 0xec213ec21704f9 0xbc463a4c999a52 0x327e0cf81389937 0x2ca556c8bf1559)) (q (w 0x41c2884caf8cba 0x87c2e84cdb88c2 0x34e608681389a0f 0x222a4bfc6d112fd) (w 0x195c258488b8abe 0x35b62a389729a77 0x21ea6c4c4f30b0d 0x12c26cdc6090c0a)))))) (q (q (q (q (q (w 0xc242d54da98cbe 0x36ce3098cf28613 0x2ca6dfc9d50b9d 0x10141c14dc784e2) (w 0x373e25d84809b9b 0x35e26ecc64b1abd 0x6be1c581af009e 0x17c26edc65f0be5)) (q (w 0x19642f74ddd8c26 0x1dd42f64ddf8c26 0x188c5f647758be6 0x106452a82909bc3) (w 0x2fa61c78be894ab 0x5726f1c57d0d99 0x1d40594de583e2 0x379603a8de49bcf))) (q (q (w 0xfa034c06902b9 0x261a6f4c2470112 0x29f44c5498784da 0x9e42f84deb9aae) (w 0x1a0406986829bdb 0x37c632587749bdf 0xdfa6f5c38f1bd5 0x25d445e4df3871e)) (q (w 0x37de29a815c9beb 0x2ca6fcc0d90e09 0xf1c20d4dfb83e2 0x7f40f580b29bfb) (w 0x9d458582ba9bff 0x2c2e13a8b0a9c03 0xa5a701c05f090d 0x22c0c74ab99572)))) (q (q (q (w 0x12144e480629c0b 0x381e4fe8dea80c7 0xc3238ecbc90e39 0xe0a5e4c15103e2) (w 0x2ca200c27b0802 0x2bf2200c4011372 0x3e44e94e0980b2 0x370c3a686b69c17)) (q (w 0x377613a8ddc9c1b 0x3772707ca8d06fd 0x1fa708c53708ee 0x6ac0a98e13805e) (w 0x188c7064e158146 0x38662a4854f1c2f 0x274470dc569180e 0x201a70ec69514e6))) (q (q (w 0x1a5453989d11c36 0x274270fc7ff1c37 0x322c40e4e199c32 0x182c5ad4c8b879e) (w 0x160c5e28e0d10d2 0x33fc66385490a9e 0x1a3c0e481dd14e6 0x2f8c18d88e1083e)) (q (w 0x14742ea8e1f0baa 0x153c704874e9c3f 0x8ac470829b0a92 0x182453b8cc70636) (w 0x21c4448880f10fe 0x245a704ce1f0f76 0x18f40e481dd1b86 0x28c42a4854f0b06))))) (q (q (q (q (w 0x387e34a8a730d52 0x205c40d88270fee 0xa4a704ce090f1a 0xc6c5134e218636) (w 0xea61d4834a9c47 0x203c712ce230fe9 0x38a668e87da9c4f 0x38ae2268d6510d1)) (q (w 0xd325a0c4dd1681 0x37e62f811d01be 0x3822716c3d91851 0x1d143944e098a6e) (w 0x11442e8889c8e8b 0xa6c244821f0466 0x784190805f0182 0x1a544e88b770c6e))) (q (q (w 0x21e430487af110a 0x28c40b788a117c6 0x3392717c8090256 0x36841d44ce58676) (w 0x7040e886e29c63 0x38d61908b569c67 0x38de719841f0836 0x38e63f78ce51c62)) (q (w 0x202429b8be31c5e 0x2284442886b0f5e 0x382628e8e091042 0x2f22717c16701c1) (w 0x35c6d04bc9828e 0x1c841a6834b0a2e 0x2646e181df0d1e 0x2fc02f8c5283bf)))) (q (q (q (w 0x77e0ef8aae8e43 0x77c629c1930a2d 0x1e6442988570e42 0x23820efc6090ad2) (w 0x1a546e147218d1e 0x38ee06f87130dfe 0x38ec0cf87211341 0x77c2c584f10a2e)) (q (w 0x14dc42d88550ad2 0x215c1b1812b02de 0x1ff440a851d0f32 0x77e704885d10c6) (w 0x2f7428b870f18bd 0x1c86672868f069a 0x1b8a5eec1d31ad5 0x339471887211b86))) (q (q (w 0x317e0cf85168e43 0x20cc3a7869d1342 0x2f7439081c30a96 0x14dc42d88550ad2) (w 0x77c3f18ce51c62 0x1e6443187fd10ba 0x382440a885710a6 0x77e28e83630256)) (q (w 0x185415d83130cf1 0x152e1c7827500f2 0x251233cc0251bf1 0x286c20d472181f2) (w 0x77e70881de9437 0x216c2b482751c1d 0x12fc2b3874c9bf3 0x29cc1758cc70d72)))))))) (q (q (q (q (q (q (q (w 0x104434a89d114ce 0x147471583c71a7a 0xe241bd8d630baa 0x2cc44074e0983be) (w 0xe241bd83c71c12 0x2e3c4254e0983be 0x22844048e0f9a7a 0x77c1c48e091c23)) (q (w 0x225c5a9884c9c13 0x541248e3d92f2 0x3ec6ab835f1a7a 0x382413c81df0712) (w 0xd7c10f8e209c7f 0x203c29b887f0c12 0x77c07d83891c7e 0xe247088e0904aa))) (q (q (w 0xb5c1bd4e0983be 0x25e442f42d78712 0x9e41af89350492 0x218c42e885b05ae) (w 0x77c1c480fb1c12 0x382670a835e85af 0x77c1c48a8706f9 0x384426488069c23)) (q (w 0x77c1c4837d078e 0x15246638be69c23 0x2d453985530a9e 0xf1c1bd827b0166) (w 0x355c5988e2d17c6 0x38440928e290712 0xb5c71382d703be 0x7040e886e89c23)))) (q (q (q (w 0x324c6638a310eaa 0x2f8c713c4bf1c43 0x221434a86a90d56 0x1fbc45087af10d6) (w 0x384616b8e111012 0x370c0e181d313e9 0x216c2b484c911c6 0x14741b1869514ba)) (q (w 0xb5c3f1879910ae 0x74e708885d10c6 0xb5e12082491269 0x57a3bac3110ee9) (w 0x22d413a8c170286 0x77c1c48d5703a6 0xebc183827e83a7 0x86c1d741df8706))) (q (q (w 0x12c6f34e118706 0x162c1908b549bcf 0x107a71fc41d1066 0x11bc3a64e41863e) (w 0x20cc71f83191c87 0x1fb271fc4dd083a 0x12428d4e459c46 0x38c471a4e47808a)) (q (w 0x7546728a270836 0x1eac44088690fda 0x11bc3f34e35903e 0x77a725c7f31c93) (w 0x9744fb41df9c22 0x28c414981c903ba 0xc6c5038b310456 0x782708c8a70bfe))))) (q (q (q (q (w 0xf6414d8e4d8172 0x2cc41158a3117c6 0x4ac0b78e4f8636 0x227c2ff87af110a) (w 0x2f8c71b4e519012 0x215271bcce51c62 0x216c2b48537199a 0x74c72ac8611ca7)) (q (w 0x1c4c08e4e578a3a 0x331c6428a309cb3 0x396e2b48ccc990b 0x29cc2a4854f1909) (w 0x38b45f18e2b190b 0x397e667829a9cbb 0x21ca72ec51d1cb9 0x138444688811a2a))) (q (q (w 0x74c29b88ef1cba 0x1eac2b48e469a2b 0x345628e8d151cbb 0x1064730c2fd0bd1) (w 0x1c4c37f831904ba 0x1464247856b01be 0x14dc43f846f0a2a 0x2244453889b0bfe)) (q (w 0xd8c0958d150f76 0x37a389c51d03a6 0x193428d8c910e22 0x20042b48c0708de) (w 0x38b434a8537100e 0x203c40688030ffe 0x14741b1812b0e26 0x333440c40df83a6)))) (q (q (q (w 0x209440f85690a6e 0x74c28e80df104e 0x106c19081e081bf 0x394445047138832) (w 0x202434a8d4d1c72 0x227c442886b0f5e 0x74c06f88211142 0x2ddc0608aae81bf)) (q (w 0x38e66e185890b0e 0x37c4318e5510b9 0x365a06fc1d30a3a 0x365e1d7837b060e) (w 0x38a2728c5830835 0x34ac5a987fb0776 0x345406f8103100e 0x29cc2aa8e209a2b))) (q (q (w 0x35347078e298fde 0x227c06f83890d2a 0x1ebc435888503a6 0x2bba68acd151012) (w 0x394a72ac2490482 0x3454430885d0a3a 0x32345184d1583a6 0x34f4428869b0a2a)) (q (w 0x21fc23788a10a3a 0x316a646c89b0a6e 0x289c471841b0632 0x32343fa81d514ba) (w 0x226c43f846f091e 0x14741b185ff0a6e 0x22843dd80df0712 0x3454453880f10c6)))))) (q (q (q (q (q (w 0x1a845b540df83a6 0x371c1bc4b6b909e 0x7946fd4ac99592 0x1cc0f88152991b) (w 0x371e23784849a2b 0x245a6fdce5b103d 0xf5c0618c4f137a 0x338e3508ce2937b)) (q (w 0xf3c4218cb51091 0x2dae5b58ce30d76 0x207c3d5886905d9 0x2dac54f84df0ad2) (w 0x2a7e1c7837c85db 0x2a7c5b5c3c714cd 0x106c1e38a9e99c7 0x37c6718a730b06))) (q (q (w 0x245c0ee8d6a9ca7 0x38b42a785490c9a 0x1a545398d611a9a 0x145c44087ab10ee) (w 0x38646b04d6b9c56 0x35ac34a8a731c33 0x331c59e4d6b9c56 0x398c05a898a9cc7)) (q (w 0x160c20d8d4d078e 0x1a543548a73097e 0x15a444c87ab10d2 0x394c086804d1ad6) (w 0x37c0e9851d0a6e 0x2a7c20180b29ad7 0xe3c07e8d15133a 0x54c0f280b29ca7)))) (q (q (q (w 0x398e03680f91a2a 0x228a6b5cd6b1cad 0x90c4e94e5792f2 0x90c49a4e65847a) (w 0x83433c4e67847a 0x232c1d388d5074a 0x83635083cf066e 0x4ac0b78e531096)) (q (w 0x19e63d887af10d6 0x39a636e872504c9 0x1a4419c8d4d0bce 0xd441a580f10d1e) (w 0x100c4b04e6b99ca 0x1ad463083789cdb 0x82c58e4c61878e 0xa40d385e719d2))) (q (q (w 0x14c2438485096a 0x10640de81d102a6 0x15c47358c610836 0x1fbc67285150ade) (w 0x21e42fe846f0cf2 0x22141c7828506c6 0x225428e87af10d6 0x312c20c4b1d8a6e)) (q (w 0x2bbc6308e6b04da 0x3f408085150fde 0xd8c43c85fd08de 0x1ebc435838f050a) (w 0x2c740a788950a3a 0x100c53680b2829f 0x26743d8826d12c2 0x3e45774b1d871e))))) (q (q (q (q (w 0x227c29b814e9897 0x147461c8878829f 0xc5c0f04ce9912a 0x39be20d8419017e) (w 0x53c086853719d1 0x74c44f80df1042 0x2bba0a7cd6b10ba 0xd7c674c23d0486)) (q (w 0x35ac06f838f0206 0x37f4564414f829e 0x34540a981bd03ca 0x82c2f34d6b871e) (w 0x39ce0d387051ce3 0x39cc73ac0d70a31 0x232c46a84b50052 0x14c4288485090e))) (q (q (w 0x4ac0b78d6b1ca6 0x1ef444888710f76 0x15ac2664d6b88de 0xd3428a851901e2) (w 0x9542f386910b6a 0x339420d83c706f2 0x4ac6b587f503aa 0x21c43dd838f06c6)) (q (w 0x13362378a690bfa 0x21fc6b5c46f14c5 0x394e28e88a70a6e 0x1dfc0ea8dfd12c1) (w 0x133407e81010fea 0x147429b887f1ca6 0x37c44d88a7071e 0x53c43188a103a6)))) (q (q (q (w 0x39ce3b886529ca7 0xbec229863b0e0e 0x28d42f185c113ae 0x91445285ad14d2) (w 0x11bc081835f043e 0x21c428e887f0bfa 0x14dc44d88a11122 0x229c1c78e53104e)) (q (w 0x37e0a781d301be 0x1b8a0a7c4eb0b19 0x6f455541d38642 0x8ac5188a550c77) (w 0x18ec14d4a558636 0x17fc18d822b1462 0x10c6c7463b81be 0xa6c1a883390676))) (q (q (w 0x2aae18d822b11c2 0x5bc2ff812b1c56 0x14844348aaa9b1f 0x17fc095816f1b1e) (w 0x4344818e349b1f 0x394c2908e449ca7 0x363e1c4863b1b1e 0x363c722c0e316b1)) (q (w 0x394e061858a9b1f 0x193448b81dd083e 0x15246a68d611c5a 0x15a42908a730a9e) (w 0x200c4038e778d2a 0x363c73cc7890ffe 0x20cc45789bc9b1f 0x107c716841b0b16))))))) (q (q (q (q (q (q (w 0x26f60ea85690a42 0x205c3c68e77103d 0x363e1c48d8f1036 0x1e544208e771091) (w 0x1a545398b731916 0x1b6625e86d89917 0x396a73dc6171275 0x11bc2794e5b8a3e)) (q (w 0x2ddc0cf858b0a36 0x1d5c39b83e9012e 0x153c2a486db0dca 0x301c6e18e390c9a) (w 0x216c2b485210992 0x214c42b83630256 0x347434a83a30f32 0x20fa73fcd8f1cfb))) (q (q (w 0xe2440a8e7f140e 0x204a6c7cd8f0ffa 0x4ac5554e7f96a6 0x26f64de87da9d03) (w 0x4ac555caab103d 0x3a0e715816f0bfe 0x3a0c2b48a8d0c75 0x18ec40d8e768c77)) (q (w 0x38ac74185691c8e 0x14844348aaa8c77 0x17fc095816f0c76 0x2aae3f48e768c77) (w 0x38d42b48e471a3a 0x34743f64e359c56 0x38d4742c5211d07 0x388c555463b8c76)))) (q (q (q (w 0x38ac74185691c8e 0x39e431d8d3d1d0a 0x185c24b463b9b1e 0x16b46d34aab88be) (w 0x201c5ac881e9b4f 0x388c72287dc9c6b 0x391631d810301fa 0x200c3ff87891379)) (q (w 0x3f40718e351c8a 0x18ee645863b0206 0x34743f149bd9cfa 0x38d618e8e5e9917) (w 0x14845a283c71749 0x26f441f885b0ad2 0x38c231dc63b1b1e 0x38dc72749bd99ca))) (q (q (w 0x1ebc43588850256 0x389c5394ba58bfe 0x353438087ef0d52 0x22145d288210d2a) (w 0x1c0640487af10d6 0x353435d85710e25 0x22143d783cf0d42 0x15545e84ba58256)) (q (w 0x15c4326832114e6 0x1aec35c84190ade 0x1a841e78ba51a9a 0x202444a87011096) (w 0x2e9608188208e03 0x18ee31d870110b9 0x22043d588691c3d 0x15a45468a548e03))))) (q (q (q (q (w 0x206c6424a558a42 0x1a542648dc307b2 0x15a472380df14aa 0x1c0638085211c56) (w 0x206e22e86450961 0x21a471b4a559cf6 0x2f9a5e8c8810f56 0x331c2a4854f03ba)) (q (w 0x2f8c69e8a731462 0x3a0a642c3891c5a 0x388c6424d8f82de 0x90400a4c858e02) (w 0xf471e8d571c3f 0x29cc2a3851106be 0x321406f87010712 0x1ffc31d8e1a8e03))) (q (q (w 0x11a470f47018e02 0x209471b87f2990b 0x386e3db886f111a 0x5025e8cbd10fd9) (w 0x40407e8787150e 0x7545c28e369c4f 0x14847238e2b1c4e 0x3f470d8bd10ad2)) (q (w 0x7546fe814097a3 0x2f443ee89450283 0x18ec07e81011c36 0x15a444c4bd18e02) (w 0x1c040818bd09c37 0x1f6c0a0877c97a3 0x203438080fd0202 0xa620a0cbd10c76)))) (q (q (q (w 0x331c7064701999e 0x38e25e8c69510a6 0x148468e86951c32 0x214c3cc885b0ad2) (w 0x18ec095814110ae 0x2c8463688788283 0x29cc2a38e4f0c12 0x21ac442812b1c6e)) (q (w 0x24ea70cc8090f5e 0x3864410481b9036 0x217431d889f01be 0x395444e463b8282) (w 0x383c5f18e289c33 0xe243d7886b110a 0x504404885d0c76 0x11bc28f85148283))) (q (q (w 0x261c423849a8a3f 0x18ee03c838f0c36 0x1712423c23712cd 0x187424e496788a2) (w 0x383e0258158930f 0x389e22f861b0935 0x27744b74e2980f2 0x25be03c861d12ea)) (q (w 0x9d43078d1b1305 0x7945b58ac89a37 0x215403c815b03e2 0xe3c2b48521199a) (w 0x38c6080893496d7 0x37e271ec1251be9 0xc326fcc85b0a42 0x3f41c781571a2a)))))) (q (q (q (q (q (w 0x35dc4b782ec9c8b 0xe3c0ae81f10166 0x49408680fd08f2 0x35dc1764e4f9c8a) (w 0x393c03980790166 0x355c722810d024a 0xbb60a0838f01be 0x564677804d12dd)) (q (w 0xbb445680fd00f2 0x11e40a0838f01be 0x15a45468ce285db 0x5041768e851d06) (w 0x160c6f88d6085db 0xe3c13a8a731436 0x2152176c14105da 0x2dac666812512de))) (q (q (w 0x11e442d85690a42 0x1e6c0a0838f01be 0xbb46fc8c8b10c2 0x212a176c141071e) (w 0x37944c54b1d963a 0x11bc7378879078e 0x43428b85190ae2 0xe3c09580fd0cf2)) (q (w 0x21743d887af110a 0x22540b7889f1042 0x19e617680df0282 0x6f46bb881d1095) (w 0x3794677815d0166 0x19e445680fd00f2 0x1ec40a0838f01be 0x56a33cc2ed10ba)))) (q (q (q (w 0x17f45318c6111f2 0x330a47ccccd08de 0x69c2f185e70c9a 0x121424384b50052) (w 0x39ac2b788f900a6 0xd8c2fe846f199a 0x235458e48f999ca 0x564071810115de)) (q (w 0x25ba58ec079071e 0x21e458ecb1d024a 0x37c44a847911f2 0x22140a0838f050a) (w 0x21743d887af10d6 0x2c7445648f9913e 0x19e43f788f908f2 0x1ec40a0838f01be))) (q (q (w 0x25ba33cc2ed1042 0x284247cc07919de 0x49457780b30eea 0xe3c036807306fe) (w 0xdfa3bac2750f62 0x19e413a87751c7a 0x5041c782ed0f62 0xd7c02688b485db)) (q (w 0x1d8a33cc10302b2 0x19e4036804b0206 0xbb43b1c38f0cf3 0x38420a0c0df0282) (w 0x218c45087bb1122 0x504407814106c6 0x218c4388e8085db 0xcec382477582de))))) (q (q (q (q (w 0x18243ba496f8672 0x24ea3bac14110fe 0x2c763068c6d11ca 0xce419d80270db1) (w 0xd442e085bf0db3 0x2dae11988d90696 0x11ec58e88a50c0a 0x5043dd80df0eea)) (q (w 0x2c7671188a08eeb 0xbb458e87750fe9 0x209c0a0880f10c6 0x32c437d42ed8282) (w 0x2c7666386ab0eeb 0x320c20f81c916fa 0x34f4428869b0636 0xe2444888710f76))) (q (q (w 0x32c652e885098c3 0x3892661c6451b0d 0x203c17688a118c2 0x1332176c14110c6) (w 0x21fa266c46f14c6 0x292c23c84cd11f2 0xe3c3de88a71136 0x3f43b188271142)) (q (w 0x292e11b8ce091f3 0x11dc6c08cff1149 0x209c47c82750a96 0x218c06f82ed0ec6) (w 0x14ac266454b8282 0x2582266c763104e 0xe3c080877f14c6 0x11bc20d83c7099a)))) (q (q (q (w 0x75443f852b1136 0x3444c344cd914e 0xe3c0ae8cef040e 0x87c4b540d180f2) (w 0x38c08083510efe 0x11e420f831301a2 0x7541c784cd00f2 0x209c2a587f51142)) (q (w 0x218c06f82ed0ec6 0x9d450d40d18282 0x152c3fa81d501a2 0xbb41c788631142) (w 0xb5c1b040d18282 0xf541e7882881bf 0x924120877c8283 0x1a4c35985e485af))) (q (q (w 0x2f1c2708b3285db 0x344c4e286bd0d3a 0x152e05f8e52899b 0x2c9c51c88b71549) (w 0x344a47cc25f0bfe 0x2a1451e49878d2a 0xde01b846a9437 0x320c28b8e2d1c75)) (q (w 0x20d44088aa58ad2 0x147409587911062 0xf54143881e9667 0x13340ee8e3e98c3) (w 0x15a44c344cd84b6 0x2cce5998c61130f 0xaa4630c9791071 0x2d4c41483bb11d6)))))))))) (q (q (q (q (w 0x13341b64ce1906a 0x271435e869d0d3e 0x133645889a11aca 0x1a765998dd319c1) (w 0x1a7e3fc8987100d 0x217a34ec0d10d3a 0x10ec5e846bd952a 0x38e42a4854f066a)) (q (w 0x15a40b787990d2a 0x261e42a812b10ae 0x217c71a8bf5122d 0xeec475821f01be) (w 0x152441f8987102a 0x38e41ef83e70a9e 0x182434a84c91b86 0x1ff442d88550ad2))) (q (q (w 0x215c42987991056 0x1474068812b0d3a 0x1a7607e853702de 0x20dc4048dd310b9) (w 0x1a76068869d1667 0x3386022804706e5 0x1332541c1c91505 0x1f9c1ea8569181a)) (q (w 0x1f7c3ed87e50fda 0x1a7471184cd8a3a 0x313a606c0d10a6e 0x10745ee883305de) (w 0x344c347836d1162 0x20042b483d503aa 0x1ffc3c487f9100e 0x3442668c0d1006)))) (q (q (w 0x322c29b869d0a3a 0x13360688b330d3a 0x26c234ec2fb06d9 0x23a599c2410492) (w 0x97c2094c0d8146 0x2b9612f8ae4989f 0x344a671c3d5050d 0x1a541ea8a731ca2)) (q (w 0x20d44548aa49acb 0x338c09587911062 0x1ba234fc0d10d3e 0x19443a6877909de) (w 0x5041dd835489df 0x296c3ef84c918c2 0x20d440886950206 0x506068869f1aca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14794586003383372529668),(27,1026932878649893005),(49,5354813653491273922465216791248900),(50,9740205143287027277828),(51,193140408490553001469529890820),(52,65288783381669163501232261),(56,8449545644995675234437),(61,756688309946753156),(62,900803498022609028),(63,900812294115631236),(64,900812294652502148),(65,900812294652559497),(79,14942214005766452543494),(83,77378373740823015798841478),(87,103366643687583),(88,11878801470),(89,95668115996806),(99,869298094390616118),(100,900812295256481924),(104,1144037463540818073),(111,8449473580253670703168),(142,10256632915856673923090),(143,10256777031044749778962),(144,10256777044239291973655),(145,10256777044239291965458),(147,10604445847),(148,12215107735),(160,628941246887178012045567860801),(162,455615133428830169469295992983),(165,109961968525449),(166,1148524020469555370),(167,941305654609117216),(175,824258248618221716),(178,8221816542505878541784252990168284257365033877510),(188,8188059739),(190,1153052362061488304),(191,67074169151514),(200,549474892626935839),(211,255045572327589054522597621764),(215,869297544702009501),(216,9999704117),(233,980472087565801094244515168262),(239,69520245237368733740368022),(240,1947304454500553425822304321011718),(262,314456719652852702304954155014),(276,983043171880908645190596796422),(294,125356406538405),(297,869298094726373530),(306,10846928735012546469922),(307,10847144907794660253730),(308,10847144912193109418018),(318,819750800968704165),(319,1035923583082487970),(320,1035927981531660455),(321,1035927981531652258),(323,292768064330965033),(330,4095645584566042001416),(340,1031424382374027318),(352,71335072974976156246933652),(358,1058452027922145455),(363,1031423831745798184),(364,549474892828336178),(372,90067113599800497121017868),(374,38387232159456449800847398),(386,77380624464303882124443856),(388,77379554481080115515359380),(390,828762947555868816),(419,120894722026998438381764626),(423,454892702778163205),(448,7010591510957521100953),(468,14647012061240264728582),(470,819754649326493750),(473,1941563),(504,13540261456164526620678),(512,571985124563274103195517976710),(521,69822948237350),(540,819750801170038951),(541,38387195193896963911598121),(542,7121271974300132548761),(555,1459208065542299652),(556,1459221259950268420),(558,15369609417),(568,179226167279687),(569,179227241021511),(570,3763523139640452431888),(571,1638599),(572,1884359),(581,77380034168492421826535621),(583,31435650374687562276347921),(585,121503283060772),(596,14942340130748496445506),(597,6936804533563036999813),(599,58337681405931764137042073),(600,1917132),(608,59380540940341),(612,69825498636350),(614,76775054664260658004172927),(617,36724304899071363174214820200782700689),(620,58337681405931214381228185),(621,53332488683599),(625,106115490029721),(626,12961311734125288177965246588746072068),(627,10604470331),(628,973047167450103448657668915204),(631,151102985252886795056965713345359145844742),(633,1513254010118275088),(634,1513262256791060496),(641,1008921229187940496),(655,463924094242054217),(662,3578997135614385790996),(677,436900846807425041),(697,12913153249393756520478),(698,12913288357932669026334),(699,12913288357382577635358),(701,17047486687),(702,15034212510),(703,17047478430),(716,631420754960805335682658869382),(727,2048768509300306193827614299308036),(731,14905446649199623692322),(737,66498889738836572392669220),(750,4686022490508258426919),(771,454903697760395272),(787,1360493835177742709519972781484735790412169234),(797,567041827403446286853348728966),(808,1648378493627318318),(809,1648386740300103726),(817,1144045712696983726),(821,8818575088861592231974),(823,9445881512852255801520),(828,972878686729871513),(830,7248388125),(846,499933647189983279),(862,8412580023928074182697),(868,247725469846380563),(876,32945885226422773955600390),(877,14352044320389790793794),(878,14499438098204019703812),(879,1825580282690812405835944039596036),(880,14647012050793696116740),(881,14610172612439680614406),(882,14794766178158820032578),(883,2150187987981889525463080228667396),(884,15089787958356128956422),(885,9445602264932320272537),(887,3252489),(888,3318025),(889,1582216129874555527191914881269764),(890,3219725),(891,3350797),(892,14351918195407746891782),(893,14462598659850004201478),(894,15053020601789300105250),(895,14794640053176776130566),(896,257520848090868980952139612177),(897,468404600568045576),(898,163418362088262686699541282820),(899,14499618272979467206722),(900,3252501),(902,3350805),(904,3252503),(905,15952318138319020459727333958613139462),(906,3350807),(907,3219739),(908,5719941592802364574673127533150226),(910,166075907614470545595699802427335911899159),(911,869299193969320086),(912,6641557535997004259380),(915,3252519),(917,3350823),(918,3219755),(920,3252551),(924,3350847),(925,12961311711839042777250506621497425924),(927,3252549),(930,2679079),(931,2760999),(933,1076457628526428294),(934,33551602663466231138893870),(935,14610298737421724516418),(936,262472305979671133941301526556),(937,10872717379),(938,15053020595190753755202),(941,13355991172),(945,972878136974057625),(948,401132468977764085492573405188),(950,10872717391),(951,15705145479),(954,2150175606465101724090232255676422),(957,109962035494984),(958,92369849450536),(959,139648849444990),(963,89070911914012),(971,837765198806908986),(978,123615100264523036400721926),(980,125355198283876),(999,35738087776304),(1013,128656551936028),(1026,396364600662482969),(1037,15571132617),(1038,69823350923296),(1049,436900846807654432),(1059,56631627382837),(1068,68010194767478374821666956),(1075,1012654901366972714194714017796),(1082,8560230603689764896913),(1089,69823915592351685700534424),(1091,1026932878649893001),(1093,118761014403205),(1095,56826376431345803499569292),(1097,118780872923781239220568130),(1109,10201342041),(1110,15034024025),(1111,3579078226250094084125),(1112,436897548205482015),(1113,436896997308817433),(1114,99517145063558),(1115,54429986775078),(1116,4058752127206357917737),(1117,94019318235268),(1118,8523224525002375504008),(1119,1013405584475791494),(1120,15089733908562725355524),(1121,884795),(1122,631419546219453162339865665670),(1123,2150158270771006118228631549427716),(1124,3691421716),(1125,3959857188),(1126,869299743993495686),(1127,77379960349964539975245969),(1128,9445746397716004733073),(1129,15705317597),(1130,3959857172),(1131,53330676531225),(1132,55531981414441),(1133,463904850171019305),(1134,1013416030708703366),(1135,6778429490),(1136,3557179433),(1137,436900846807285789),(1138,1941725),(1139,4058752127205888016406),(1140,842272647127736468),(1141,103366241058973),(1142,855787295844065437),(1143,126457260343401),(1144,1013405584475758726),(1145,101167217803417),(1146,1941626),(1147,13423018073),(1148,4685936913316762279977),(1149,125906229436550),(1150,4058752127208773836841),(1151,35737349365785),(1152,4685909894469522219040),(1153,572010484896292886),(1154,129757741818020),(1155,129757741490345),(1156,4462595626620964525075888362446898),(1157,129757741351045),(1158,129757741351061),(1159,69823350890544),(1160,127558718529700),(1161,828762948092846232),(1162,12950091770787864870978),(1163,2150158270771006118235229424582662),(1164,572024229194063927),(1165,14966554779),(1166,1031427680908771462),(1167,9445804950007913652393),(1168,833265447134036008),(1169,7416419879478747119752),(1170,6198831172425498492968),(1171,1049448671051579432),(1172,1049449226176331828),(1173,9445804952208547520681),(1174,990910678432129177),(1175,8412440461270913384512),(1176,102265454100538),(1177,900819442619162696),(1178,105563988983872),(1179,1153045214430568608),(1180,1013430875927879833),(1181,129757943210185),(1182,8560302678878136615048),(1183,833258850064269364),(1184,127558718398628),(1185,125907571646628),(1186,98966919217204),(1187,7416419867933875028104),(1188,1153049062788432048),(1189,1026914734560288900),(1190,68010047216041584393093256),(1191,15369576612),(1192,1148524020469555354),(1193,846777897163497635),(1194,869292046204256390),(1195,8560158545546373832840),(1196,869295345141883030),(1197,828762948092846230),(1198,8486529193584326156325),(1199,105015240040582),(1200,7010591510957722460310),(1201,106114751643782),(1202,1153061708312879287),(1203,887268507200036900),(1204,30240126828564),(1205,55617340003330373889319048),(1206,91820294979716),(1207,163424105334474099626738761732),(1208,1148524020201087126),(1209,753723),(1210,97318121750662),(1211,999525),(1212,1040485),(1213,828761848581095558),(1214,99517144965254),(1215,140203236270263),(1216,631420754960805335683195863174),(1217,70126220757662197494259848),(1218,1148519072331456662),(1219,2230335882800060535307934086906471146422968361),(1220,29139474128901),(1221,7010586999660439797894),(1222,869297544769233046),(1223,8560118009301034098824),(1224,1148524020670529670),(1225,9445746396615218036889),(1226,105559626555456),(1227,1031445275444060308),(1228,7416311779893550694536),(1229,827484),(1230,6899911046515867852950),(1231,1148520721666203798),(1232,572024229395619902),(1233,1067479019459887158),(1234,842274297670262934),(1235,68010047053911997807755400),(1236,9371810715761507786807),(1237,1148522920890466438),(1238,1031425481885687956),(1239,35736275525641),(1240,126454709911654),(1241,788223404620939427),(1242,127558718398573),(1243,7121298999747529744544),(1244,846779546565075101),(1245,753715),(1246,14647012061240600272902),(1247,69822948237334),(1248,725165861937872960),(1249,9445881511201578803369),(1250,69825297104947),(1251,571991241496346666),(1252,3837319124235667931153),(1253,499958389490360388),(1254,10846928735012479344649),(1255,1026919682362122292),(1256,1040492),(1257,10872717398),(1258,15705350341),(1259,59380540940324),(1260,9408708775135029731462),(1261,85768417255452),(1262,1044945627757355141),(1263,129208187396292),(1264,129208187412646),(1265,11073396786),(1266,8302025743848535761049),(1267,8523265057397478129798),(1268,129208187412678),(1269,9408888940013060235398),(1270,140203236565192),(1271,127558718136453),(1272,127008962584740),(1273,1004400035360940166),(1274,1582186424452580546205703156662278),(1275,2555776747748960717202868393869318),(1276,869297544769216676),(1277,6510092305),(1278,9445602264932320223377),(1279,3800358072196287201288),(1280,59380608049188),(1281,3691397127),(1282,1143983578275848215),(1283,3959857193),(1284,486445941139406884),(1285,328785314464317460),(1286,12483518615),(1287,468400752277266437),(1288,855785096552456355),(1289,9445795929614049476777),(1290,1062976521021759652),(1291,3246955742287815188500),(1292,3579082729849251667993),(1293,125355600306229),(1294,35738288889881),(1295,129757876101284),(1296,468410098126192648),(1297,125907840041101),(1298,1031430430157873321),(1299,53330676416541),(1300,1040435979876753577),(1301,14966800539),(1302,103366442524829),(1303,103366442524825),(1304,4362412064),(1305,495453140528439366),(1306,463926292795432998),(1307,391847256133091353),(1308,463904850170945558),(1309,1582191373794443236556237485244420),(1310,3691421732),(1311,631421359829687645951894233222),(1312,59379802349604),(1313,7121271974300132548756),(1314,855785096552505513),(1315,1013420430231576724),(1316,76771438521382533326905352),(1317,57181383196725),(1318,139646433173529),(1319,139648178307161),(1320,3210026235240525479961),(1321,30240126844950),(1322,1876169),(1323,9445800448059164459184),(1324,8449478083853298245780),(1325,8188076061),(1326,6510043165),(1327,8265132246904217993364),(1328,1148545463832084614),(1329,83019034189894),(1330,105014568083506),(1331,8523595838),(1332,436899197540294726),(1333,6174449684),(1334,905324691513983121),(1335,16040419490),(1336,9445602264933326987424),(1337,1040476),(1338,129757741654212),(1339,6174449705),(1340,9408708775136170582150),(1341,62870636635070971071570060),(1342,1148522920622030982),(1343,109962438172777),(1344,3691421737),(1345,123616244075262640916799494),(1346,125355600289829),(1347,12818325545),(1348,7121294495598011400220),(1349,869299743725060230),(1350,83019436851287),(1351,77378373745326614822183049),(1352,131404458352762),(1353,1062975419295539364),(1354,55529028624425),(1355,77378373745322217379725465),(1356,9445602264933595480097),(1357,9445881510651823202480),(1358,77378373745326066475729030),(1359,855784545856987286),(1360,3914975527545929783801383878918296),(1361,102816485245085),(1363,3247018808627597598759),(1364,2555776748051376657561661292544006),(1365,1031443075883933894),(1366,5192928275965058066074050271355014),(1367,1582186419313723367543556622385158),(1368,9408902454662783312048),(1369,631417430230333954716138209414),(1370,1153052360450637933),(1371,2576128491667288936085706539925510),(1372,71939609554602393283624968),(1373,855787295844057244),(1374,9445804952208077758609),(1375,1153061708246114494),(1376,1153052361323290800),(1377,8523710556),(1378,140754603040958),(1379,65289410679062857581273236),(1380,57430765657765662059315344),(1381,549499084701319205),(1382,12752183431),(1383,112711620190370),(1384,112160656236685),(1385,9445881505704087896241),(1386,869290396399935622),(1387,486445941139087396),(1388,1076417492459208742),(1389,3837386668332527419400),(1390,391843407506751513),(1391,14647012061240600199174),(1392,140202632265839),(1393,423386749323370521),(1394,4058752127208975163433),(1395,9408708773487305949344),(1396,1764762774112797123438590556241924),(1397,571993586896374400416123781254),(1398,89070643478552),(1399,123156175028320),(1400,34088551882790),(1401,34088551882774),(1402,55617303037778584380014728),(1403,1783484831301648413),(1404,62870636635070970534658181),(1405,1148521271623344298),(1406,14647012061241271173124),(1407,7416383839136856023180),(1408,1148520721598988442),(1409,109961364119641),(1410,123158725328985),(1411,1144024266716463193),(1412,900819991233503286),(1413,69822587350213336656715910),(1414,15033630809),(1415,1008906382290395190),(1416,89070643478617),(1417,53330676359193),(1418,12819243073),(1419,477902286040499523664370442374),(1420,9408902454662380519569),(1421,9408852908468805566609),(1422,302086688914747780197750276102),(1423,12215083159),(1424,1026943871617933408),(1425,1148547113166889158),(1426,32439284391977),(1427,4685936917165052977193),(1428,141570425950844523368600430870808229904388),(1429,1582191373794258791633498526580740),(1430,140754602672223),(1431,14757827656764711682078),(1432,4362584105),(1433,1035953820524650598),(1434,274853519207653858794623074310),(1435,463903199762612259),(1436,119792354467904463218360025467838519214084),(1437,3579064689608527872017),(1438,2576128492272046993798200480104454),(1439,463926291855884326),(1440,30830265051100522454581254),(1441,77380661164111953577377926),(1442,572010484828979259),(1443,128656552149046),(1444,1008892082800304153),(1445,680125463254999048),(1446,3732416507834016463859367297622024),(1447,486445941139456041),(1448,128656552132660),(1449,572010484829003835),(1450,262470492148165809933201719312),(1451,119688341966159519812812806),(1452,3557105684),(1453,70126220505434775140106327),(1454,48380189507591),(1455,128656552230976),(1456,57430728408426615771684872),(1457,71939646596709328875757604),(1458,1062976521022054601),(1459,69822948040727),(1460,1053968221651796116),(1461,3837377670479926861830),(1462,128656552034344),(1463,69825498406943),(1464,8187830322),(1465,8523825231),(1466,1947304459941199242945950717706246),(1467,69827175915551),(1468,4685869343927108313108),(1469,14462679751585358856222),(1470,35738087710761),(1471,35738087579673),(1472,797194311400996900),(1473,3837233542096906035205),(1474,53332220174368),(1475,869298094457921684),(1476,48380659310599),(1477,100063745957947),(1478,3837251552646923583513),(1479,69823350923305),(1480,468400752277372933),(1481,53330676531229),(1482,549473243359518746),(1483,743151116342337574),(1484,3246910701343672049684),(1485,1582191373794258791636246970105860),(1486,869298094457921700),(1487,127558718095429),(1488,118479416146543790589607942),(1489,140754603065407),(1490,1008890439170523188),(1491,9445602264933595349041),(1492,9445746397716005068960),(1493,1076452127142633570),(1494,3246811620502199762961),(1495,9445746397716005101728),(1496,468396903650959368),(1497,1148524020133961894),(1498,32439284260889),(1499,5963285945831363328468749115473928),(1500,468400752277348360),(1501,35738288906265),(1502,980472087565787576298069237766),(1503,468404601037856803),(1504,8052374124127189899089050991738886),(1505,3246955737339543060497),(1506,564532698138107373520033136656),(1507,12214222855),(1508,977381735259152537),(1509,1157550457016320096),(1510,35737349333009),(1511,35736879570961),(1512,58033125273915767690723392),(1513,628911625031406149845175746576),(1514,3246847647099859902472),(1515,572024230267805751),(1516,463906499706937385),(1517,1148547113099706558),(1518,3579091737048036646929),(1519,1071984270166646947),(1520,1071983718397567139),(1521,69823350825001),(1522,2109588495269298967992738181750792),(1523,386269332112014665571836854288),(1524,1040432130579177622),(1525,104465954168871),(1526,33551602663466231138893873),(1527,499956736397221924),(1528,69825230233662),(1529,67076786413587),(1530,58830852235305),(1531,131400163344478),(1532,7099155351487940967603626408411166),(1533,67077659254834),(1534,7379512870086816366620),(1535,833265997897244821),(1536,122601452789830),(1537,57181383442473),(1538,2089281329887581998899633628454937),(1539,572024230268117079),(1540,7121294495048188510236),(1541,1148547112696766647),(1542,112160857497732),(1543,391847256132993049),(1544,14499438109751106387972),(1545,2150175607069896720337866078683142),(1546,1058448727910678691),(1547,824258248752439446),(1548,69826370846771),(1549,29140413816857),(1550,3246811622151735681029),(1551,1153045214162165920),(1552,101167351193639),(1553,571992890495377430),(1554,15704875175),(1555,212947450041573385342862540804),(1556,53330676531231),(1557,53330676473887),(1558,869299194237894814),(1559,102266796204086),(1560,14647012061240264540164),(1561,837769047835975738),(1562,3579060193705750372372),(1563,824258248953847960),(1564,463919145969852438),(1565,463918595274367001),(1566,106115154485405),(1567,53330676416537),(1568,101167217672229),(1569,140754603065568),(1570,4058752127208774099017),(1571,896268008799526934),(1572,436900846740365337),(1573,8264871014483444801632),(1574,6789163018732611969033),(1575,572013781484757033),(1576,3837386664484639416328),(1577,423386749323190303),(1578,140203236311206),(1579,103366240927781),(1580,7099155351487940976602027892391961),(1581,1967628966458137380985054450286598),(1582,7248568412),(1583,423386749323436063),(1585,436900846807261209),(1586,8560118005452541960325),(1587,21103644591356310488466182758950109190),(1588,9999654948),(1589,11074183221),(1590,8523427207329256906805),(1591,11073396756),(1592,67077525037106),(1593,855785096552390815),(1594,12961311729172318836749695477174288388),(1595,2474704064852768553534065337376774),(1596,14647012061240264695814),(1597,110621361574202984026677284),(1598,3557064739),(1599,59380608049220),(1600,2150185509078721673959301611405318),(1601,53330676359185),(1602,1031432628711235718),(1603,17614238560734473457059873699916021766),(1604,396345906414428165),(1605,864776898885722176),(1606,783714856385847430),(1607,119687567288492211101597762),(1608,14610370803813130551362),(1609,745501),(1610,794715),(1611,118757188673605),(1612,855787295844008087),(1613,106179065888221067641339624942728562917380),(1614,7248552027),(1615,3246910701343672049672),(1616,571992890495377446),(1617,884787),(1618,118779396995073917778444292),(1619,982944339723124794798035222532),(1620,1582191373794627758048966672064521),(1621,1941631),(1622,217894071489105704831718440980),(1623,1148549307223376006),(1624,1144016568390000669),(1625,14462814860124271362078),(1626,3800452665933491150870),(1627,396364598179258390),(1628,3579064684110969749512),(1629,3800425643785031442457),(1630,391847256133115929),(1631,125356808708154),(1632,9445602261634254364705),(1633,1144044612849598590),(1634,240183944110109244943084158982),(1635,107),(1636,29140413898787),(1637,553990587083579417),(1638,463922444571959369),(1639,436900846807162889),(1640,140754603008159),(1641,140203236565190),(1642,1459221259950268425),(1643,77378373745322217379700889),(1644,1031427681110368425),(1645,990910678767476869),(1646,8560158544446459527332),(1647,982954919004746136508650536964),(1648,4161200135),(1650,3557007379),(1651,1040435979809530009),(1652,1008905833676054624),(1653,980477830959744093445263982598),(1654,58336906516562834594365585),(1655,7969822189595405746312),(1656,15034212503),(1657,140203303690406),(1658,65288746528717261757423752),(1659,6174449700),(1660,1153061708111552695),(1661,6778429460),(1662,55528894210073),(1663,827445),(1664,53329870954521),(1665,6778789917),(1666,6778445877),(1667,129757741613093),(1668,59380608049205),(1669,6980149301),(1670,876645),(1671,819747494782476325),(1672,1031427681110368419),(1673,572024229194113079),(1674,55616823408919120069165201),(1675,108312969625734),(1676,9408704273736371986588),(1677,8523427186985137283208),(1678,8523620381),(1679,8560118005452542083217),(1680,7969822190145161576581),(1681,4381495706021261492624337459609732),(1682,1040432681274597526),(1683,990902432094724249),(1684,10403119255),(1685,846777347407552660),(1686,7951019038277249810684646955024390),(1687,122605680656471),(1688,140754602672303),(1689,17114341551),(1690,77378373745328265700499632),(1691,941305654743367768),(1692,680091924392255496),(1693,17114718412),(1694,842274297536028825),(1695,1144013822497169534),(1696,125907571744937),(1697,6678482553740465471512),(1698,9445777915215808602288),(1699,70126146975193350909526149),(1700,8449514110450958409861),(1701,572024229798068271),(1702,572024229798092847),(1703,119988322805680797674160132),(1704,127558718095469),(1705,1148519072331587753),(1706,99516675170438),(1707,12349530247),(1708,815240603197677592),(1709,684603773108674584),(1710,30239120105491),(1711,1153061708312830135),(1712,8523726942),(1713,101167352037535),(1714,69825498456119),(1715,17614096554156082120668578286475132934),(1716,14610370801064351481922),(1717,680100174488068169),(1718,1810491),(1719,1071984270166532259),(1720,101167217803397),(1721,59380540940329),(1722,70124818809616195195641989),(1723,842274297670394025),(1724,869297544769233062),(1725,574464631308560197744541761668),(1726,70125077104573321095487640),(1727,8560325204020951269478),(1728,1040457421292904614),(1729,1040457421293019305),(1730,486445391383437348),(1731,139653681873022),(1732,831925026319303464896424378384),(1733,1941596),(1734,35738087776288),(1735,69825498628125),(1736,65288783480748355504734344),(1737,828761848581095557),(1738,828761848581136517),(1739,69520245237368733807599784),(1740,980477830443131674390876635142),(1741,125357748199465),(1742,32439150026777),(1743,1148519072331473055),(1744,119988322805682997972582406),(1745,7248552013),(1746,6778789965),(1747,6913040425),(1748,140203773452492),(1749,7248551965),(1750,12818325552),(1751,129208187396260),(1752,129207985799332),(1753,140203236073638),(1754,1031430429688012966),(1755,3246811622151467221009),(1756,90716957892709),(1757,1810559),(1758,1031427680908771461),(1759,128658431582372),(1760,3579064689608527888401),(1761,69827176415279),(1762,1148547112495489214),(1763,31435871735624143573909512),(1764,2211045117290069507489452437585924),(1765,1031427680908894356),(1766,1148520721598955670),(1767,31435502800738821360656454),(1768,69520245214843587771252886),(1769,69823350890537),(1770,869295345544437913),(1771,29139474259973),(1772,1153061704890245231),(1773,1148547113099509926),(1774,127006882062505),(1775,1148544911861424294),(1776,33551713343930673396203569),(1777,1148548761897123998),(1778,65289410679056260041703569),(1779,905319193217540233),(1780,567035781593571926162277466245),(1781,1148518521636069520),(1782,1044962120432017571),(1783,1153052362330144913),(1784,127004935766127),(1785,824251651682672790),(1786,69822255308815611099938950),(1787,8301863583471933489288),(1789,54406347819577128927174708),(1790,12818325536),(1791,869290396399902854),(1792,4706091014682797406519399298433158),(1793,31435318297265438485454865),(1794,66498484090639526938181777),(1795,77380661164113053021970585),(1796,4056954869442607280374245458362516),(1797,729669461565677654),(1798,314473646127153998485709750338),(1799,7969822186296669536391),(1801,900812295524974729),(1802,4056954869442127651517530127909012),(1803,2576168110585061120561249658699842),(1804,1008905833407086688),(1805,1035897740129476703),(1806,572013234279342146),(1807,1031423831544217732),(1808,193141618154354977835541831686),(1809,53330676359197),(1811,8449581673792694198408),(1812,8449581673792694198425),(1813,69825498644547),(1814,69825498456095),(1815,5719862354968111621945484153880595),(1816,864780199165861952),(1817,119686534126683053747314694),(1819,314460346467232055938534055942),(1820,172883715090398951496594595656973022330886),(1824,4362338321),(1825,2251609936497704934788114019794990),(1827,51682952798215),(1828,7379400247656378327068),(1829,8486403079599613861916),(1830,1947304454500553425822304320954374),(1834,1031447472118210656),(1835,126459139055718),(1836,14757638469841804517394),(1837,572013784035156041),(1838,69825498644487),(1839,257520848090868980952139595793),(1840,3837386676580341112870),(1841,455614528965879823710009999493),(1842,99517145063510),(1843,864790645600198720),(1844,1338772745269375909803418336673796),(1846,56524071293054690513903766),(1847,237708063994631467303230963718),(1848,3837386691973973581859),(1849,1765480330611736622),(1850,396364600662204435),(1851,314467903397401872878243684358),(1853,15839568073),(1855,56221692011957276891422772),(1857,85770430586966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc2010c0210e09 0xb5c1af43558d2a 0x261c22f86bc8d3f 0xf44a546bd8a42) (w 0xeec1b083af01be 0x20fc28886bd102a 0x38e41e383df0a8e 0x216c2b485210992)) (q (w 0x4ac0b780fd0d2a 0x20ac3cc8857099a 0x322c06881410ffa 0x38c46441418282) (w 0x3446e98836899b 0x5060a0885d1012 0x1af657e82250695 0x22a611282350e09))) (q (q (w 0x28ca4a5c39519b1 0x1b40ac49878bee 0x1b8c11483a89467 0xe5433c42298df6) (w 0x301c70b89d08cf3 0x15a473b854f0a92 0x20c441a869514e6 0x3446b28791105a)) (q (w 0x3186071834c954b 0x15245e8cccd17a1 0x21542b48e390a9e 0x147429b8d1d10b6) (w 0x1a543cc88570256 0x15a45e888549917 0x237c42f4bd18a42 0x15242888bd108be)))) (q (q (q (w 0x347471c85470a9e 0x322c42d85690a42 0x1e6442b812b099a 0x3444158695066a) (w 0x1e6c4be8aa5102a 0x11e2552c141154a 0x341444e4bd18baa 0x1a4c2ee8ca09917)) (q (w 0x37c22eec33507aa 0xf5465086b904aa 0x177634a85dc9943 0x177444f86951941) (w 0x217406888370282 0x25f441045dd954a 0x50455287b10bba 0x107c4de81d28283))) (q (q (w 0x2fc177873a83a7 0x177620c841b15e2 0x89436e89fb0df5 0x1ec647d89f08e77) (w 0x254c69f84ab0efd 0xe544d6497d872a 0xb743218c8693f7 0x2bcc06b85dc954b)) (q (w 0x1a6455245dd804a 0x28f435586af0d2e 0x2a9644888710f76 0x30ac6638d67190d) (w 0x1774650c3d115e3 0x153c2a48c2b147a 0x21c43dd834d154a 0x20f419a88a11122))))) (q (q (q (q (w 0x2a960a0886301a2 0x321c66cc31715e1 0x1a5c34c864319c7 0x21c43dd86ab0d5e) (w 0x34441e88a11122 0x321a6b2c14110c6 0x25f44078cc70636 0x25f644888710f76)) (q (w 0xeec4288cd90f9d 0x224443887bb12fa 0x154c2a785490fea 0x20f455288271aca) (w 0x504450886301a2 0x12ec25f85c481a3 0x2ec00e8c748283 0x4ec626841c92fb))) (q (q (w 0x31366678138954b 0x179266cccc71acd 0x1d746c44d6585f2 0x350a3aec6e9167a) (w 0xc6c3034d43847a 0x36261c3835c9acf 0x37c66b189750565 0xa6a6fcc25b1951)) (q (w 0x1d32708c0610c12 0x9042e64e178c52 0x38d60eb86fa9c4b 0x106a71ccbb50c4d) (w 0x91416b4e3b9692 0x1f6c121878685af 0x1fec1dd87da9c7b 0x11bc35a85e89c7f)))) (q (q (q (w 0x178a35acccd0bfa 0x24f2722c44d089e 0x1cc0ae493d8c3a 0x11e623c893c9c9f) (w 0xaa632cc651af5 0xae042823900ae 0x2f8c20d81970e25 0x2160c985dc80af)) (q (w 0xa62389c0610531 0x16f2728c043008e 0x99a729c44b089e 0x2eda107c3a5041e) (w 0x7145de4bb79772 0x39ae0cb81e0977b 0x207a73bc0a30251 0xc4c3414e799876))) (q (q (w 0x38d60e28e349cfb 0x1aea726c0431c99 0x21451e405780ae 0x216611841b1192) (w 0x107a740cc1106dd 0xcec1a64e8583a2 0x3a2603982b29d0f 0xda183c3070871)) (q (w 0xe4c21e4037899e 0x10f614288ee8873 0x2af2267c0fb0e41 0x7f467647218daa) (w 0x33b61de8a2c957b 0x2d026cac3951b29 0x1b445a14b418092 0x1ae0358de89687)))))) (q (q (q (q (q (w 0x2b92184c5590611 0x3c73145fb8bf6 0x37a60da8e1495cb 0x32e22d7c44f0b5d) (w 0xe2c7004cb9822a 0x37c66ab8df09c03 0x13ba704c1b51c11 0x115401544ef89c2)) (q (w 0x136e26d875c8057 0x5fa3aec5231971 0x3ac015417f8d36 0x32e618b8cd88057) (w 0x39aa39dc2350e75 0x336620d8419017e 0xdba70ac9531c79 0x27160ce8199138a))) (q (q (w 0xcf4350820f0825 0x2ddc347836e841f 0x306451b4e3d8326 0x398e1c38a289833) (w 0x39ae42086a11715 0x1de20c5c1690315 0x18b410786510e56 0x104c4e386b905f6)) (q (w 0x11c2f3420f867a 0x17dc43d4e8b8092 0x30841494e8d8bfa 0x3fc124835e9843) (w 0x189e25f86269d1f 0x25ea748cb3306bd 0x14f448b4e938f72 0x18d418782809d2b)))) (q (q (q (w 0x1a2140c2cf182a 0x3472c40698202 0x3a5e11288c69cb3 0xe3c03c8a2908f1) (w 0x58408e44798a72 0x172c6f68d169d33 0x144274dc60b143e 0xc847424e9d8202)) (q (w 0x3a162348e9c8643 0x18646dfcdaf1b7d 0x3a7e29e85149d3b 0x28b2750c10b1361) (w 0x42c3c34ea38776 0x36840738ade9d4b 0x42c5774adf98f2 0x3a9e32385ca9b43))) (q (q (w 0x3aa637c875709e9 0x4da755c3871d45 0x7e41864b6196c2 0x190c31e87549d5b) (w 0x3ac625f87509d5f 0x3ace4e88a73198e 0x378275ac5491d5d 0x274453984bf0a7a)) (q (w 0x3ade19e8a369bc3 0x1b7c37085510e9d 0x3ae651b88968aa3 0x28da75dc21f1281) (w 0x26e40934ebd9376 0xbc4a04ebf83be 0x126c24b80cd00f6 0x15a4624407b88be))))) (q (q (q (q (w 0x148e29189008937 0xdbc13182611475 0x339c400490186da 0x17dc302860310fa) (w 0x8cc46c85c099cf 0x1c1c5bd8e0c9d83 0x3c5764b7b96e6 0x3b1630e86889d87)) (q (w 0xd4235ec6bd0dc1 0x11bc1344ec7846a 0x2d5c5de8e4084d3 0xd0c16189c69d93) (w 0x2dce34a8b729d97 0xdc2766c63f0d5d 0x190c35742138426 0x3b463198c249d9f))) (q (q (w 0xb9c1728023010d 0x21a43d589168047 0x36f60828dbc85cf 0x15d410986990d25) (w 0x1bec3b386e11822 0x3812109c6ff0dc6 0x12c445f80b30aba 0x245a702c2c9059e)) (q (w 0x2f366638cb9179a 0x1b1c3628579195d 0x25dc4054ed38d9e 0xb9e44082e69dab) (w 0x317a5ccc1951731 0xbd40114ed78346 0x3b660d9857c8047 0x2cde1108259166d)))) (q (q (q (w 0x2d86098812d16c1 0x3b6e42583c9106d 0xd6a76ec5410755 0x15745d74edf9a7e) (w 0x2ebe36186570962 0x3b866ab83870f15 0x2eba771c40506f5 0x2ebe361865d117e)) (q (w 0x1262772c7670ae9 0xcdc4144ee780ee 0x29f47694ee9866a 0x284e27f8a129dd7) (w 0x34c605989ab1a61 0x1b32776cb1b1dd5 0x3bbe20383af0616 0x337a082c1050efd))) (q (q (w 0x270c556423b8476 0x28f411a8c74955b 0x361266fca3d044a 0x378a6c2c641046e) (w 0x39c35e4de394de 0x1b044684ef1869a 0x1d3c2a486aa9de7 0x3bd61a58c790d1e)) (q (w 0x324257ecafd1de1 0x1732778c74f0d32 0x3ac6534ef78c32 0x3be611f82b4994f) (w 0x377a725ce4b0a35 0x27547534ddf84ea 0x3bee4ea85d09d4f 0x2ab277ec0ed1191))))))) (q (q (q (q (q (q (w 0x187427d85330ab6 0x61c51585a4955b 0x392e72587ec9dff 0x107c18f8cc511ad) (w 0xb4c5804cc583b6 0x2c064cf8d291816 0x2c72780c6470d15 0x15047584b1d96fe)) (q (w 0x25cc6ce8f038d52 0x3c16663869b02fe 0x3bc07385491d2d 0x2e6441985891dea) (w 0x235274bc1db0346 0x1b8c4fb8afd01de 0xc5c46b8cc71d2e 0x14bc0ed841f063e))) (q (q (w 0x19044eb87b89d2f 0x1d6c3d480150bde 0xebc157829f14de 0x91411e8243145a) (w 0xa7e55183bb043e 0x14a437f8ee50a2d 0xabe3f687e9022e 0x137400d80e50425)) (q (w 0x4d409c8517089a 0xb9c08b85290a32 0x1a645e382af0aaa 0x84e35486af0d1e) (w 0x14a434c81790a2d 0x5e63f68be7022e 0x5e464989071789 0x84c31b86410c86)))) (q (q (q (w 0xf4c66385810d62 0x390420d821387a2 0x30e4133475b853e 0x1c9c1b880f5000e) (w 0x5bc0338c110e12 0x84c00d86e30df6 0x106c09a813907a6 0x14a420f831f062e)) (q (w 0x21043ca8845022e 0x84e1a4875b1092 0xc5c20d8ed713ed 0x1d6e294841f063e) (w 0x84c3c88831106a 0xaba109c6b11bfa 0x1e1466381790946 0xabe18b841882f3))) (q (q (w 0x5e60bc87e987a2 0x2f1634c85750a2d 0x1aa4757853d0a2d 0x1ba43b38bc50d56) (w 0x2f9e08b8bc58dfe 0x33843a9876d1cca 0x2a8c1e3823d0486 0xa7e2c086b1053e)) (q (w 0x21043ca884517cd 0x23dc3f4829f1092 0x4ac0bc855b126e 0x2a8a0bcc5810d62) (w 0x20a414fc7df075a 0x7340e281d702f2 0x20e20bcc213037a 0x1aa431b8641120e))))) (q (q (q (q (w 0xb62109c69b1b1a 0xeb634d833d0792 0x334c74f846f1075 0x190432188390ea2) (w 0x20bc66386ab0d52 0x1f7c2948aad08ee 0x1e4c4168831106a 0x1a6c10981cd075a)) (q (w 0x29420bcc58102f2 0xf4c66f4213867a 0x107c18f83170836 0x1eac4408869103e) (w 0x1db622685188ea7 0x2f1426e84df0a35 0x2e241e9876d108b 0x107c18f83170836))) (q (q (w 0x1ac43a981170a52 0x1fa466f47538b02 0x1eac4408869103e 0x1e3419a8a02920f) (w 0x14a43b687e9108a 0x7140eb8907022e 0x1d4e2c086b10ea6 0x241e57e823518f1)) (q (w 0xc5c20c82f91cc1 0x17f42378907177a 0x2ab441789ed1076 0x20e43ad81cd0fbe) (w 0x204441a8f0519fe 0x1e4c41687911062 0x5e42c086b10ea6 0x1d4e0eb8e4082f3)))) (q (q (q (w 0x1ebc44a81171089 0x22cc434475b90d6 0x2e24662844d13db 0x2eea528c1db170a) (w 0x29443ad4afd87a6 0x2c3457e87e90ea6 0x5e4358875b8256 0x68c471829e94a3)) (q (w 0x1e4435883a313ee 0x30bc58e429f9062 0x1e44416829f1052 0xc5c18f81db1062) (w 0x204414fc8d7187e 0x20c441b8b0f1d2e 0x4ac528882d0f22 0x194a0bcc1790d62))) (q (q (w 0x16f21f8c4e107e2 0x1b3c3ad4a518976 0xa7a3adc1790d62 0x1b3c0958837161e) (w 0x3a5c3678836853f 0x20b4358829f1022 0x5e43ad88310f22 0xa7e0ca8c9e82f3)) (q (w 0x179a418c38506f5 0x342587c46f0bfa 0xdea58ec1ff1bfe 0x186415e4bbb842e) (w 0x37da5f3c245178b 0x1a6c16c4c9f8206 0xa7415080d485b3 0x355c53e8217049e)))))) (q (q (q (q (q (w 0x28341a9837d06fe 0x25ea14ec187031e 0xa8614283871dc2 0x6a46e84cdf8212) (w 0x36a2670c0ad081a 0x338400a86cd1116 0x222e054840d035a 0x2f6e1ba8bdb04fd)) (q (w 0x217c670c6411185 0x374620d8da9907e 0x19b6366866d0d8d 0x34ee366855f1a75) (w 0x28340d98bdb0705 0x10344dc888b030a 0x6f46e8488b815a 0x34ec1e38405111e))) (q (q (w 0xd4282888b0afa 0x157c2ad8c3d0962 0x28b40848d8911d6 0x14144b989308a0b) (w 0x362c31a45058a8e 0x151c28282190cae 0x10142af84b111d6 0x14162ad857d1a76)) (q (w 0x141406f8b3105ad 0x23ac61e8d3b078e 0x14162ad857d0212 0x6141c1803512d9) (w 0x34ec0d681b3036e 0x42428280a9081a 0x1a6c65f418591d6 0x1ea20dbc6ab0d5e)))) (q (q (q (w 0x364a282c9b10bee 0x23ec0db488b870e 0x151c084835f1aae 0x6da447c1850776) (w 0x12c444783531b62 0x157c0c283bb0a12 0x2c4c3e841858a8e 0x137474a488f912a)) (q (w 0x43428c876d0a2e 0x65412a82f90706 0x5041498043078e 0x8bc14d84190172) (w 0x25b6302831b1462 0x2f6e3ea8b131139 0x3b52447c88f12da 0x32fe3fd896d8d36))) (q (q (w 0x32fc0db8cc7111d 0x30f4551888f9b52 0x34ee1c48b0d070e 0xe245868387111d) (w 0x26e410c8de29b13 0xd4c6c48405075e 0x2f6a69dcc3d1a76 0x32fc6cd8293045e)) (q (w 0x21541178e1097b7 0x362642f87fd0f92 0x235c4044bdb97b6 0x61a6c9cb310f82) (w 0x6f41c18a0d941a 0xc6c5ed841f04aa 0x32fc6d48d93078e 0x196423b8ab897b7))))) (q (q (q (q (w 0x21540308d7310c2 0x2ae611786050c82 0x8bc55c8967148d 0x1ff43e486410c0a) (w 0x1b3c49b496790be 0x61476a8a31037a 0x2d844224ab9870e 0x1ecc436889703ae)) (q (w 0xf1c1e686410faa 0x107c5be84190d52 0x23dc76a8d9b0636 0xe1c358869b1572) (w 0x280255cc5810712 0x364e1178b618c82 0x21343fd8dd18c0a 0x4244b383871572))) (q (q (w 0x30f469d8389070e 0x100401a885892cf 0x3afc7028d29002a 0xebc1d889b9159a) (w 0x259c1dd84051546 0xe1c0c281091a76 0x2b3470f44018712 0xeec2028aa31b7a)) (q (w 0x28c041803e90b3 0x20a0c0c16d0302 0x20e0c3803f03f2 0x60404180891dd5) (w 0x21641c48387148e 0x9240c281091b7a 0x288c01f408388d2 0x14ec6d884950962)))) (q (q (q (w 0x144404184690b9e 0x42400a84690492 0x1e6a041c389030a 0x20c7708acd150e) (w 0x2032041cc3d0802 0x371a0c0c8611662 0x1f2442d885500c2 0x202224ac8f71662)) (q (w 0x106c46b81bd1dda 0x60424a87fd0f82 0x117c28384771bb6 0x38942e885f508a2) (w 0xdd410e82d50c62 0xe1c0c283c70816 0x4c61e88590712 0x60620080830482))) (q (q (w 0x297c36786650d89 0x17cc18582d486eb 0x9e423b821d1bb6 0x191c2e8430b93e2) (w 0x36c224ac9d50962 0xdd42e7496788be 0x33c41c143758ba2 0x1b34362821b0d9e)) (q (w 0x86e2e386570c6a 0x21244218b0f109d 0x954354868d0d36 0x173431b8631043a) (w 0x12544b383750436 0x20c12081810616 0x614084840110b2 0xd460640838712)))))))) (q (q (q (q (q (q (q (w 0x6060c4818f02da 0x86e366859b0d89 0x102c45f8c8d17b5 0xa7466f824f1776) (w 0x30f401b846b098a 0xd741dd8d57030a 0x424041835f007a 0x141c6f28126807b)) (q (w 0x85c2068a7d06fe 0x355c084835f1776 0x355c01e8d170106 0x3214084808306be) (w 0x20c6ab810906be 0x26146948186807b 0x3ab40c3429d83d2 0x14ec14e816d024e))) (q (q (w 0x2f245068152853b 0xbc01a829d0617 0x355c47d897b049e 0xeec01e851106be) (w 0x4240c2808306ba 0xa74523888e853b 0x93c01780350616 0x25ec1ae83bb187a)) (q (w 0xf447d85110a3a 0x20c1af8d57030a 0x2cc465f402f8212 0xbc5dd83c71b52) (w 0x355c1dd897b11f6 0x30f4041835d06be 0xf24598402f8212 0x2d8441c884d007b)))) (q (q (q (w 0x6166d48cbf1b36 0x25ec6198ce10f69 0x24c20c2c21f030a 0x1a7c1548935007a) (w 0x61412282490482 0x34f4084835d077a 0x8bc3fe403d805e 0x1b400a418590be)) (q (w 0xf41af429d8096 0x134707403d8212 0xc2e6c881588553 0x31621bac28502f1) (w 0x1bfc4fb844d0ece 0x1a5c0d180c3122e 0x318c2c68b850972 0x297464986af0d56))) (q (q (w 0x29cc61f82f11712 0x10060ed852f0aa6 0x245c1f681170ed9 0x1aac25c86970d36) (w 0x15dc37f87370d5e 0x2e2437f87670b1a 0x14bc2c481a3170a 0x36c34943ed83b6)) (q (w 0x4d409c801b01ea 0xcc0948abc81b7 0x166e6638c90892b 0x19043fe86051401) (w 0x1a6c35645c790be 0x171a34fc5530c82 0x399c01c89350482 0x31ac40a45c7843e))))) (q (q (q (q (w 0x15a457145c78b8e 0xe9417b86b88ecf 0xb3c1d742f787c2 0xdec5368a7c8edb) (w 0x223e56586a890b3 0x22fe19b869b1196 0x26b24b3c45b0961 0x153c3a74985870e)) (q (w 0x1efa4d6ccc70d5e 0x67435d49b99546 0x3712506c3e3074e 0x4240c74a238af2) (w 0x6547264a6d877a 0x2161ea8084950f 0x191455cc6470961 0x2b2e3018ad6957b))) (q (q (w 0x32e47068583083d 0x153c34a8e2d198e 0x146a5e4ca730a92 0x1e0c3d84bdb8ad2) (w 0x1ae46f08418981b 0x1f52619c69514ce 0x303647b8c0d12f2 0x33fc3ea8c6d11ed)) (q (w 0x303660687c30a3a 0xd2c07186910b85 0x151c35545c386a2 0x303634a8c0d18b3) (w 0x1a22635c3cf1865 0x18e43534c8589fe 0x39dc03f46398d2e 0x33c61dd87e299bf)))) (q (q (q (w 0x32a269dc17d16bd 0x28e42fd837105fa 0x6cc1d84d3d84be 0x36464d58d310d8e) (w 0x13926e3c6010e25 0x20fa272c33d176a 0x3b461a4de39196 0x37de32c8d5e9bcb)) (q (w 0x14426fec69b0d25 0x2f5a702c10708d2 0x298c1bf4bd78d42 0x387e0128c749c1f) (w 0x1742720c1b90afd 0x1442637c45f18de 0x39de299896711a6 0x1c8274ac117112d))) (q (q (w 0x1c8636989911de6 0x47a606cc0d0fad 0x47e1b8836d033e 0x111a756c1fd0891) (w 0x3b860928ebf92c6 0x56a690cd211a45 0x348e03f8a8b1dc2 0x112422081fd1199)) (q (w 0x11a412485d09dc3 0x1b7402c84869dcb 0x123c48b86fb09da 0x35d61238d74891f) (w 0x886110822d118d 0x223e34d8337111d 0x1a444158dd90bc5 0x11bc6f1834b147a)))))) (q (q (q (q (q (w 0x216c23b8cd310c2 0x156c367899310aa 0x18d24e0c5811382 0xb3c539853d17ee) (w 0x3814288893513aa 0x274407186370a6a 0x1a546f18eb306a2 0x215c42989c110c6)) (q (w 0x217c2c0855b02de 0x26d44e849c199fe 0x218429c8c6c9bb3 0x18242ff88550ab6) (w 0x8ac67f885f1382 0x39c74349c18f92 0x29cc5f88eb298db 0x31d4771829f10c6))) (q (q (w 0xa5c18e82ef04aa 0x214c29880611c22 0x4ac1d0879910ae 0x28f441582850692) (w 0x117c5234e058456 0x21543048e04948f 0x378c1a880e3148e 0x33fc42f816f0456)) (q (w 0x31f26f1c9c10b02 0x8c46eb4c7d8446 0x27064e08c7d1bc6 0xa6c177826910b5) (w 0x21543048485052e 0x18dc00d80271cf6 0x1c1c35488c70e4a 0x331c34783390676)))) (q (q (q (w 0x152451e834b06a2 0x215c4298a770a9e 0x265442e822b0f32 0x270442e8cff10be) (w 0xbf408c848e84d3 0x16d42d988b706e2 0x29a42f4856b0d22 0x97c237851f161e)) (q (w 0x19d431a448f8c12 0x2c8c6ed8c43060e 0x93a183cb5f0cbe 0x63c62a808d042e) (w 0x157c08488eb01be 0x20fc1d985d0811b 0x2341a983bb1b52 0xc1c01e850702a2))) (q (q (w 0x1604068802f08ee 0x54632085c4811b 0x1144232885f030a 0xc1c2af808d0a22) (w 0x11dc304848f10c2 0x1e6442b885310aa 0x344017882b050a 0x9a440a81090b02)) (q (w 0x349a046c85b132a 0x2822183c55f08b6 0x614302845b8c82 0xa143cd87b110be) (w 0x197e0468269102a 0x217c47d8d8b0ba1 0x151c32f88611b4e 0x2054046879b1a4e))))) (q (q (q (q (w 0x18140a8465f84d2 0x114422f885f030a 0x236142808d0cbe 0x6140a8c60516c1) (w 0x218a32fc28510be 0x18dc4e8839f0106 0x117c47d85d106be 0x2054084879b0cbe)) (q (w 0x197e142808d04d2 0x153c2a48e430a29 0x1aac2b48d611b86 0xe7c041869b10c6) (w 0xeec1af8cc7107e 0x1e6c42980df11f6 0x224a33ac85b0212 0xc5450486fb0282))) (q (q (w 0x6143208bf5063a 0x1d7433a885f1b12 0x197c42a860900c2 0x1e6442b885310b6) (w 0x1f244ca8269102a 0x4ea046c285011a 0x3b40e68229135e 0x35a411d8c76830b)) (q (w 0x21bc3db890684d3 0x2ef416e841e8cbf 0x197e44687b70cbe 0x21bc3db8c791d91) (w 0x274432f83d7111a 0x14a444c465f87ae 0x21bc32f8c328ceb 0x15542a68bcc8cbf)))) (q (q (q (w 0x28741ec83d714e6 0x25f409d475d8fe6 0xf641eb833906a2 0x3b450e834d083e) (w 0x25745b04857839a 0x228a449c8a30c0a 0xbe4726495d9ba2 0x1064149829b032a)) (q (w 0x1aac75a86a892fb 0x27063818b28932b 0x189a591c5211131 0x1aac06e854102e6) (w 0xe9c0c8841b0d52 0x1a6c1e4833d06de 0x189e446886f02e7 0x1a545338de10d71))) (q (q (w 0x339c23c880c9653 0x37aa23cc8a312ba 0x2f361c7826d1d12 0x374463bcb331145) (w 0x8f412189b09b13 0x10062008b929b17 0xd7c0818da98fae 0x21841c38d8b1baf)) (q (w 0x1fca6f0c02f0fe6 0x36a26ebc02f1bae 0xbc3f98dd70712 0x21846f0880d1b12) (w 0x26c468c8a109b53 0x252e1c4894b1b2a 0x229a68cc1031d25 0x36244064d959b52))))))) (q (q (q (q (q (q (w 0x375e5518eab1b53 0x100463587f3109e 0x365435880d10fae 0x3656430886f0b02) (w 0x31ac4278dd70eb9 0x229c446886f0f6e 0x2504477475d90c2 0xd7c3b18da89baf)) (q (w 0x1d743eb83890a6a 0x28c23aecd95113e 0x17d46eb4763839a 0x1fcc3b1880c9b2b) (w 0x1d7408187d70212 0xf1c5524dd790c2 0x14c409a810d06f2 0x395a552c7d710fa))) (q (q (w 0x8f41368aa51a82 0x1f5c0e68dd7070e 0x42408189b10fe6 0x229c3ae80e30216) (w 0x1d8c3eb475d90c2 0xbc3f98103154b 0x375e430880d0eba 0x23ec1af83891549)) (q (w 0x1fcc3dc880d1bae 0x375e430875d005e 0x26144a589131d41 0x1d740178dd7070e) (w 0x40c61b89b08ebb 0xe1c6c5835f0216 0x1d763ae895d101a 0x23724a5c64118fd)))) (q (q (q (w 0x257622084430652 0x1a6c354864118ed 0x228c4f58e2498ef 0x111c3548dd10c6e) (w 0x1b4c418827711ba 0x1d741c287b907f6 0x158c33f85a693d7 0x18f44518e0d1c4a)) (q (w 0x15542a686370c82 0x1aac35487f30a8e 0x23742218447077a 0x21bc3dc883104ee) (w 0x234213bc75d070a 0x80c2b186ab0a8e 0x9dc1e38a8b14ce 0x27ac453875d0f72))) (q (q (w 0x9de3ae86d50d36 0x1d741c28d711361 0x297461e87f293d7 0x18647124c7f8eba) (w 0x1aa432086371146 0x227c4f58277101a 0x9de34d8c7718fe 0x112422183f912a9)) (q (w 0xedc1c28d9693d7 0x9dc427875d07de 0x27e412188ba98ef 0x1ee41d78c77070a) (w 0x9dc42783b707de 0x1b5444f42778eba 0xd6a45dc69f0ebb 0xd62599c8a31666))))) (q (q (q (q (w 0x257444f4c778216 0xebc42788bb0d3e 0x34441ad88a30432 0x42c08489b10fe6) (w 0xb0c10a469f8f72 0xd7210ac5b104ae 0xca422042c38d3e 0x213c1fa88a68b63)) (q (w 0x1aa434fc69b0d2a 0xb0e59982c30c82 0x23740f78d330afd 0x14cc36a89370b42) (w 0x230c42748bb89f6 0xb0c320895d876e 0x3714211866e9667 0x15642c7859d0962))) (q (q (w 0x2af4390458f8daa 0x3afa2cec7b9084a 0x19be36a85950af2 0x237422386730b4d) (w 0x167433786cb0cba 0x163e36a87b90b1e 0x1b2c21986690b31 0x166636a85a50b42)) (q (w 0x15e44b18abd1301 0x16663dc859d0b32 0x16642878db111a5 0xb0c2c78e9106ae) (w 0x2644569844686af 0x163e36a85a90a02 0x227c59983571145 0x2ed46638b7a8b33)))) (q (q (q (w 0x29cc2aa854d146e 0x229c1ef869b067a 0x9dc41d886f0b32 0xef43f983b7109e) (w 0xef43f98a5b0586 0xb0c1db884f0d36 0x6f40a789c28b33 0x1bac4fe84470166)) (q (w 0x53e19688c50da2 0xedc2ceca5d109d 0x19a616183bd0fe6 0xb143a6855514e5) (w 0x1a6c35c89c705ee 0xcf44378a670ade 0x213c1de87f307be 0x9dc41d82c3076e))) (q (q (w 0x2b04568815c8cdf 0x26443608de715fe 0x15e44b1844707fa 0x80429c89390b1e) (w 0xd5c30f47218daa 0x140458d84d30d12 0x258c22389910d82 0x1b54100858f0af2)) (q (w 0x1f5c334889f0e42 0x1ee416183bd0b32 0x1f5c33788a70a6a 0x2264334889f0b32) (w 0xe4c33a87d68587 0x6fc09a43578586 0x96c652458f8226 0x16662398b410e86)))))) (q (q (q (q (q (w 0x282c09b80550a32 0x19a608b8bad0b1e 0x2dd2337c1cb1b6d 0x45c44c4675817e) (w 0x234e31b8ac28e43 0x1c8c09c80eb03c5 0x1bfc5cd8ca91416 0x229c05a85711682)) (q (w 0x96c42783f5119a 0xdcc28b8341067a 0x1ee43db8805146e 0x45c20a888d10de) (w 0x78e2c0880d078e 0x1c8e27d85331555 0x258c2ae8a230961 0xef40fd84451566))) (q (q (w 0x22640f186d50f72 0xe441c987d706ae 0x157613b883b0586 0x1fca49ccb410a31) (w 0x45c406866f0aba 0xe4c3eb83571132 0x9dc41d82c30722 0x39407584e48abb)) (q (w 0x18409c813716ea 0xf6c1ee855d1272 0x223443787b71d6e 0x16041c8880d082a) (w 0x1f5c44c811706ae 0x9dc41d82c30726 0xcc46c844e5914e 0x1b543dc88dd088a)))) (q (q (q (w 0x1f5c1ab889903c6 0x20ec16183910726 0x213c1db88a704ee 0x13964538d3309ca) (w 0x11142aec8ed12c5 0x78c36a87b903f6 0x26fc42783b70722 0x1f5c44c811706ae)) (q (w 0x139413b883b0726 0x151c45d48ed8586 0xc4c708887d14e6 0x22ee36a87b9088a) (w 0x18443e82cd1ced 0x22ec0de88dd0272 0x19a40718361043e 0x213c1db88ed0fe6))) (q (q (w 0x45c0f184e5137e 0x1ee43db83571132 0x20341c987d710de 0x9dc41d82c30722) (w 0x1a7c55f88a683c7 0xd5e31b86a71586 0x2c9448b87211b81 0x1edc0a6884f176a)) (q (w 0xe44406888d10de 0x1f5c0f1889f0a5e 0x9dc41d82c30726 0x13944e888a689cb) (w 0x18c41ab854f0a92 0x78c44f84b10c42 0x22621abc63712ba 0x78c44f852f0ece))))) (q (q (q (q (w 0x20ec16183930fae 0x15f477744e584ee 0x6340f38ad502da 0x154c3f9810914da) (w 0x25740f1889f0f72 0x229c26a84d10c6e 0x18dc1ab86af09ca 0x158c1fa86c682db)) (q (w 0xd5e68e88a6831b 0x2974631884f031a 0x78c44f852f0fe6 0x63616183930fae) (w 0x229c0f18e1b113d 0x10dc0c5896289cb 0xc1434184c70996 0x2a642c5418b895a))) (q (q (w 0x1a1a263c4eb0cfe 0x213c0c584c70aba 0x35841e383df0c96 0x14bc3dc84e514ce) (w 0xe4c3eb81e3113e 0x5b413b883b0586 0x62e453818d077a 0x228c08484650581)) (q (w 0x1a6c3558dd10a8e 0xe4c0f18391101a 0x132e0c6816d0586 0x27640f381f71a61) (w 0x131e2b184c689cb 0x62c27284cb109d 0x12c20c5c7b9031a 0x132e0c5818d958a)))) (q (q (q (w 0x28ec43e8055090d 0x17d427584ff08ea 0x1a0c34380b504ae 0x264451b836f06da) (w 0x195c26583c70852 0x223443787b90962 0x2ed419e818b02da 0x227c297884f164a)) (q (w 0x20341c987d703c6 0xb0c13b883b0722 0x1a1c26386ca8997 0x111456a865d0d06) (w 0xf7c5a28898898f 0x78c44f84cb114e 0x132e42782771076 0x1572272ca371131))) (q (q (w 0xef416187b90852 0x87c14a455d8996 0x121c22884750ba2 0x21f430f80610912) (w 0x1a1c2fa84eb09fe 0x13242b6864b0d06 0x229c05a8a670d72 0xf1c34f83f5119a)) (q (w 0x1ee41668ad5088a 0x227c2978391101a 0xb0c1c987d703c6 0x157426583bd02da) (w 0x1b2a0b6c18b0962 0xd5c0a683f50c66 0x213c2b183b70962 0x5b43f98a5d18c6))))))))) (q (q (q (q (q (q (q (q (w 0x78c44f852f0316 0x5b616183930fae 0x153c2c681d90dd1 0x159c2b684ef0e9a) (w 0x24620c5c6510ef2 0x29cc45342958d42 0xd5e0b686d1059b 0x154c3f98d891545)) (q (w 0x227c1c8880d06ae 0x62a1abc2c303c6 0xf7c14a86b917f6 0xd5c427833d164a) (w 0x5b436888a70d2a 0x20340f1889f0a5e 0xb0c1c983910fae 0x20ec446886f0f6e))) (q (q (w 0x189c41d416d84ee 0x213c0b6886104ee 0x5b451388608317 0x78c75187f283c7) (w 0x34643eb42c38316 0xb0c18d880d198a 0x20ec446886f0f6e 0xb0e0b6886104ee)) (q (w 0xafc34c8eaf05c9 0xf1c37483af132a 0x2cc461587e91906 0xeec551821f0636) (w 0x203418d81e30fe6 0x223443787b7072a 0x20ec0b688610316 0x1f5a0f1c2c304ee)))) (q (q (q (w 0x21bc3db81e3198a 0x218413b883b111a 0x14d433c41e382da 0xf543ad88a68587) (w 0xb0c3eb81cd0836 0x78c44f82771076 0xd5e142816d10c2 0x190c23ac7e91c41)) (q (w 0x20ec446886f0f6e 0x21841ab880d04ee 0x155423a44cb82da 0x21bc3db84cb0d5e) (w 0x203413b883b111a 0xd5e0b6886106ae 0x228c265c979114d 0x28b41cf824506ea))) (q (q (w 0x218413b87d71546 0xd5c3f983bb02da 0x36a4551416d8316 0x78c44f818b0586) (w 0x5b60b683570fe6 0x5b4412833513c5 0x5b451e88248317 0x8ac74e880c83c7)) (q (w 0x78e0b6882503c6 0x78c13bcd051145 0x62e0b688250316 0x67c05d801d1935) (w 0x4d409d841b083e 0xd3419c835103b6 0x267c62d8a8c83c7 0x37ac1c780b51132))))) (q (q (q (q (w 0xb0e41d83a30f6e 0x62c161831b1019 0x289c5c982f11646 0x1aa2161c7f30b3a) (w 0x232c34d835785ba 0x1576427816d104a 0x22fc34986250b6d 0x3cc003869b0d52)) (q (w 0xf2c6cc809f0e12 0x107c20c81c903ba 0x235446580250aba 0x22343db884f066e) (w 0x5bc095816d104a 0x28446bf40078586 0x228c2aec38f0c32 0x20941158237101a))) (q (q (w 0x28822b3c40502da 0x157473d880d11de 0x1aa431b8cff1146 0x1c1400d868f080a) (w 0x4ac43787b70676 0xd441a5833902de 0x1c0b688250ace 0x1e0c5883b0586)) (q (w 0x1f5a161cadf0dc5 0x1edc45380071d2e 0x5b4412888d10de 0x22345e440078316) (w 0x1e00387b710de 0x2094470868f14b5 0xe5c0a7418b82da 0x154c68088a70fae)))) (q (q (q (w 0x5b441287b91a3a 0x1864295800710c2 0x1f5a0a7c18b101a 0xe5c41d818b9dfa) (w 0x21840b688250716 0x3404412455d800e 0x263c4d8456782da 0x159c3eb80791a92)) (q (w 0x1c430832d0aba 0x15760a7887d0c2e 0x16760b6822b1049 0x39ec28886470ac1) (w 0x16040b6882518d2 0x117c2ce853702de 0x53c43e855d101a 0x53c68087d6829f))) (q (q (w 0x53e451816d104a 0x1b441dc8a79098d 0x229c34f884f0c6e 0x29cc35589730d5e) (w 0x157600388610f72 0x20342b0ca07109d 0x1ee4263832d14f2 0x1c430816d104a)) (q (w 0x213c71c86a8898f 0xfd434f883b1dd2 0x21bc26383c707f6 0x1fcc0038861111a) (w 0x131e0b6882518da 0x3b1a2dbc4c91131 0x241c2cd461f81de 0x229c319c6950b37)))))) (q (q (q (q (q (w 0x21bc3db84c70cd3 0x153c0b68825111a 0x1f5c297855d0a92 0x166a263c14f0fe6) (w 0x1edc1dc884f0d36 0x5b4412888d10de 0x1c8619b83aa8b37 0x1edc26386d10cd1)) (q (w 0x20942cd888d10de 0x53c3f987d702da 0x26b2263c00710c2 0x15242638637120e) (w 0x21bc3db852f0aba 0x1fcc0b68825111a 0x229a263c7d7029e 0x111c1e388c50b6e))) (q (q (w 0xe5c19681f30f72 0x22622aec00710c2 0x1b442cdc8a71c3a 0x218430c886f0aba) (w 0x27642b0455d800e 0x166c0b688250f72 0x131c0f9855d101a 0x228c003886110de)) (q (w 0x3be20a7c14f0fe6 0x1b46a344c784da 0xee41f784d88abb 0x7cc57384ca89b3) (w 0x21841c5832d029e 0xb1417244cb800e 0x194419182370c46 0x1ba404f87790e5e)))) (q (q (q (w 0x1a845b782f7180e 0x1c44687b7066e 0xa140b68825029e 0x383423e89ca8647) (w 0x162c457883317b6 0x370c4fa81c3033e 0x15a45ee89a1180e 0x15a45ee83230d2a)) (q (w 0x223443787b71132 0x132c3f9800706c6 0x53c43e86030a56 0xc8e3688e068387) (w 0x26c4092803902a5 0x132e3dc8dff0166 0x132a128c03504a1 0x255c6ff825115fe))) (q (q (w 0x1e430e82bd131e 0xcb40a785b902da 0x1ee400388610716 0x218419188a70386) (w 0x2cd435c41c3800e 0x1edc1d282f7141a 0x2a2c05a83c7111a 0x5b441283370f72)) (q (w 0x229c1f7884f0d42 0x1c43081c307f6 0x29c45f884e8387 0xe2c0b688250f72) (w 0x70c2b387d684a3 0x21840a782510fe6 0x31b41344251800e 0x94436888a70d2a))))) (q (q (q (q (w 0x21bc3db81c30fae 0x5b4412814f111a 0x53a003c00710c2 0x1c41d833511be) (w 0x12c2003c16d104a 0xe5c77041c382fa 0x8ce119815084a3 0x20940a78007101a)) (q (w 0xcc4466400782da 0x16c20a7c4430892 0x53c0fb8ad5119a 0x14dc71442698772) (w 0x37fc0a3895885ef 0x132e11f896a828f 0xf341e5877512e5 0x4341e3871e8acf))) (q (q (w 0x166e2b485170992 0x1d722d8c0b9090d 0x35dc46e45b7800e 0x20ec003889f0f72) (w 0x209419b884f066a 0x213c1f78a7102da 0x209419a83371076 0x20941a685b702da)) (q (w 0x3c0c0bf466982da 0x213c663869b12e6 0x19a407687f3014e 0x1c446886f0f72) (w 0x16dc0b688250fae 0x16de4378c6a814f 0x3bac19788f51631 0x1ee430c865f114e)))) (q (q (q (w 0x20943eb8007113e 0x237c451466982da 0x189c34d883b0cd2 0x21840b68825066e) (w 0x2844580472f814e 0x229c0bc84051aa6 0x218414287d70cbe 0x2094003889f014e)) (q (w 0x29e397884f02da 0x5b405388931019 0x1ee413485608e5f 0x29c406816d104a) (w 0x1586003889f0daa 0x1fcc3adc0ed16b1 0x29c40687d70ac2 0x2eba2b0c16d104a))) (q (q (w 0x267c44c88f71a5e 0x28f4071883b148e 0x1b3c3dc859d06a2 0x1fcc3eb865f114e) (w 0x1cbc2b08861154a 0x5b44128007113e 0x1b8a2cec0a7101a 0x16744278b7d16fe)) (q (w 0x15844308adf179e 0x1f5c446886f0f6e 0x5b441280a7101a 0x1fcc1dc884e814f) (w 0x8ac1c5880c8ac3 0x13e4258459d9076 0x227c36a8dc50b4e 0xac4040472f800e))))))) (q (q (q (q (q (q (w 0x20626b80d508ce 0x3b4464859d06a1 0x2cc040808b0fe6 0x13e434586870cba) (w 0x5b441287d70f72 0x227c36a8937014e 0x1cbc2bc818d000e 0x1ee455984310daa)) (q (w 0x2060538007113e 0x22e45182371595 0x18dc0b688250c8e 0x12c4322808a831b) (w 0x21f40408637031a 0x1b540b68825126e 0x3422040c007113e 0x191434488a30bea))) (q (q (w 0x28fc1ce89550c6e 0x37144b285910af2 0x1ee42ac84b10cae 0x1b54053816d104a) (w 0x20ea045c007113e 0x14a409a81171dd6 0x7ec3f980ed1132 0x22c04081bd0406)) (q (w 0x5b441287d70f72 0x20ea040c007113e 0xfd41fd8ee909ca 0x20943eb8081078e) (w 0xc44331408182da 0x3ba451b883a8117 0xac60408e40831b 0x234454588cd0319)))) (q (q (q (w 0x20943dc88990562 0x1c44f86d502da 0x1dca0c6c3c70fae 0x1adc3118651120e) (w 0x1f5c43787b71b86 0x229c34a816d104a 0x3b475942b18102 0x13ac24385131416)) (q (w 0xac42b1856f0b4e 0x23bc03086950d52 0x2094446886f101a 0x14c404088a702da) (w 0x227c36a893710fa 0xac644c87d7000e 0x23244df80ed0ac1 0x45c0b688250fae))) (q (q (w 0xe2c196883b088a 0x1f5c0c688990562 0x1c44f86d5014e 0x229a0c6c081114e) (w 0x1f5a040c0811b76 0x20340b688250eb6 0x7ec3f980a70716 0x1c44f8081031a)) (q (w 0x5b40c588248563 0x7ec3f982b11076 0x1c44f8081031a 0x2ab4301887c8103) (w 0x19044538a010d9e 0x227c3dc8979046e 0x20405383a1000e 0x2ae20c5c16d104a))))) (q (q (q (q (w 0x213c1978b191816 0x19a4453869b1dd6 0x62c45186190cbe 0x1f5c003889f0f72) (w 0x2184053839b0742 0x62e0b688250102 0xe84334868f0699 0x20443080a70736)) (q (w 0x1f5c0c587f301da 0x612053c16d104a 0x23fc50e82f11dae 0x29c45188990a52) (w 0x21bc3db818b0fe6 0x218441287d7111a 0x26c2040c16d0102 0x1c44f85351d0a))) (q (q (w 0x21bc61940a78102 0x7fc29a8b1a830b 0x62e003889f0102 0x195c30c86450d05) (w 0x203445186cf065e 0x1c44f8b3111be 0x12c40c6c16d104a 0x20ec19a818b0ab2)) (q (w 0x61445384051356 0x1c44f87b9078e 0x20320c2c16d104a 0x62e0b688251502) (w 0xac630c89e31b5d 0xcd446f88a30316 0x1c44f85590962 0xb320c5c16d104a)))) (q (q (q (w 0x20ec003889f1816 0x151c2ac84b10316 0x28020c5c007113e 0x228c11b864108f2) (w 0x20940408007113e 0x19dc2e642cd82da 0x23c42d285a30cf6 0xec410c82c91236)) (q (w 0xb341cec0a7075e 0x1c44f85350f72 0xb360c581850102 0x227c29a87b90739) (w 0x62c0c28081000e 0x2094166883b04ee 0x246c1d8418582da 0xf140c2418b8d8e))) (q (q (w 0x107a0c2c41502da 0x156c4c9427792fa 0x4ac4468277087a 0x2040c281f502de) (w 0xc6c003889f0d9e 0x20340b688250456 0x5b467f882484ef 0x2c646578682859b)) (q (w 0x3b4a1cec6cf12ea 0x2af41ce80a30812 0x9dc16688a30c32 0x9de003889f0f72) (w 0x192c35b856f1d65 0x12c432282cf0c6a 0x21bc05384651132 0x144434a816f111a)))))) (q (q (q (q (q (w 0x229c07e855b0a6a 0x1c44f808104ee 0x9dc4538e57030a 0x29c2db884e814f) (w 0x195c5d1818c830b 0x3bac0ff8c1f0962 0x189c41d85350d9e 0x204003889f0f72)) (q (w 0x213c0b68825066e 0x29e0c288a7014e 0x2040038535113d 0x20ec10788a6830b) (w 0x111c1e38a8b1322 0x8043dc8285072e 0x227c04080a710c2 0x49438f418d800e))) (q (q (w 0x111c34f86aa841f 0x209213bc397065a 0xb362a3816d14ee 0x151c16682771019) (w 0x227c36a80810402 0x9de0538861000e 0x1a7c466818d109d 0x1ee41cb832d088e)) (q (w 0x9dc0c289e50a02 0x29c43082010daa 0x6360408007113e 0x22640aa85251519) (w 0x3b044518e8500fe 0x2794280851108a2 0x6142d2856310fa 0x1b5413b899311de)))) (q (q (q (w 0x227c05388610402 0x6344068081000e 0x348a166c16d104a 0x404464883b071a) (w 0x14040c682cd01c6 0x1b5413b89e51326 0x29c43082010f72 0x614003889f0102)) (q (w 0x38ba003c16d104a 0x1b8438b80e7021e 0x1041f587350e66 0x1dfc6e687930f3e) (w 0x1340278013001e 0x2a405080ab0f2e 0x29e36a8ba88103 0x5b60098a1d1d85))) (q (q (w 0x5bc5398eb113a1 0x15bc4d0879f0f4e 0x1a5435c864d0d76 0x37343de8383078e) (w 0x1ee20c2c04d009e 0x5b43c381850be6 0xf1c02886b90c96 0xfbc49a86950f5a)) (q (w 0x1ef4009800f0706 0x5b6026804f1b9a 0x1e3c3c58e3700ad 0x34460b838f0b02) (w 0x10434a816d0256 0xf1c1bf879f0f4e 0x3c1c183ef126a 0x13c6e687bd0026))))) (q (q (q (q (w 0x28743c34057809a 0x28402b879682db 0x15e3c980ab0152 0x6445be81d30f0d) (w 0x38c0aa81bd03ea 0x4c007804d069a 0x12c3cf87a70082 0x151c4cb4185866e)) (q (w 0x14d434d8184831b 0x6146f5878a830b 0x1e4c0268c170f1e 0x6160508057009e) (w 0x2a40c284110705 0x15c20a83a30156 0x6160278793009a 0x320c5be8c71122d))) (q (q (w 0x6443cf87a70082 0x2c541bc41d3866e 0x74c3c5838f0566 0x1aac10f84bf0a92) (w 0x61457788cb0d52 0x1a6c0258013001e 0x13460b878f00ae 0x2b320c2c04f0f26)) (q (w 0x2df416141d3878e 0x1e9c0208b7f179e 0x188c2f142778f3e 0x17f474f8751034e) (w 0x291c00387a308de 0x160444787b51b06 0x1443cf87a70082 0x36743c384bf0f26)))) (q (q (q (w 0xb0e007801300ae 0xb0c57781d311ad 0x232c3c580e301de 0xcdc13b834d18da) (w 0x2c4435586a90f26 0x1eb40098ec3001e 0x5b20e9c0570d36 0x355c1e384110106)) (q (w 0x3b0c0e9878f0706 0x3c0268415030a 0x2ac054804f0026 0x20e02b83a30f26) (w 0x5b63c983851aad 0x3b42a389090f0d 0x3b0c1a68a7301c6 0x10841fd838d0f7a))) (q (q (w 0xe0c6ab83c70856 0x13c009800f009a 0x1e3c19b869b0f26 0x15c041879b02da) (w 0x1eb429287a280af 0x40c1ca82a88107 0x144025893c82db 0x14843d640838106)) (q (w 0x23243c7418595de 0x804630815483a7 0xcd428e804b009a 0x3184154427780ae) (w 0xcd428e83630732 0x9de3c7827700ae 0x20e13b851d0105 0x6f40b68a310f15)))))))) (q (q (q (q (q (q (w 0x5541548393126a 0x147404182778206 0x3c009804b009a 0x614009800f1622) (w 0x145a041c013001e 0x2a42be418581ae 0xf1c33682b68587 0xe6420f841b0626)) (q (w 0xd8c02781f3126a 0xaa41618013001e 0x1340718155037a 0xcd41a5821f0096) (w 0x1e2a161c0570f1e 0xb0c103839711c2 0x1e3c19a80a90142 0x38c0aa82a900ae))) (q (q (w 0xcd41a6804b009a 0x552154c0570f1e 0x34743c380fd03e6 0x13415487bd01a2) (w 0x4c0078aef0096 0xb0e62a87b88553 0x3c02682770551 0x145a13bc04b0026)) (q (w 0x15c08b81350b06 0x1dfc36886c68553 0x4c00785170ad2 0xb346508934859b) (w 0x1e9c020854f0a92 0x2a42be83c70f3e 0x3b0c04187ad022e 0x3c577805704ee)))) (q (q (q (w 0x154c07a42cd8026 0x4e400d800d0e16 0x32f419f83410b06 0x1e7c0208a371892) (w 0x2bbc3d68057022e 0xaa41668013001e 0x3b0c0078aef0f5a 0x3d6041801304ee)) (q (w 0x29743cb83f51575 0x2ac05480a102de 0x17c423780068553 0x93c4cb85c90f46) (w 0xd741b088b30722 0x13c009800f0a22 0x3712166c05700a2 0xe443c58a39078e))) (q (q (w 0x376c003805706ba 0x1dbc2be8051009e 0xaa43c382cd0abe 0x15c08b800f15de) (w 0x2a400982771d86 0x24c452e87868553 0x4c00783b7077a 0xaa448187bc859b)) (q (w 0x20c0078aef059a 0x9dc7618057022e 0x20c3b342a98026 0x13c2f9437980ae) (w 0xde43bf865900a2 0x3c57782771d86 0x3bc1a7437f8026 0x1e8c0408e270f6a))))) (q (q (q (q (w 0x145c237856b0aca 0xbe4028804b1166 0x97c3c58261197a 0x15c08b833506e2) (w 0x4e400d86e08103 0xfac0ec8735026a 0x1e7c3d380411552 0x37944b9808084c3)) (q (w 0x1e3c1bc837f000e 0x3c577879b0552 0x3b0c02b80f50106 0xfb2040c01304ee) (w 0x1bea154c05707a2 0xdcc740841d05de 0x6c2b280bd0552 0x4d409c85890b1a))) (q (q (w 0x2040ed88b10a46 0x1e7c3d38041022e 0x9dc761800f15de 0x3d402b80830026) (w 0x74c02b40818f5a 0x4243c340f581c6 0x15c009800f186a 0x2bbc07a87ad01c6)) (q (w 0x4c13b8ec3001e 0x17841b840818102 0x9de3b3805681eb 0xaa64eb80290b79) (w 0x29621a7c1d91899 0x1e3c3da879b059a 0x4d44b485c103b6 0x20c00d801d003e)))) (q (q (q (w 0x25cc1f5401d80ae 0x1bfc39b81db0b06 0xde63d382f90082 0x1e3c6da81791269) (w 0x17643c58371066a 0x4c00785ff0a0a 0x175402b8363009e 0x15c57088e686ff)) (q (w 0xf1c009800f0efe 0x191427b876e873b 0x2f42c685470582 0x186c033849903b2) (w 0x177c12f878b003a 0x1e9c22f839d05f2 0x158c23d80510096 0x22cc1bf85170ad6))) (q (q (w 0x3c57782770efe 0x20c08b80810a76 0xe760098ec300ae 0x126436386710d99) (w 0x16f2204c0510096 0x187420484510d4a 0x1a4c0ec80bd0b1a 0x1e9c17c836500ce)) (q (w 0x16b41e3847b00ae 0x38d44d740678f16 0x304417e876904c2 0x239c19f8341067a) (w 0x1e2c00e806706e2 0xe743da8d3d0b5a 0x1e7c3d3804106fe 0x158c45982770efe)))))) (q (q (q (w 0x20429d85170ad6 0x15c0418ec3022e 0x19e009800f15de 0x14402786150be1) (w 0x370402a859884c3 0x19c3dc82610f16 0x22cc23d879f0082 0x20429d85170ad6)) (q (w 0x15c0418ec3022e 0x19e009800f15de 0x15c3cf87a71bf1 0x98c13087b886cb) (w 0x1d14133426180ae 0x154c06d439d88e6 0x76405e870b0b1a 0xdfc00e8769001a))) (q (w 0xd943c58261073a 0x1a3c348833f0682 0x19c51b8cbd06e6 0x1dfc23d879f0082) (w 0x145c2b588b304ee 0x3b0c08b80810a76 0x3c57780570106 0xd8026))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1884262),(6,8264825973538160304137),(16,163418362088262686699541340166),(17,663568504858282274705457250320),(21,454903696485195781),(23,140200014946461),(27,125357748953229),(30,9408740298684563169433),(43,1105974),(49,5354813653491273922465216791248900),(50,9740205143287027277828),(52,7969822190145161535621),(53,69218235057809073017856133),(56,8449545644995675234437),(61,70126147119322284827148440),(62,900803498022609028),(63,900812294115631236),(64,15034155143),(65,1106009),(66,38386272762113288212750342),(69,1144045712696983743),(70,864777446627999785),(79,14942214005766452543494),(83,8302034753246343995552),(87,103366643687583),(88,11878801470),(89,95668115996806),(99,869298094390616118),(100,900812295256481924),(104,139653010686105),(111,8449473580253670703168),(122,4095641094161493803030),(130,9371761230047985442942),(142,10256632915856673923090),(143,84023517550922875531362322),(144,10256777044239291973655),(145,10256777044239291965458),(147,10604445847),(148,12215107735),(160,468429892825489444),(162,455615133428830169469295992983),(163,65591346981557735961862278),(165,109961968525449),(166,1148524020469555370),(167,77378373745328265700311174),(168,6778331172),(175,824258248618221716),(178,8221816542505878541784252990168284257365033877510),(182,972877036656992391),(185,351317059181174839),(188,9408659225637147705369),(190,1153052362061488304),(191,3959857178),(192,544755279439181199009454989460),(194,423386749323091987),(197,9445881488110492541084),(198,1031443075413737565),(200,549474892626935839),(211,255045572327589054522597621764),(215,869297544702009501),(216,9999704117),(219,15302344796),(225,1153052362195927216),(233,98965106647060),(239,69520245237368733740368022),(240,1947304454500553425822304321011718),(241,1967611632577615003517378703294470),(262,314456719652852702304954155014),(263,869299193969369241),(265,391848905669009433),(266,30527553908795554436251683),(269,1148548761964232865),(272,2150158270771006118232481115291654),(276,2048716508564178817836828718137350),(281,6778429481),(285,119989614136321549866778630),(294,125356406538405),(296,633883637721729148219506761862),(297,869298094726373530),(306,10846928735012546469922),(307,10847144907794660253730),(308,9445602263284059447430),(315,4981192910386475229209),(318,819750800968704165),(319,1035923583082487970),(320,584378731420946396319946408099),(321,1035927981531652258),(323,292768064330965033),(330,69825297080375),(334,92919605436553),(335,396351403905458184),(336,100617462030484),(340,3984965150914137309189),(343,4362584111),(344,1058471817855279154),(352,71335072974976156246933652),(353,1148526767771803750),(358,869298644079140961),(363,125906229436456),(364,35738289135666),(371,32039855021072293331976208),(372,90067113599800497121017868),(374,38387232159456449800847398),(379,1031434828875374745),(386,77380624464303882124443856),(387,112713432015001),(388,9445746394416463216788),(389,7969822202239789465736),(390,828762947555868816),(400,35736879603729),(401,9408708776785840775321),(419,120894722026998438381764626),(423,3579091737044815364113),(426,8523374642),(427,8187682853),(434,40803128164558280233000969),(442,1148517971879534617),(444,22433278252669597399770194086048505872),(448,7010591510957521100953),(468,14647012061240264728582),(470,4362559543),(473,1941563),(502,2555823798236346395029036312240144),(504,38085258972452033805811718),(512,53330676260889),(521,69822948237350),(540,869294244891959449),(541,38387195193896963911598121),(555,1459208065542299652),(556,1459221259950268420),(557,57181383393316),(558,15369609417),(568,179226167279687),(569,179227241021511),(570,193141618154354982783344156678),(571,1638599),(581,77380034168492421826535621),(583,17115778057366090004492059910343041030),(585,121503283060772),(586,477899867524660401515835531397),(589,572010484828921881),(596,14942340130748496445506),(597,6936804533563036999813),(599,58337681405931764137042073),(600,1917132),(608,59380540940341),(611,70126146975197199670255779),(612,69825498636350),(613,69217792399012145541701768),(614,9999671349),(615,729669461565677620),(617,36724304899071363174214820200782700689),(620,7121285486199331594393),(621,1416241615949024695872086655212401595296907270),(625,106115490029721),(627,10604470331),(628,973047167450103448657668915204),(631,18445188629502782599727253331441336326),(633,1513254010118275088),(634,1513262256791060496),(641,1008921229187940496),(655,463924094242054217),(662,3578997135614385790996),(677,436900846807425041),(680,1182071540534589411627787189699643125589393412),(686,70126146975193350909665413),(691,2150175601931187174183351988912134),(697,12913153249393756520478),(698,12913288357932669026334),(699,12913288357382577635358),(701,17047486687),(702,15034212510),(703,17047478430),(711,3246874671996763054100),(717,58337422993857403861794903),(727,250093812170447533423001124868),(728,31435318297265438485389329),(737,8117540229332121067556),(739,105564190449728),(750,12961311758887716257744121076692197382),(765,495452590638030889),(771,454903697760395272),(783,3556974597),(793,38386973792431834325524486),(796,7181475932),(797,567041827403446286853348728966),(808,1648378493627318318),(809,1648386740300103726),(817,1144045712696983726),(821,8818575088861592231974),(823,3246811620502199779345),(826,1947304459941309981958837532590086),(828,118759403888793),(830,7248388125),(846,499933647189983279),(858,38387195198408261328429094),(862,14647012061239056580612),(868,247725469846380563),(876,32945885226422773955600390),(877,14352044320389790793794),(878,14499438098204019703812),(879,1825580282690812405835944039596036),(880,14647012050793696116740),(881,14610172612439680614406),(882,14794766178158820032578),(883,2150187987981889525463080228667396),(884,15089787958356128956422),(885,9445602264932320272537),(887,3252489),(888,3318025),(889,1582216129874555527191914881269764),(890,3219725),(891,3350797),(892,14351918195407746891782),(893,14462598659850004201478),(894,15053020601789300105250),(895,14794640053176776130566),(896,257520848090868980952139612177),(897,468404600568045576),(898,163418362088262686699541282820),(899,14499618272979467206722),(900,3252501),(902,3350805),(904,3252503),(905,3837251556495415623705),(906,3350807),(907,3219739),(908,5719941592802364574673127533150226),(910,166075907614470545595699802427335911899159),(911,869299193969320086),(912,549471593689333786),(913,125909182521542),(915,3252519),(917,3350823),(918,3219755),(920,3252551),(924,3350847),(925,16118471640268921975052720241322901510),(927,3252549),(931,2760999),(933,1076457628526428294),(934,33551602663466231138893870),(935,14610298737421724516418),(936,262472305979671133941301526556),(937,4362280977),(938,15053020595190753755202),(941,29139809837081),(945,35736879603737),(947,4685909892270431592473),(950,1058450378654703779),(957,109962035494984),(958,92369849450536),(959,139648849444990),(963,89070911914012),(971,837765198806908986),(978,123615100264523036400721926),(980,125355198283876),(984,1040457421494329478),(999,35738087776304),(1012,4362526767),(1013,128656551936028),(1026,396364600662482969),(1037,15571132617),(1038,69823350923296),(1048,869299193969549478),(1049,436900846807654432),(1058,20937288262838119044576606509005406214),(1059,56631627382837),(1067,2576083920687165116235796510351366),(1068,77076437420313189220139142),(1075,1012654901366972714194714017796),(1082,8560230603689764896913),(1089,69823915592351685700534424),(1091,1026932878649893001),(1093,824258248953725061),(1095,55529297059877),(1108,163424104817965265562871414790),(1109,10201342041),(1110,15034024025),(1112,436897548205482015),(1113,436896997308817433),(1114,99517145063558),(1115,54429986775078),(1116,4058752127206357917737),(1118,8523224525002375504008),(1120,15089733908562725355524),(1121,884795),(1122,631419546219453162339865665670),(1123,2150158270771006118228631549427716),(1124,3691421716),(1125,3959857188),(1126,869299743993495686),(1127,77379960349964539975245969),(1129,15905841244),(1130,3959857172),(1131,53330676531225),(1132,55531981414441),(1133,463904850171019305),(1135,6778429490),(1136,3557179433),(1137,436900846807285789),(1138,1941725),(1139,4058752127205888016406),(1140,842272647127736468),(1141,103366241058973),(1143,126457260343401),(1145,101167217803417),(1146,1941626),(1147,13423018073),(1148,4685936913316762279977),(1149,125906229436550),(1150,4058752127208773836841),(1151,35737349365785),(1152,2089281327771814240621441486815236),(1154,129757741818020),(1155,1787965339506778118),(1157,129757741351045),(1158,129757741351061),(1159,69823350890544),(1160,127558718529700),(1161,828762948092846232),(1162,12950091770787864870978),(1163,2150158270771006118235229424582662),(1166,1031427680908771462),(1167,9445804950007913652393),(1168,833265447134036008),(1169,7416419879478747119752),(1170,6198831172425498492968),(1171,1049448671051579432),(1172,1049449226176331828),(1173,9445804952208547520681),(1174,990910678432129177),(1175,8412440461270913384512),(1176,102265454100538),(1177,900819442619162696),(1178,105563988983872),(1181,129757943210185),(1183,833258850064269364),(1184,127558718398628),(1185,125907571646628),(1186,98966919217204),(1187,7416419867933875028104),(1188,1153049062788432048),(1189,6980149316),(1190,68010047216041584393093256),(1191,15369576612),(1192,1148524020469555354),(1193,846777897163497635),(1194,869292046204256390),(1195,8560158545546373832840),(1196,869295345141883030),(1197,828762948092846230),(1199,105015240040582),(1200,7010591510957722460310),(1201,106114751643782),(1203,15705120965),(1204,30240126828564),(1206,125355600338984),(1207,163424105334474099626738761732),(1208,1148524020201087126),(1209,753723),(1210,97318121750662),(1211,999525),(1212,1040485),(1213,828761848581095558),(1214,17281911249664149852270349782383558680),(1215,140203236270263),(1217,70126220757662197494259848),(1218,1031424932129874068),(1219,60480052568134),(1220,29139474128901),(1221,7010586999660439797894),(1222,869297544769233046),(1223,8560118009301034098824),(1224,1148524020670529670),(1226,1837535724686655554),(1227,1031445275444060308),(1228,7416311779893550694536),(1229,827484),(1230,6899911046515867852950),(1231,1148520721666203798),(1232,572024229395619902),(1233,1067479019459887158),(1234,842274297670262934),(1235,68010047053911997807755400),(1236,9371810715761507786807),(1237,1148522920890466438),(1238,14610307748470075277378),(1241,788223404620939427),(1242,127558718398573),(1243,7121298999747529744544),(1244,6899897525270080618520),(1245,753715),(1246,14647012061240600272902),(1247,69822948237334),(1248,17281546136577700606478073787406417924),(1249,9445881511201578803369),(1250,571991241227755547),(1252,3837319124235667931153),(1254,10846928735012479344649),(1255,1026919682362122292),(1256,1040492),(1257,10872717398),(1258,15705350341),(1259,59380540940324),(1260,9408708775135029731462),(1261,85768417255452),(1262,1044945627757355141),(1263,129208187396292),(1264,129208187412646),(1265,11073396786),(1267,8523265057397478129798),(1268,129208187412678),(1269,633883637721715641268915404934),(1270,436887651258654745),(1271,127558718136453),(1272,127008962584740),(1273,1004400035360940166),(1275,2555776747748960717202868393869318),(1276,869297544769216676),(1277,1031423831812808852),(1278,9445602264932320223377),(1279,3800358072196287201288),(1280,59380608049188),(1281,3691397127),(1282,1143983578275848215),(1283,3959857193),(1284,486445941139406884),(1285,328785314464317460),(1287,468400752277266437),(1288,855785096552456355),(1289,9445795925764081000593),(1290,1062976521021759652),(1291,3246955742287815188500),(1292,3579082729849251667993),(1293,125355600306229),(1294,35738288889881),(1295,129757876101284),(1298,1031430430157873321),(1299,53330676416541),(1300,1040435979876753577),(1301,14966800539),(1302,103366442524829),(1303,103366442524825),(1304,4362412064),(1305,65288783422201560281809029),(1306,463926292795432998),(1307,391847256133091353),(1308,463904850170945558),(1309,1582191373794443236556237485244420),(1310,3691421732),(1312,59379802349604),(1313,7121271974300132548756),(1314,855785096552505513),(1316,76771438521382533326905352),(1317,57181383196725),(1318,139646433173529),(1319,139648178307161),(1320,3984965149814424313933),(1321,30240126844950),(1322,1876169),(1323,9445800448059164459184),(1325,8188076061),(1326,6510043165),(1327,8265132246904217993364),(1328,1148545463832084614),(1329,83019034189894),(1330,105014568083506),(1331,8523595838),(1332,436899197540294726),(1333,6174449684),(1334,8117436686676826235020),(1335,16040419490),(1336,9445602264933326987424),(1337,1040476),(1338,129757741654212),(1339,6174449705),(1341,62870636635070971071570060),(1342,1148522920622030982),(1343,109962438172777),(1344,3691421737),(1345,123616244075262640916799494),(1346,125355600289829),(1347,237708063920772435063622270985),(1348,7121294495598011400220),(1349,869299743725060230),(1350,83019436851287),(1351,77378373745326614822183049),(1352,131404458352762),(1353,1062975419295539364),(1354,55529028624425),(1355,77378373745322217379725465),(1357,9445881510651823202480),(1358,77378373745326066475729030),(1359,855784545856987286),(1360,3914975527545929783801383878918296),(1361,102816485245085),(1363,3247018808627597598759),(1364,2555776748051376657561661292544006),(1365,1031443075883933894),(1367,1582186419313723367543556622385158),(1368,9408902454662783312048),(1370,1153052360450637933),(1371,2576128491667288936085706539925510),(1374,1941733),(1377,8523710556),(1379,65289410679062857581273236),(1380,57430765657765662059315344),(1381,486444289992597540),(1383,112711620190370),(1386,869290396399935622),(1387,486445941139087396),(1388,1076417492459208742),(1389,3837386668332527419400),(1390,391843407506751513),(1393,423386749323370521),(1394,55617007930405251917725829),(1395,9408708773487305949344),(1396,1764762774112797123438590556241924),(1397,571993586896374400416123781254),(1398,89070643478552),(1399,123156175028320),(1400,1967616584338141084430151201439750),(1401,34088551882774),(1402,55617303037778584380014728),(1403,1783484831301648413),(1404,62870636635070970534658181),(1405,1148521271623344298),(1406,35737819144217),(1409,109961364119641),(1410,123158725328985),(1411,1144024266716463193),(1412,900819991233503286),(1413,69822587350213336656715910),(1414,15033630809),(1415,463924643527991334),(1417,53330676359193),(1419,477902286040499523664370442374),(1422,9371729704300569567366),(1423,12215083159),(1424,1026943871617933408),(1426,32439284391977),(1427,4685936917165052977193),(1428,572013232198762545),(1429,1582191373794258791633498526580740),(1430,140754602672223),(1431,14757827656764711682078),(1432,4362584105),(1435,56628808589347),(1436,119792354467904463218360025467838519214084),(1437,3579064689608527872017),(1438,2576128492272046993798200480104454),(1439,463926291855884326),(1440,3763460089245669244944),(1441,9408708775686396182662),(1443,128656552149046),(1444,1008892082800304153),(1445,680125463254999048),(1446,3732416507834016463859367297622024),(1447,486445941139456041),(1448,128656552132660),(1449,572010484829003835),(1450,262470492148165809933201719312),(1451,119688341966159519812812806),(1452,3557105684),(1453,70126220505434775140106327),(1454,48380189507591),(1455,128656552230976),(1456,6980149284),(1457,71939646596709328875757604),(1458,1062976521022054601),(1459,69822948040727),(1460,1053968221651796116),(1461,3837377670479926861830),(1462,128656552034344),(1463,69825498406943),(1464,8187830322),(1465,1040463),(1466,1947304459941199242945950717706246),(1467,69827175915551),(1468,4685869343927108313108),(1470,35738087710761),(1471,35738087579673),(1472,797194311400996900),(1473,3837233542096906035205),(1474,53332220174368),(1475,869298094457921684),(1476,48380659310599),(1477,100063745957947),(1478,3837251552646923583513),(1479,69823350923305),(1480,468400752277372933),(1481,53330676531229),(1482,549473243359518746),(1483,743151116342337574),(1484,396351403905458196),(1485,1582191373794258791636246970105860),(1486,869298094457921700),(1487,127558718095429),(1488,118479416146543790589607942),(1490,1008890439170523188),(1491,9445602264933595349041),(1493,1076452127142633570),(1494,3246811620502199762961),(1496,468396903650959368),(1497,1148524020133961894),(1498,32439284260889),(1499,727940178934492593807220350984),(1500,468400752277348360),(1501,855785096552423587),(1502,119686534126683053747281926),(1503,468404601037856803),(1504,8052374124127189899089050991738886),(1505,3246955737339543060497),(1506,8449437544858776797320),(1507,12214222855),(1509,1157550457016320096),(1510,77075773301490041740353689),(1511,35736879570961),(1512,1630311),(1513,628911625031406149845175746576),(1514,3246847647099859902472),(1515,69826370822199),(1516,463906499706937385),(1517,4685909892270431715350),(1519,1071984270166646947),(1520,1071983718397567139),(1521,69823350825001),(1522,2109588495269298967992738181750792),(1523,8449437547608025669768),(1524,1040432130579177622),(1525,104465954168871),(1526,33551602663466231138893873),(1527,499956736397221924),(1528,69825230233662),(1529,67076786413587),(1530,58830852235305),(1531,131400163344478),(1532,7099155351487940967603626408411166),(1534,7379512870086816366620),(1535,833265997897244821),(1536,122601452789830),(1537,57181383442473),(1538,2089281329887581998899633628454937),(1539,572024230268117079),(1540,7121294495048188510236),(1542,684616969194512408),(1543,391847256132993049),(1544,14499438109751106387972),(1545,2150175607069896720337866078683142),(1546,1058448727910678691),(1548,4685968438514153873433),(1549,29140413816857),(1550,3246811622151735681029),(1552,55617339679012918816743460),(1553,571992890495377430),(1554,15704875175),(1555,212947450041573385342862540804),(1556,53330676531231),(1557,53330676473887),(1558,869299194237894814),(1559,102266796204086),(1560,14647012061240264540164),(1561,572013232198787134),(1562,3579060193705750372372),(1563,824258248953847960),(1564,463919145969852438),(1565,463918595274367001),(1566,106115154485405),(1567,53330676416537),(1568,101167217672229),(1569,140754603065568),(1570,4058752127208774099017),(1571,896268008799526934),(1573,8264871014483444801632),(1575,572013781484757033),(1576,3837386664484639416328),(1577,423386749323190303),(1579,103366240927781),(1580,1810554),(1582,7248568412),(1583,423386749323436063),(1585,436900846807261209),(1586,574464631308560197744541761685),(1587,21103644591356310488466182758950109190),(1589,572013232198787131),(1590,3556974611),(1591,1062975419630133268),(1593,855785096552390815),(1594,12961311729172318836749695477174288388),(1595,846777897163456645),(1596,14647012061240264695814),(1597,110621361574202984026677284),(1598,3557105699),(1600,2150185509078721673959301611405318),(1601,53330676359185),(1602,9445804950007443751057),(1603,17614238560734473457059873699916021766),(1604,396345906414428165),(1605,1026943866785685557),(1606,783714856385847430),(1607,119687567288492211101597762),(1608,14610370803813130551362),(1609,745501),(1610,794715),(1611,118757188673605),(1612,855787295844008087),(1614,7248552027),(1615,8301863595017275383944),(1617,884787),(1619,119988322720108007177494534),(1620,1582191373794627758048966672064521),(1621,1941631),(1622,217894071489105704831718440980),(1624,1144016568390000669),(1625,14462814860124271362078),(1626,3800452665933491150870),(1627,396364598179258390),(1628,222852783929053307267423911942),(1629,3800425643785031442457),(1630,391847256133115929),(1631,125356809191464),(1632,9445602261634254364705),(1633,1144044612849598590),(1634,29319329115003569402224646),(1635,107),(1636,29140413898787),(1637,553990587083579417),(1638,463922444571959369),(1639,436900846807162889),(1640,140754603008159),(1641,140203236565190),(1642,1459221259950268425),(1643,77378373745322217379700889),(1644,1947346554134476421414485649195014),(1645,990910678767476869),(1646,8560158544446459527332),(1647,7379517376985113370756),(1648,827451),(1649,2150175605558407404426254113759238),(1650,3557007379),(1651,7379553414028603498597),(1652,1008905833676054624),(1653,980477830959744093445263982598),(1654,106115221594269),(1655,7969822189595405746312),(1656,7084401007450525270044),(1657,140203303690406),(1658,65288746528717261757423752),(1659,6174449700),(1660,1153061708111552695),(1661,6778429460),(1662,55528894210073),(1663,827445),(1664,53329870954521),(1665,6778789917),(1666,6778445877),(1667,129757741613093),(1669,6980149301),(1670,876645),(1671,819747494782476325),(1672,1031427681110368419),(1673,572024229194113079),(1674,55616823408919120069165201),(1675,108312969625734),(1677,8523427186985137283208),(1678,8523620381),(1679,8560118005452542083217),(1680,534850550051423522048869318800),(1682,1040432681274597526),(1683,990902432094724249),(1684,10403119255),(1685,846777347407552660),(1686,7951019038277249810684646955024390),(1688,9445881486459211481222),(1689,17114341551),(1690,77378373745328265700499632),(1691,941305654743367768),(1692,680091924392255496),(1693,77380034159485221967626304),(1695,1144013822497169534),(1696,125907571744937),(1697,815244452360814616),(1698,9445777915215808602288),(1700,8449514110450958409861),(1701,572024229798068271),(1702,572024229798092847),(1703,119988322805680797674160132),(1704,127558718095469),(1705,1148519072331587753),(1706,99516675170438),(1708,815240603197677592),(1709,684603773108674584),(1710,30239120105491),(1711,1153061708312830135),(1712,8523726942),(1713,101167352037535),(1714,4058752127208773902383),(1715,454903698901245960),(1716,14610370801064351481922),(1717,680100174488068169),(1718,1810491),(1719,1071984270166532259),(1721,59380540940329),(1722,70126147015730145602445445),(1723,842274297670394025),(1724,869297544769233062),(1725,574464631308560197744541761668),(1726,70125077104573321095487640),(1728,1040457421292904614),(1729,1040457421293019305),(1730,56631627423797),(1731,139653681873022),(1734,35738087776288),(1735,69825498628125),(1737,6980149289),(1738,1035953819652227177),(1740,980477830443131674390876635142),(1741,125357748199465),(1742,32439150026777),(1743,1148519072331473055),(1744,1008905833206161504),(1745,7248552013),(1746,6778789965),(1747,6913040425),(1749,7248551965),(1750,12818325552),(1751,129208187396260),(1753,140203236073638),(1754,1031430429688012966),(1756,90716957892709),(1757,1810559),(1758,1031427680908845189),(1759,15571132580),(1760,3579064689608527888401),(1761,69827176415279),(1763,3800358068347996520473),(1764,2211045117290069507489452437585924),(1765,1031427680908894356),(1766,1148520721598955670),(1767,31435502800738821360656454),(1768,827433),(1769,69823350890537),(1770,869295345544437913),(1772,127558718398591),(1773,1148547113099509926),(1774,127006882062505),(1775,1148544911861538985),(1779,905319193217540233),(1780,495233748711197223085636001940),(1781,1148518521636069520),(1782,1044962120432017571),(1783,1153052362330144913),(1784,6789226070776797757576),(1785,824251651682672790),(1786,69822255308815611099938950),(1787,1153061707843068087),(1789,54406347819577128927174708),(1790,6577152050),(1791,869290396399902854),(1792,574474000815766656490729963654),(1793,31435318297265438485454865),(1796,495233748711255771530059260052),(1797,729669461565677654),(1798,314473646127153998485709750338),(1799,6789226069122295193670),(1800,328789163828871193),(1801,900812295524974729),(1802,465521072037487810044169093148),(1803,33551455076002842580369454),(1804,1008905833407086688),(1807,106179065685379636817495466535520273825798),(1808,193141618154354977835541831686),(1809,53330676359197),(1810,1062977070777671843),(1813,69825498644547),(1814,69825498456095),(1816,864780199165861952),(1817,119686534126683053747314694),(1818,118477608307068424572575750),(1819,314460346467232055938534055942),(1821,1008892082800541721),(1822,571991241227771935),(1823,6973684503757633945628),(1826,60480119693379),(1827,51682952798215),(1828,7379400247656378327068),(1829,69520614028083886188363798),(1830,237708063293524588113074257929),(1831,65288783422205408773832849),(1832,57177826205703),(1833,59380608049219),(1834,1031447472118210656),(1836,1338772741642229448518014897012740),(1837,572013784035156041),(1838,69825498644487),(1839,257520848090868980952139595793),(1840,3837386676580341112870),(1841,1040435979809628329),(1842,99517145063510),(1843,864790645600198720),(1844,1338772745269375909803418336673796),(1845,102266796236867),(1846,56524071293054690513903766),(1847,237708063994631467303230963718),(1848,3837386691973973581859),(1849,1765480330611736622),(1850,396364600662204435),(1852,6641291777432923570201),(1853,15839568073),(1854,1153052362330144817),(1855,56221692011957276891422772),(1857,85770430586966),(1858,1031445275443667077),(1861,57181517660167),(1862,125357748199527),(1863,1031425481885556869),(1866,1026875694313054231),(1868,688312495490894232518423412759),(1869,8707903660212201382022),(1870,15369314468),(1871,418884799030812742),(1873,102816686710941),(1874,815240603466113052),(1875,128658431582413),(1876,237708971168674583382570696710),(1877,842273747780313245),(1878,77378373745326615895941265),(1879,1837528577391312962),(1881,4685905389769711960092),(1883,391847256401567769),(1884,8412165691662844444697),(1885,127558718398501),(1886,414378998635094041),(1889,89070643503128),(1890,9445804936813304217769),(1892,980486897386778786308575928326),(1893,69823149596707),(1894,6778749005),(1895,753741),(1896,16040419495),(1898,125355600855080),(1899,48384350609439),(1900,15034212507),(1901,8264979114614571147327),(1902,4501424438782214946858),(1903,9371792767341615718526),(1904,633883637721729152618023035014),(1905,1148520721666203814),(1906,129757741490309),(1907,70125372288515545213771921),(1908,102266795630643),(1912,14610298741270015213634),(1915,129757741392036),(1917,129758077427876),(1919,5192853998051395959656150228697228),(1920,9445777926760882086064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc200ecebd00ad 0x45c00e89bb06f2 0x160c0ec856b00ae 0x45c28b800d0272) (w 0x20c5778ec304ee 0x36009800f00ae 0x30d43c3810903a5 0x3c577800d01c6)) (q (w 0x3602b80131d86 0x1eb200ec06115b5 0xb34271800d801a 0x19e009800f15de) (w 0xf60a9803d040d 0x1043c5848f0585 0x144027879f0f4e 0x2043d685370f46))) (q (q (w 0x2bbc041800d01a2 0x15c0338013001e 0x2f41ca803c817b 0x134081806701a2) (w 0x14dc05480a10096 0x1ee201ec00d0102 0x1e2c73a846f1b02 0x3414470873b0f6a)) (q (w 0xd341a585dd07a2 0x1e9c02089351162 0x2bbc028804f0f3e 0x14dc3d18013001e) (w 0xcd4040800d0f5a 0x15c041803d0f1e 0xe5c19682b280cf 0x13c02588e10f16)))) (q (q (q (w 0xd2c10f8067001a 0x15c01e878f066a 0xa4c05d8296801b 0x19e0538a7e807b) (w 0x7ec5368acf011d 0x284009800f0ab6 0xe4c64f40818156 0x20c28b40a78402)) (q (w 0x340538ec3022e 0x1eb402b80130096 0x15d42aa8914817b 0x2ed46638c930d56) (w 0x1e1c06dc9bf0d36 0x3c1db83bd1262 0x15c3cf87a70026 0x1e7c3d380da83a7))) (q (q (w 0x3b0c3d68117017a 0x1604009804b014e 0x4e206dc057001a 0x1e2c505806102ee) (w 0x1ed43918db50f46 0x20c028804f0c82 0x340538ec3022e 0x1eb402b80130096)) (q (w 0x4c3c386ab0d52 0x1ce43b54207801e 0x68c17c857507d6 0x1a542a18a3706e2) (w 0x1e1c06d82070d1e 0x3b0c08b8581001e 0x4c025800d014e 0x1e6c05e87ad00ae))))) (q (q (q (q (w 0x4e433a829a81b7 0x30641b98bef06ca 0x1ef41e38571146e 0x5341d7878b00ce) (w 0x28b4040821f0722 0x1e9c02087971546 0x74c0b785630106 0x3b0c3d68117017a)) (q (w 0x1604009804b014e 0x156c3cd81fb00ae 0x28405580a901b6 0x4240c484e7001a) (w 0x74c06d855b03f6 0x3b0c08b8581017a 0x34054879b014e 0x1eb402b80130096))) (q (q (w 0x1ef44bc87b480cf 0xe7c1428179048a 0x15c1b188eb145a 0x2112040c12b082a) (w 0x2bf417880bb07aa 0x73420f81390836 0x4c04080a78f0e 0x3c2c0879f0082)) (q (w 0x19c02b87ad022e 0x29a040c083001a 0x84c3cb80810776 0x104009800f022e) (w 0x2a400685810f3e 0x19c3d680a10156 0x5aa040c0570106 0x6f451840a78152)))) (q (q (q (w 0x5b43c58067017b 0x40c025804d02aa 0x3404087830a6a 0x8046c6893480cf) (w 0x14d40718155037a 0x1346ce8783069a 0x340258013001e 0x15c033878f066a)) (q (w 0x12c02689a68103 0xc240478efe81b7 0x1e6c3bf81fb0da6 0x3b0c08b8213137e) (w 0x15c05087ad01b6 0x24c404087870ab6 0x206006800f0026 0x376c31b8efb0f69))) (q (q (w 0x1ee4354821f111e 0x1dfc65d869b1196 0x1e8c3d68117137e 0x13c29a85331d86) (w 0x19c3c7800d00a2 0x3c00980570106 0x13c0d88080809f 0x3c49880670f1e)) (q (w 0x64c20d404f8026 0x1e0c29a894c80a3 0x38c025804d01da 0x20e29a80da8103) (w 0x23c25682d31859 0x3b0c3d68cbd078e 0x2842ad818f0106 0x7ec07180ab0152)))))) (q (q (q (q (q (w 0xd3404087870772 0x19c3c78057066a 0x1e6c0078013001a 0x29bc10d4081809e) (w 0x106c1e380a7076a 0x12c0268155037a 0x1dfc07687830a6a 0x1e9c020879f010a)) (q (w 0x4c3c3834d01c6 0x1e3c19a8081001e 0x34027805700ce 0x5e404187828097) (w 0xcd4470878b06c6 0x214071877f00ae 0xcd4040804b069a 0x3c00680670f1e))) (q (q (w 0x1e7c3d380410026 0x1864345400d80ae 0xedc4a8400f865a 0x10630580068027) (w 0x198a025c8bd000d 0x1964003404d8baa 0x15e2f58006809f 0x1a033c5f1000d)) (q (w 0x17bc00340818bda 0x2162f980068107 0x9fa047c5d50505 0x184400340a18baa) (w 0x2a63068006814f 0x1a055c615000d 0x184c00340db8c1e 0x5ae2ea88c4829b)))) (q (q (q (w 0x1a0b6c275000d 0x196c00341b18caa 0x81e13c800683a7 0x1a109c26f000d) (w 0x9ec003421b84e6 0x9be4f8800684c3 0x23ba139ca9b000d 0x2d8c00342758baa)) (q (w 0x9e65ef800684ef 0x1a13dcbe1000d 0x2d94003427f9562 0xb0e4f380068507) (w 0x1a166cb5b000d 0x3344003430999a6 0xd964c18006867f 0x1a1bcca1f000d))) (q (q (w 0x2bac003437f93c2 0xc162ea8304873b 0x1a204ca61000d 0x2fa400344119106) (w 0x10c67008006883b 0x1a21ecded000d 0x37d4003446792fe 0x1266514800688f3)) (q (w 0x1a256cb0b000d 0x17540ef44d79a4a 0x139668d800683bf 0x1a273cddd000d) (w 0x360c00344f78f62 0x148e73180068a0b 0x1a2b0cd6f000d 0x175414045659d36))))) (q (q (q (q (w 0x15d64f480068503 0x1a2ccc5d51c95 0x33cc003459d9bbe 0x17066d980068b6f) (w 0x1a2e4ca15000d 0x17546ca40079bee 0x22e2ea808a8bb3 0x175632e83fd0d95)) (q (w 0x3b9a00ac00d0029 0x1f7a2efc61d09fe 0xaba063c82b018e 0xd345bf8e1f0796) (w 0xabe19b834b044a 0x25cc0bf85411d5d 0xaba2f5c69b0d52 0x270409b42af8ea6))) (q (q (w 0x1af22f6cbad00c2 0x232457b823501d2 0x3405945ef947a 0x5ae006816a8167) (w 0x27ca2f8c00d1199 0x344b145f3801a 0x1836006874a8c17 0x2762307c00d1315)) (q (w 0x344c84611801a 0x185600689aa8c27 0x257a30dc00d14f9 0x345454627801a) (w 0x19660068a9c8cab 0xb0a32dc00d12e9 0x3456a42c3801a 0xe76006839c8cbf)))) (q (q (q (w 0x22d2204c00d0811 0x3458b4663801a 0x19b60068b428cd3 0x3552338c00d12a9) (w 0x342184675801a 0x11e600684788863 0x12b233bc00d1bfd 0x3431d44ad801a)) (q (w 0x1a7e006897a8c77 0x13da352c00d1239 0x342b244f7801a 0x1c2e0068d308acb) (w 0x345a397c00d1dc1 0x3442c4733801a 0x1cee0068c8c8e6f 0x2c723a2c00d11f5))) (q (q (w 0x34128474b801a 0x53e006814e84a3 0x51a134c00d04d1 0x344f54147801a) (w 0xb2616489b2801b 0xc040d480cf0165 0x44409b41a98886 0x9e4548837a8ea7)) (q (w 0x45c4df475d840e 0x14602885dc8ed3 0x2b942eec1250165 0x107c115897c8ed7) (w 0x1dd61c784988edf 0xe5c21783810ce1 0x21c37a86ec885f 0xcc432a408780ca))))))) (q (q (q (q (q (q (w 0xe3437ac4430892 0x1e2e1c68ae68f07 0x111a191c3fb0645 0x1cc32a478f8caa) (w 0xfdc33b44998932 0xec23c9c7830882 0x186c20747978be2 0x37bc0dc86150606)) (q (w 0x53436286c30d06 0x13c62141b9809e 0x19e23b80668607 0x4ec09b81cb1475) (w 0x1cc32a860e881f 0x1e7e039815a8f37 0x31da3d1c0a91275 0x20a3d3caef19d2))) (q (q (w 0x9542f087ad829a 0x30641b9846d0c96 0x1ec608b83d5100a 0x20223dacb491461) (w 0x308459847b78ec6 0x3a3a3dec31b0f73 0x7ac30547d78712 0x24423c9c79303d7)) (q (w 0x2c9460247f38e8a 0x494690480d867a 0x20ee02786c4904b 0x2754323855f0581) (w 0x1a5435c48458962 0x216602085b6909f 0x28f410f826f08ed 0x18dc1bc48618612)))) (q (q (q (w 0x28f4354886f843e 0x322c43088a10d2a 0x21f65e882f690c3 0x21845408809161a) (w 0x194a441c8ad1916 0x2e7c031488d85fa 0xd3473a86dd0dda 0x28f410f8235044a)) (q (w 0xbdc43c85fd08de 0x1ebc095889517a2 0x202430c833510d6 0x21e475d8a3c8ddb) (w 0x202430c87d31976 0x322c43088830dda 0x2bba376c8951502 0xcb430c84c71a92))) (q (q (w 0x35d457748618716 0x367c4308d7d0166 0xe2c1968ae7098e 0x218630c86ed106e) (w 0x2bdc20f82dd06a1 0x22143f78b4901da 0x220e3d7886b120e 0x1a3c10f8d510d51)) (q (w 0x1cca447c34d06a2 0x19146d785cb047e 0x38c42288938c32 0x218442e8883111e) (w 0x255a430c6190fa6 0xcb414f866900a6 0x3b2442e83e90716 0x370c0bf83c71096))))) (q (q (q (q (w 0x14f42a087ef14ce 0x331c321874f1926 0x228434a8a7313a2 0x1864483873510c2) (w 0x20dc442886b0f5e 0x22721f4c7d30dda 0xa421f4c3e919fe 0x2ef4099866985f2)) (q (w 0x107c598890706a2 0x221443587af0636 0xb3c00a47358456 0xb0442283af08d2) (w 0xfbc3f786370772 0x38c07686a90a8e 0xd4434789bb1096 0x374444e88e1140e))) (q (q (w 0x1f4c39a885d0456 0x184632f86108583 0x20dc1f482c11011 0x3b8a160cb0d0dda) (w 0x328c47043e984aa 0x212c1f485e68cbf 0xd2c465869107d3 0x230c34683e88e6b)) (q (w 0x202430c8d510d52 0x227439a821f0456 0x17f444a846f1b0a 0x27f430743e990f2) (w 0xfa441b473587f6 0x70437143e98dda 0x28c4190829305f2 0x8ac3b78b31137a)))) (q (q (q (w 0xe3c42e88090636 0x221443587af071a 0x11bc44a48458256 0x17f442283e890c3) (w 0xb04376883710f2 0x186c4228bba87d3 0x202427f824b0bfe 0x18ec55589dd1282)) (q (w 0x20dc16083490c2e 0x92e5e883e90dda 0x227231dc6410981 0xb0429b863b0496) (w 0x8946e4424b87d2 0x230c06c8541046a 0x25cc46a88cb198e 0x21144cf884b02fe))) (q (q (w 0xfa6442886b0f5e 0x1d424683330d09 0x1cec625864502aa 0xec41da83c505a6) (w 0x9e41a486cd1db2 0x11dc29b82610082 0xc242338a071096 0x10744048859009e)) (q (w 0x92c37688370582 0x2024503884b080a 0xb043768837083a 0x2c841f442d38496) (w 0x20dc16082d3083a 0x11e2169c24b0dda 0xe3c301887900f2 0xfa603c84768667)))))) (q (q (q (q (q (w 0x12361c7859d08f2 0x190411b83331401 0x14141f484e48667 0x127a199c333113a) (w 0x98405984ff0a6e 0x1bc053885908c6 0x494027827b15de 0xfa63208ad684c3)) (q (w 0x8ac130889d1642 0x98609283331012 0x182418483e91139 0x8ac130887908ee) (w 0xb4c09283331012 0xb0437688370496 0x15bc00b88c68497 0x190c21e82cd15de))) (q (q (w 0x10419c833b0c7a 0x2024115834b0d52 0x11dc4bc889d0a0a 0x221443587af115a) (w 0x3762130c8950d2a 0x1e421842d38152 0xb4e16982608667 0x202459088d91805)) (q (w 0x2ac19943e9913a 0x2ae13082d307d2 0x98630b89b50d51 0x98443c88ad1871) (w 0x22540558979113a 0x472055c695021a 0x15c47598c3919ca 0x15bc4e88eaf0e2a)))) (q (q (q (w 0x22544568ccd023b 0x21e4095888510d6 0x281c42542d39142 0xe3420e898d1012) (w 0x228406880ab05a6 0x1a5413040ab906e 0x92c05588a104c3 0x2272055c6ed0582)) (q (w 0x228405582c192f2 0x92e5d280ab8496 0x395444e8b211b25 0x92c1af8ce91012) (w 0x92e05588210712 0x2f5c64988f90e99 0x212c3f783df164a 0x331c1db83bd0c86))) (q (q (w 0x21ac081835d13a2 0x20dc06883931142 0x225405588210496 0x40c34f42d39012) (w 0x208406883338726 0xb02068c2d30156 0xb4e0558821048a 0xe4c0f983bd0cd9)) (q (w 0xfa6055882101a2 0x92c41b87cf1095 0x315c171441d8636 0x7841d780b7057e) (w 0x28c43f483c707a6 0xc6c20e83bb1662 0x1ebc0b783e910ba 0x20dc404812b110a))))) (q (q (q (q (w 0x2de05588210496 0x11d41f4c5551d9d 0x2024442886b0f5e 0xd7220ec24b106e) (w 0x1aa434d884b076e 0x17a418a86528863 0x97c237821f0526 0x11dc304830906be)) (q (w 0x1ac444a8e7b10f2 0x92c41b880901a2 0x1fbc20e885d0726 0x1dc40558821016e) (w 0x1904321889d0e0e 0x324c66384310c6e 0x21741c9888510d6 0x208405b87ef083a))) (q (q (w 0xc0413e40b78156 0x34642c827f0b9a 0x342125c45d0961 0x1a7a13ec041157a) (w 0x208405b827f872a 0x7f430940b78156 0x393a20ec66d0882 0xcf46fe446383fa)) (q (w 0x208408180b688eb 0xef447540b78156 0x167601788a089ff 0x33b2336cda106bd) (w 0xe4434f46858722 0x374440480ab1042 0xa4c17886528ddb 0x17fc46d85e5043e)))) (q (q (q (w 0x1dc413e836104be 0x20244258707076e 0x1a6c2aa88a1106e 0xe141c8868f0d1a) (w 0x1aa466386af13a2 0x1bb444e8c930862 0x20846d0888510d6 0x253c43c44318156)) (q (w 0xd841db884b101a 0x2dc3e9888510d6 0x2082376c0ab1042 0x1bb439dc0ab1caa) (w 0x9f641b880904fa 0x208412283910cd9 0xe441af466d8156 0x35cc18146ed847a))) (q (q (w 0x1f3e44e86d11012 0x24022e0c2130b81 0x111c41b83c7067a 0x52c01580b515ce) (w 0x337430e887900fa 0x1f4c442886b0566 0xe4419686d1016e 0x1a4a015c0ab1042)) (q (w 0xac1368837067a 0x212c34d85c10b5a 0x8f41c886ed13f2 0x4405588210f9e) (w 0x3372008c89d0862 0xae11e8213029a 0x44109c2c11141 0xc244e888a08023)))))))) (q (q (q (q (q (q (q (w 0x184304848508da 0x21e4582880908a2 0x104137802b0b9e 0x208412080b70fa6) (w 0x8b42f6402b8156 0x20dc13e89ff01c6 0x2744450888510d6 0x21e4030802b0bb2)) (q (w 0x9044a78b050fa6 0x4440480b70862 0xd7a015c0ab1042 0xac1c289711696) (w 0x20244e888a100c2 0x253c58288790fa6 0x208400884310482 0x90474e80b70156))) (q (q (w 0x2ac41084310022 0x1864712866c8023 0x227431b80ab1042 0x190470c402b8c82) (w 0x9f605588210022 0x2c1403088610909 0x17444a7845110f2 0x227431b85ff04fa)) (q (w 0x4401588090c82 0x2ca213ec0b70fa6 0x216475488a1053e 0x122412a82ef063a) (w 0x182403082971c22 0x87c43c8b0508a2 0x1041bc8e7b0b96 0x2274015880904fa)))) (q (q (q (w 0x4431b86410c86 0x1f4c442886b0f5e 0x1cec4754011816e 0x1fbc1de80ab1042) (w 0xae05588210022 0xac44e86411b71 0x443f783bd11d6 0x1fba13ec0ab1042)) (q (w 0x2ac410801109fe 0x9f43688302853f 0x14f4166889485df 0x297c3a880a7161a) (w 0x1a9c22885470282 0x228434a8bf50b8a 0x21ac4048b2105de 0x443f78109110a))) (q (q (w 0x190405b80ab1042 0x87c13e802b113a 0x1bb43d3402b853e 0x4241de802b0722) (w 0x2ac41080110fde 0xae1c2835e8023 0x1b4469986110315 0xa6402d86e284fb)) (q (w 0x1824389429f9782 0xc6c05b87d310f2 0x13dc166c01110ba 0xbbe12a80ab1042) (w 0x2284181c3d51865 0x20240b6883702f2 0x4442e886b05de 0x5e2177c0b70fa6))))) (q (q (q (q (w 0x4442e880902da 0x25e445080b70fa6 0x22746e882ef113a 0x9b40bc42ef85de) (w 0x368408487b51012 0x2ac41080b70fa6 0x5e2218c01110ba 0x4442e8809130a)) (q (w 0x2ac41080b70fa6 0x87c5518eda8b9f 0x1ed45988293005e 0xbbc12a831b0bfe) (w 0x2ac41080b70fa6 0x275a2ecc01110ba 0x22741c386411882 0x176440485cf02f2))) (q (q (w 0x1f4c008885d0862 0xbbc0558821016e 0x17661c3835e8863 0x104c4258aa31c75) (w 0x2dc3e980ab1042 0x4442e83d504aa 0x176441b84311142 0x208421888a105a6)) (q (w 0x2e5c2e942d38156 0x1aa422f86170c6e 0x95418d85ff059a 0x22844bc889d0d2a) (w 0x4442e82ef0862 0x36846558e24859b 0xb3440482d30c32 0x10c44508979113a)))) (q (q (q (w 0x3192166c0ab1042 0x5e42e783870e6e 0x2dc3e9801110ba 0x20841228285059a) (w 0x37ba169c6190156 0x119428180a5009a 0x18dc2e9830508be 0xb4c45086d713a2)) (q (w 0x4412286191b5e 0x3b8a169c0ab1042 0x5e442582ef870e 0x25e435488a10d36) (w 0xa14169889d0c82 0x4442e80b70fa6 0xb4e16680ab1042 0x1ed41cf8ea31db5))) (q (q (w 0x217416988091662 0x1f4c05588210022 0x39545514305816e 0xbc4508b8f1096) (w 0x364c3da889d060a 0x208416988090bfe 0x1f4c008885d0156 0x395416042d3816e)) (q (w 0x3a8c1cf802f1142 0x208405b80111546 0xdd410942c18156 0x2a8c1608eab048a) (w 0x4442e80ab1042 0x1722109c0b70fa6 0x25e444e82451956 0xb0616980ab1042)))))) (q (q (q (q (q (w 0x5e2182c38706f5 0xa1416088a105de 0x21740558821059a 0x1edc05b87d30022) (w 0x2dc3e982130fde 0x3b6a109c01110ba 0x1ed45988b8f0b3a 0x4442e80ab1042)) (q (w 0x84c42580b70fa6 0xb3601781788583 0x21744358c6b1141 0x84c42582d30022) (w 0xe1c1e087a685df 0xbbc0bc85c1059a 0xb4c10982c11012 0x2dc3e9801110ba))) (q (q (w 0x37aa008c0ab1042 0x1441b740ab80e6 0x14619a8a3d069a 0x2562025c4990095) (w 0x2de33b8271028a 0x32e20a2c6d10839 0x29cc2a4854f1c5a 0x16240618c1282f3)) (q (w 0x153c64742138b1a 0x178a160cb8519d6 0x2202166c4dd09c2 0x149466642d38a2a) (w 0x445e8872285df 0x10c639985ca883b 0x18242988061090d 0x138629288808933)))) (q (q (q (w 0xb4a2cec4770611 0x1384169c4df09ba 0x1726196844489c3 0x42128c32d04a1) (w 0x7ec00845338a66 0x173e369801083f7 0x4229ac5350021 0x164c00846118daa)) (q (w 0x7e60fc80108b27 0x420fac1f50021 0x1b3c008455b8ab6 0x15662ac80108cdb) (w 0x4227cc4f90021 0x165c00845798af2 0x16462c880108b2f 0x4227dc4fb0021))) (q (q (w 0x140400844fd89fa 0x167e2cf80108a03 0x4229cc5390021 0x80400845958b2a) (w 0x7be0f780108403 0x420f6c1ed0021 0x80c00841e983d2 0x7fe0ff80108407)) (q (w 0x422d5c5ab0021 0x169400845a18b42 0x169e2d380108b4b 0x422d1c5a30021) (w 0x16042bd40118b52 0x15f62c0857c8af7 0x14ea281c5810a05 0x2943a5453b8b02))))) (q (q (q (q (w 0x16a636885d48b03 0x118a006c38b0019 0x6ac6394463872e 0x1b3e1c687928bab) (w 0x12a13ec3f504f9 0xe5c05b404b872e 0x1b4e0238e68816f 0x7210ac2270429)) (q (w 0x65471e401d8c02 0x34602080d08dab 0x2cc30581d30d11 0x137c26e85148daf) (w 0x137e270887289bb 0x1372270c4fb0d15 0x2242376c8810a42 0x1474169471396e6))) (q (q (w 0x137629284dc85a7 0x1c8e27c85590b41 0x6c431386cb0e25 0x168400884b11292) (w 0x1c8c26f80a709f6 0x16b4166462785a6 0x189c44485f7059b 0x185c4ef84b08c4f)) (q (w 0x189c169872308be 0x295426f42d389be 0x200c117827689bf 0x9cc02783130cb6) (w 0x22442bc82cd014e 0x137c44484fb16e6 0x8040ab427785a6 0x9dc26e8872859b)))) (q (q (q (w 0x15642d542779102 0x2cc0d684b109bb 0x189e29982d300ee 0x189e3138967093d) (w 0x1cee27d853303a6 0x1cec34483270c4d 0x1c4a313c4fb0a66 0x6c4344865b0af2)) (q (w 0x200c43984fb0c4e 0x17d430286030bee 0xb4c26f888904ee 0xb4e081827e84ef) (w 0x9dc5b9866d1121 0x6c42b042778dda 0x137e230801512ce 0x189e00885790c15))) (q (q (w 0x1b2a376c4fb092d 0x17cc2d047138af2 0x1a441b485e68be7 0x1b3e367878286d3) (w 0x66602281991cb1 0x169239dc2030ca9 0x13e42d5474b8402 0x28610b80a08f07)) (q (w 0x28ea3c9c27713ed 0x9dc0d347a784ee 0x1ebe13b8af6834f 0x1b8a3dac2771671) (w 0x9dc3a746e384ee 0x1ede13b8b2a8e9f 0x27a37cc2770df1 0x9dc37d409f84ee))))))) (q (q (q (q (q (q (w 0x1bfe13b86fe8df7 0x1d52374c2770dd1 0x9dc383475584ee 0x1b9613b86e48e0f) (w 0x12a236dc2770db5 0x9dc3a844a984ee 0x1f3e13b89168ea3 0x2d5a3e9c2771741)) (q (w 0x9dc5ba47ef84ee 0x202613b8c049007 0x2aa2406c27715d1 0x9dc38e482184ee) (w 0x20de13b8c868e3b 0x31d2379c2770de5 0x9dc5cd484584ee 0x217613b8c909097))) (q (q (w 0x592430c2771a59 0x9dc640416584ee 0x21ce13b8d6890d7 0x32a243cc2771b31) (w 0x9dc0f0488184ee 0x220e13b8e3283c3 0x2a0a442c277155d 0x9dc2d7488984ee)) (q (w 0x223e13b8e368b5f 0x39ba448c2771c41 0x9dc578489584ee 0x227613b8ce29133) (w 0x8a244fc2771971 0x9dc726422984ee 0x228e13b8cd89143 0x38d2453c2771779)))) (q (q (q (w 0x9dc63348ad84ee 0x22c613b8ea8915f 0x231a45ac2771d65 0x9dc75748bb84ee) (w 0x154613b8550917b 0x88245fc2771989 0x9dc5aa422184ee 0x231e13b8a86918b)) (q (w 0x123a466c2771359 0x9dc0f1448f84ee 0x159e13b856683c7 0xaba2f7c2770bdd) (w 0x9dc31942af84ee 0x17ae13b85ea8c67 0x17b20b9c27702e5 0x9dc4be45ed84ee))) (q (q (w 0x215e13b885691a3 0x1dba46cc2771329 0x9dc207476f84ee 0x47613b811c881f) (w 0x14214fc277053d 0x9dc0bc405184ee 0x9de13b8ef082f3 0x304a46ec0b91005)) (q (w 0x15645a348ed84ba 0x23c639f874e91df 0x90400a48fb88ae 0x80c19884449203) (w 0x24262ac8d869207 0x184410181ef0dad 0xef40fd86588daf 0x245e5e88aaa922b))))) (q (q (q (q (w 0x2466081839302ad 0xd7a412c0a31049 0x1cca48dc1030e8a 0x191431a891d8432) (w 0x24c60d88daf13be 0x1a4a49bc6e911b1 0x8ee11d85bb0676 0x380a270c61d09c1)) (q (w 0x140434345bb88de 0x14042cf878e9273 0xee40fd84448b3f 0xc5418e87a6927b) (w 0x746e38703045a 0x4200ec25f00c2 0x13ec24e47a78a02 0x254632089d6929b))) (q (q (w 0x2ca4aac3d10f9d 0x15ca4aec1ef0406 0x25e04b8bad0a52 0x1b1a2b9c14b0891) (w 0x30a2206c40d0af2 0x1974059495f879a 0x1954101800c92c7 0x25ae0d9857c92cb)) (q (w 0x110422180af0ce1 0xc6c70849758722 0x1874196894892f7 0x25f630e89c29293) (w 0x1c4a4bfc3b704f9 0x1112389c60b0846 0x172a1f9c1e707e6 0x13c18480410916)))) (q (q (q (w 0x26062f883ae8917 0x196469a85d50c15 0x239a4c1c385076e 0x2e41f886fb09d2) (w 0x2e445df8cc707a6 0x107c59887e90532 0x13a618d85ff04be 0x2ca4c5c8bd1b45)) (q (w 0x13ac2d0499183f2 0x17f462249938ac6 0x1bb630e86ec932b 0x1af237ec6fd0d25) (w 0x9c1a849a7846a 0x1c1c73940298052 0x5340b6837e9357 0x26be2c080b2935b))) (q (q (w 0x26c630e84fb093d 0x290a4d9c1bd083d 0xe444a98d3f020a 0x19f45e949b5877a) (w 0x21c46638c93117a 0x1fa418f87bb0dd2 0x1f640e6841f15fa 0x1fd24e0c83d05a6)) (q (w 0x270443149c38ab6 0x1fd469f8aa29383 0x27061d688511382 0x293a4e3c83d10c6) (w 0x330409a49cb85a6 0xcf444d811706de 0x3b7c07183b710a2 0xb4c3ec89cb0722)))))) (q (q (q (q (q (w 0x1a7c4e3832d107a 0x36ba4e3c9c70722 0x270441e4245848a 0x297430849c1882a) (w 0x3b7c3fa83b710a2 0x27044318391136a 0x244c3bf49b5938e 0xe1c16985d90216)) (q (w 0x18442cf49b5936a 0x26d669f89b48b3f 0x27060858c370029 0x1a5c10949c78bb2) (w 0x188c4ca42138d56 0x189634b86a90c4a 0xe724e5cd630cb5 0x1f6429b89d980f2))) (q (q (w 0xcd407180ed107a 0x203c43f834b06a2 0x28044eb86050c06 0x16aa4f0c2370c82) (w 0x279627d81f50a72 0x39409c81bf1095 0x103e12b840f0f6e 0x4143bf82491485)) (q (w 0x3bc4b441059a22 0x184449547b78462 0x8dc3208aca9257 0x204467687de93cf) (w 0x27ae3728b2e93d3 0x237409b49f18342 0x18444b248dd826a 0x2594308844092cb)))) (q (q (q (w 0x1fb24b2c38b065a 0xf5402849f39c92 0x27de2b4854a93eb 0x27fe3088201088d) (w 0x1c062b489f70e01 0x572505c0c10b0d 0x208a506c0790a6e 0x1f0c3fb881905ee)) (q (w 0x1a342ed8c06942b 0x287e2b485150bb7 0xbb41b3c3670a2d 0x288612f85ff143e) (w 0x15a429089f71cbd 0x8b438186dc9447 0x311c041422d851e 0x1622147c25506d6))) (q (q (w 0xe443e04a0b9416 0x12c2514c9210f92 0x1d9c3e144d189a2 0x2b0c2a987dd1a4e) (w 0x1484054893b0c6e 0x14845104a2d88be 0x301a510c4c90ad2 0x45c1b3851b01ea)) (q (w 0x14845e88a21142a 0x3d634a84c90ad2 0x28b449d854711a5 0x16e423d80f50152) (w 0x234e49f89b681eb 0x2b0c505863f09b5 0x45c44244db8c72 0x13cc239858b17b6))))) (q (q (q (q (w 0x1f3c3ab87490c9a 0x1be62b486f90dd2 0x45c3e189671a4d 0x1934053828f06e2) (w 0x24fe32583670c42 0xbb41b585e10a35 0x13241b38a1f0bee 0x1d3250ac5210ad2)) (q (w 0x285440b83e5127e 0x154c2a4854f0fba 0x148460384db0a8e 0x13241f283e70ad2) (w 0x11ec07a88230d2a 0x19da07ac8170f1a 0x2b8c442474d864a 0x15a429085891416))) (q (q (w 0x13241f283e707aa 0x285631186a8927f 0xf941f38a218f9e 0x28b634a878d102e) (w 0x1c044118041051d 0x1fdc21d86090c0e 0x27dc0ec87c311a6 0xf1c0de8a2d199e)) (q (w 0x15a41b383d5102a 0x24fc2a785490c96 0x1a5460384c91a3a 0x1e3407a88190a42) (w 0x162c2788a20851f 0x153c2a48569051e 0xf9c1f28d1d127e 0x148434a8c070992)))) (q (q (q (w 0x205c3c680f51032 0x204c68e87dd0772 0x13241ea881507be 0xa3e4ba87da81eb) (w 0x33c2303cc09107d 0x12ba303c607076e 0x15a46b044af8726 0x1fec75187da91a7)) (q (w 0xbbc70b869293ef 0xf9449f85490a9e 0xd9c7238e2b0d66 0x1ace29085690992) (w 0x38544fc493f91a6 0x24fe68e893e93f3 0x287c2eb85e105d9 0xd9c1f283e71682))) (q (q (w 0x24fc28a85d78ad2 0x132429085691416 0x28862a985691ac2 0x45c1a785d70a35) (w 0x1cc43a7434f8ad2 0x1a4c2ed862908e6 0x175c505854f0a92 0xd9c7158695127e)) (q (w 0x15a42908d610992 0x23604687e288e7 0x176e6de824115d9 0x18142a787010df1) (w 0x26e42ed87d509b6 0x2341c987c70f7e 0x2f6c534836b1452 0x391c6b0834f08e6))))))))) (q (q (q (q (q (q (q (q (w 0x181c1f285211c56 0xf9c07a893f1442 0x15a426483d507be 0x1f1c75187be869f) (w 0x11ce3038a2e86d7 0xd3c239876706d5 0x13241ef83d50a42 0x13341a7ca2101ea)) (q (w 0x29a441986f888e7 0xf542b485d7110a 0x13ba266c3e507ce 0x86c55044db942a) (w 0x6240b480b30602 0x20c26d858b037a 0x20e1dc864b0692 0x20a10dc46d0a29))) (q (q (w 0x1a541f283e7014e 0x2d410d8549078e 0x1f241ef87c70f7e 0x1334505854707aa) (w 0xd8c5e38d611a3a 0x1f34264833506aa 0x15a41a784730936 0x287c34940838a42)) (q (w 0x148434a83350106 0x15a46b086b3069e 0xe5c4db40839a3a 0x282c44285888437) (w 0x1c340c280f288e7 0x274401286230eaa 0x145a079c34b069a 0x1046df41198232)))) (q (q (q (w 0x153c2a480f2830b 0x4ac6b08d1d08e6 0xcd41aa8bc70106 0xf541f383e5069e) (w 0xd8c29085690992 0x2a6054881a8107 0x11dc325804100ad 0x13ec34040578152)) (q (w 0x3ce54a87f08153 0x13ec555405780ae 0x1f9c3f884738a72 0x236c176843b0b5a) (w 0x15c5e885ff04be 0x1ada02bc3350106 0x1794473868d0a26 0xbb62ff825f0bd2))) (q (q (w 0x10439189310fd5 0xf542b187e30c22 0x15c17686b90d6e 0x1a34041853501e6) (w 0x15e19a86950d26 0x87c6828ef70fe1 0x274431b83350696 0x78202bc0570fb6)) (q (w 0x1ae432786d5017e 0xf54619890f0836 0x2fe34a87850fca 0x1f8c3f08607029d) (w 0xa542b7871c81e7 0x3cc1ef833d137e 0x1f8c1c982010c22 0x29cc4e884bf017e))))) (q (q (q (q (w 0x1f7409587e50106 0x2b1a02bc69500ae 0xe444fc40bf8a72 0x15bc3a840f38fb6) (w 0x8bc5fa81410a2e 0x190456180f30c0a 0x1f8429487e50106 0x45c4df86070fc6)) (q (w 0x4e2079c0570f7e 0x18418a831d1006 0xf941b942959c22 0x4dc65688810512) (w 0xa2610f836101c6 0x2f44176c61700f5 0xa5224dc4f70a66 0x18409c86d50512))) (q (q (w 0x28943ed849b0fce 0x1f8c30380f30fe2 0x14a43c287e50106 0x15c3df8117137e) (w 0xdcc2f08c3281e7 0x3cc1ea88051832 0x1efc08b85290fca 0x237c3f840f380ae)) (q (w 0xcd428c8e491286 0x1c9413387db043e 0x1f9410580e70dba 0x1e1461188dd01de) (w 0x2bcc52983e707ca 0x45c29480f30fba 0x99e04180570f7e 0x1a5435484bd08b1)))) (q (q (q (w 0x9bc06087e70912 0x97c14587f10272 0x21141338a9500b6 0x87c10587a50e82) (w 0x23740778a530fca 0x308c57983e707ca 0x20c3c281170a52 0x3cc3ee80570f7e)) (q (w 0x82e30885c880af 0x1f7419a80570695 0x15fc2d3405781e6 0x99e2f880f38a02) (w 0x7ec196820b07e6 0x1112137c55b0c22 0x156c0fd83f304ce 0x2ffc0c442678c22))) (q (q (w 0x7ec133860b02d2 0x9bc30882690ab6 0x60427c85a684cf 0x62430888eb1456) (w 0x6062ad81fb0212 0x14cc134c4fb0b55 0xa26370888284df 0x52145c4610029)) (q (w 0x1b8429a82091d0a 0x1abc3d785470aa6 0xc7c18b86e287cb 0x126e27e80b287e7) (w 0x21e225ec1ff0165 0x257c11286e107e6 0x2f4427244cd9196 0x383a17bc07905ee)))))) (q (q (q (q (q (w 0x7b405944db88de 0x22ea277c1ff09cb 0x13f61a88cc7046a 0x250a289c2471215) (w 0x68c4714589847e 0x175e59685168b93 0x1e4a2edc16d0101 0x1cc3c745e19732)) (q (w 0x18a61c782b3016e 0x1b32025c4ad0095 0x144c00a44ad8afa 0xaf4039860e8a27) (w 0x109c21a838f0c32 0x1dec72d877e8d67 0x109c54f46d593a6 0x1c0608086d48df3))) (q (q (w 0x2292386ce831135 0x21fa391ca351cb6 0x1d9e43d873192f2 0x1b54044870d0e46) (w 0x2cc3c5867b14f6 0x954138826d13fe 0x4940a482b3057a 0x12c0a386b30df2)) (q (w 0x14dc1c78427086a 0x29ec01986d48d67 0x9b41bb867b02a6 0x195403982b3057a) (w 0xe3c196821b028a 0x14dc359804b028e 0x1e6c15941458a6a 0x55a0a3c38f085e)))) (q (q (q (w 0x19dc1c784630bba 0x10be08089d28437 0x86c13681010029 0x5160a38271028a) (w 0x1cd20a3c5251871 0x1d3405b421b828a 0x86c36a804a816f 0xddc4fe80b28cf7)) (q (w 0x1b40a98377824a 0x9c413687010cf6 0x2dc10d804b071e 0x108c1c0421b828a) (w 0x341c786290ce2 0xdda006c145016e 0xdde0068271028a 0x251a10dc21b0019))) (q (q (w 0x2dc1c7821b00f2 0xa9c3c7421b86ee 0x2dc0a2838f00e6 0x1a342f2400d801a) (w 0xa9e30c8822828b 0x340ad821b0a69 0x3605b8377071e 0xe3c4ac867702a5)) (q (w 0x86e01c877a816f 0x8fc1bbc3230ecd 0x91c1bb4629801a 0xdde00686290ef6) (w 0x18a6100853502b9 0x396c33dc979112d 0x1ace025800d048e 0x12a36ac2fb0ca5))))) (q (q (q (q (w 0xc8c359889b1872 0x2dc314852b021a 0xddc006838f0072 0x1be672d804a8d67) (w 0x1952380c4d30b55 0x8044ff86110f4e 0x14d467a870d8afe 0xab41c786f90402)) (q (w 0x19ea156c6b1001a 0x3415689d3047e 0x35e2156c6b306ee 0xdde00682a3071e) (w 0x209c1bb88cb10a1 0x3410f823d0646 0xddc191877e86ef 0xab630e86b3055a))) (q (q (w 0x33d400a8671131d 0x19dc1c7853713ba 0xdde0258bd112ae 0x19c41c0c3f90701) (w 0x341c78217131e 0x1be60a387668d67 0xc8c37c867b1135 0x91c01c80b7021a)) (q (w 0x340258377002a 0x363cd82ad0d66 0xe3c13689cb098d 0x12c036877a8097) (w 0x4044d98152816f 0x1574189865b024a 0x21ec02580b70ef6 0x17d42fe85f710aa)))) (q (q (q (w 0x1f9a156c00d071e 0xc9c513812515ca 0x1dec2ae83130cb6 0x3442a838f0096) (w 0xd2c36c89d68647 0x1e8411b8cfb1496 0xc8c359c87b06ef 0x37ac3984323855a)) (q (w 0x9c415d80b710f6 0x1b661c7865b0166 0x4940f6853502ad 0x1b661c783230db2) (w 0x1dec123863b10f5 0x1cc19782bd131e 0xab405b86b28df3 0xaf44c7821a816f))) (q (q (w 0x7b429a815a8437 0x2dc10d865b024a 0xe3c37c86d90646 0x9b411e82b8816f) (w 0x3fe07f888a8437 0x86e1c7821b0ef6 0x1b43bd823d11e5 0xe3c05b88190436)) (q (w 0x40c1c7835e816f 0xab41bb421b9266 0x206405b8285124e 0xcbc6f540b78436) (w 0x141c0ae421b979a 0xae631885d10a16 0xc8e35083cf1729 0xdde4ce84030165))))))) (q (q (q (q (q (q (w 0x12f2285ce751151 0x1b4159815d04e2 0xe3c32d821b13a6 0xcc57c44bd8a6a) (w 0x7fc2c9859702ba 0xce20f831314b6 0x357c01981d50cd9 0x10141c7864b0d9a)) (q (w 0x284412a89d30bca 0x37ac42484051dc6 0xe3c3478691066e 0x296c25e40338156) (w 0x164e1c7899f024a 0x1eac05184cd0979 0x212407480f110d2 0x38c1a5821f0b26))) (q (q (w 0x12f2266cdeb069a 0x2ac1c7853519de 0x1b342b188e2897b 0xacc12a85e50c96) (w 0x133418983c70d1a 0x289c29581d51726 0x38c1a5821f097a 0x2dc156838f069a)) (q (w 0xce15680330156 0xab64e9842f1465 0x38c46a83771091 0x6f40ad815700e6) (w 0xab44b083c70836 0xe3c6bb42ad871e 0xc8c0b888d486ef 0x1cc0594171903a)))) (q (q (q (w 0xc8e1c7815d06ee 0xcec11a8d4d0511 0x38c1a683510d1e 0xc8e10481bd0646) (w 0x8a444b8619098d 0xc4c18f831707b2 0xe3c191841f0836 0x5c442488690f56)) (q (w 0xdde6bb80b28647 0x10bc036815d0b02 0xab4092832313a6 0x226c0b88849071e) (w 0x16042ea8ac8855b 0x54a191c38f133e 0x25842178323053a 0xa761c78b93078e))) (q (q (w 0x2b940598e6d13a5 0xe3c4ce80fd1a2a 0xc8c14e87ec8647 0xc8e006885b053b) (w 0x5640ab807309c9 0xe3c4ce83230a6a 0x56c14e85348647 0x100c05980730b02)) (q (w 0x2674191842f12c2 0x3442d838f133e 0x34156885a853b 0x9b43f68ee308f2) (w 0x3f40a1813f103e 0x4941c78103085e 0xab42734143853a 0x3442d807908ee))))) (q (q (q (q (w 0xc8c156839c8647 0x2122191c00d10b6 0xc8c071814311aa 0xf5c18f82288287) (w 0x75420f8b931c5a 0x21a43d581430a6a 0x50e006885b1136 0x132c4e986190ab9)) (q (w 0x2124189829d0292 0xab429a8171144e 0x225c17b84770a0a 0x216c44d838f0286) (w 0x40c4c24143801a 0x40c732835e8293 0x50e1c78143103e 0x52644d81490cf5))) (q (q (w 0x207c29b89e710ed 0x342c40f41718292 0x276443b42298292 0x5c411486030bee) (w 0x5c60a187ed01fa 0xe3c234806b06ed 0x186468f422981fa 0x9b411f82c90166)) (q (w 0xa74092822913a6 0x5c444b820d1092 0x50c3f68149103e 0x1eac1c7812b1136) (w 0x50e006885b10d2 0x37ac705846900d5 0xe3c2028a1113a6 0x34c03841498286)))) (q (q (q (w 0x5243f680331a92 0x2f444e980ff103e 0x10146f587751422 0x50c006885b071e) (w 0x1ac01987ec80e3 0x3442d842f08d2 0x207c23b85050286 0xe3c3b5406b81fe)) (q (w 0x50c0358dea81a7 0x33c15c406b93a6 0x354c10e82b305aa 0x9b411f80ab1bd6) (w 0x1c40a1838f00d6 0x1c6465881e80d7 0x5b2035c2f700d5 0x37ac39b85df17a2))) (q (q (w 0x123207fc143071e 0x5260a18deb0146 0xcc67d896f0695 0x216c43487ab0256) (w 0x1ac44b8143001a 0x87c732881f02e3 0xe3c00b865b057a 0x263a051c0730146)) (q (w 0x37ac039838f065e 0x28c4e9420d8286 0x5240a18deb041a 0x22406940a381fe) (w 0xcc4e987ed007e 0xa8c21785d9103e 0x216c138826d0556 0x5c2019c143001a)))))) (q (q (q (q (q (w 0x222c40f8089846e 0x225c0a6861d002e 0x2122069c0a300d6 0x3b8c10f8e6500e2) (w 0x3fe1c781430436 0x3fc4e9842f01a5 0x28c0a6861d0066 0x225a051c28b0067)) (q (w 0x207a035c06b0112 0x5b4051806b1116 0xcc00a803b002e 0x2ac3998df08077) (w 0xcc0a1838f0076 0x87c73280708067 0x2ac77188491be2 0x50c1c7803304da))) (q (q (w 0x1f742678d148067 0x1cc0ff815a8077 0xcc73f882680d7 0x100c4d7815280e3) (w 0x2514038806d0202 0x37cc1368271071e 0x1a4434683a680e3 0x2c3a051cb0f0113)) (q (w 0x28c0b081990b6a 0x56429b8819028e 0xd8c4a280170202 0xf1c40b80330256) (w 0x267c409816d04aa 0x1c430d803b00e6 0x5e1c78df304da 0xee2348247007d)))) (q (q (q (w 0x123200bc017153d 0x49408688191872 0x18740198521002e 0x25141368874807f) (w 0xe3c29b89dd093a 0xcbc15d407180e6 0x1c440c8a3504aa 0x208c019838f17a2)) (q (w 0x5c092848d00e6 0x5a01fcdeb007e 0x209c2b48521151a 0x141201fc033007e) (w 0xbdc23b8819028e 0xcc00b810d007e 0x1e429c894c802f 0xa9c0258944807f))) (q (q (w 0x1c1c65940718b72 0x156c0ff80908147 0x3a140ae803b0ab2 0x1c403685350202) (w 0x209a01dc017071e 0x7fc038cdeb12f2 0xec411838f02ba 0x354a048c0170a6a)) (q (w 0x25e441140ab871e 0x2ae05588270076 0x2cc09281ed02ad 0xe3c04880730156) (w 0x1d52048c0170a6a 0x193422982650e56 0x2cfc2f184850c9e 0x11bc2928ccd0ade))))) (q (q (q (q (w 0x135c41385ad0bf2 0x1cc09f88191bd6 0xd8c142805300f2 0x208c40b8033071e) (w 0x4044a282090076 0xc340ad40ab8122 0x5c29a838f00d6 0x1c4411406b8156)) (q (w 0x1afc2bf403b8076 0xcbc26987010b46 0xec50885010a6a 0x25140358125027a) (w 0xe3c048810101fa 0x60c2d54017802e 0x1cc06a815d0e02 0x14dc0ab403b83fe))) (q (q (w 0x40c1be81ab1c12 0x1ef2035c389024a 0x9044528605043e 0x1c61c4810306be) (w 0x364c45287d70efd 0x229427b887e8123 0x24430286090bfe 0x212038c80f00e2)) (q (w 0x2ae053809188ee 0x2eea069c5b7009e 0x187401f40d59b5a 0x3fe2b18010807f) (w 0x111c22081fb0785 0x1a2c317808a8203 0x184430c85010d12 0x18444ae84468117)))) (q (q (q (w 0x184c36087a6827b 0x184432e895d027a 0x52629a82cc8287 0x333438381151965) (w 0x149c2378e9f0a32 0x58612f8a5282b7 0x20ea0b8c2490029 0x245c27b41838cda)) (q (w 0x1a7a0ccc4fb0a66 0x19d20d5c3871382 0x198c1af81031226 0x38c0c641ed870e) (w 0x7fe336818a831b 0x3322106c23f1b7d 0x86e63686d30672 0x18642e5889313a9))) (q (q (w 0x992138c6370453 0x179c392828b85f6 0x179a14ec6dd0bc6 0x1062145c5e30516) (w 0x9ca151c2fd05e6 0xa8c32942738cda 0xaae2fa881a854f 0x232a156c6d119f1)) (q (w 0x25742d342b39a0e 0x138215cc6d10b52 0x80413742bd8c22 0x7be0f7860a8593) (w 0x11020d4c1a90881 0x7be308844303de 0x1112166c6091719 0x17fc47e42d58c16)))))))) (q (q (q (q (q (q (q (w 0x1bac4b1868285ef 0x1b440b5832d13fa 0xc361a086c882d7 0xc8e00d8025052d) (w 0xdde34b86990e9d 0xbba1cec14d0811 0x6cc25644098ac6 0xee413341b38d9a)) (q (w 0x10be08486a484cf 0xace34d88f50565 0xdc440180eb081d 0x4dc19e8bb5164a) (w 0x18fc3aa41378272 0x2bca207c6390d4e 0x22c20a9c153021a 0x13ec34344798186))) (q (q (w 0x127627d8010891b 0x115c013801f0275 0x27142b681a4803f 0x105c02840278226) (w 0x115e1e9836e834b 0x168a256c3d10d39 0x279225ec5ab0d7e 0x14ec28844c78cda)) (q (w 0x126a266c4510997 0x25742d285ab0af2 0x133e60e87b48937 0x303c1b3c36706e1) (w 0x135e2a98a1889a7 0x138629c820102b9 0x9a272c71d137d 0xd72013c1c707ce)))) (q (q (q (w 0xffc2be43e78722 0x207a282c6c30d8a 0x95452940f581ea 0xe940cd86de8a77) (w 0x129c16286a30e42 0x3d4408419b866e 0x151411a86de81eb 0x1aec5b7834b01ba)) (q (w 0xcd44df83a71d96 0x158c2d340dd8d42 0xe960198806858b 0x246103827b0121) (w 0x3260ab80c902b1 0xd2a0acc1e91321 0x1af4347855d846a 0x1a0a2b6c8cd0d52))) (q (q (w 0x13c0a681b90ce2 0x1bc439441b9867e 0x359219fc28b00c6 0xdac3e1457d85fa) (w 0x16062be841886d7 0x16b430186410b79 0x14640d082ee8b27 0x3a2c1458729013e)) (q (w 0xbee23785e305f6 0x25e464e8cc71355 0x77437d45978c82 0x14f42c545d58392) (w 0x1dcc3f786528bbf 0x112c22985968bf3 0x14fc2c345978b26 0x304413245438a86))))) (q (q (q (q (w 0x1a5c38342118422 0x84434945438a86 0x11fc6b385e508aa 0x165c2f1847d0a86) (w 0x3a2c2c9844b08a6 0x84629586030b5a 0x1b8a22ac5df0b19 0x1d5422a81c903ba)) (q (w 0x844393872b198e 0x11f4229844b1d16 0x164c2d685970bc6 0x9920eec6030a56) (w 0x19045008899044e 0x77439285d508aa 0x179423e847f1ace 0x14ac74585970bc6))) (q (q (w 0x114c22585ad0c06 0x16b42c041dd8b26 0x77630181dd062e 0x84640380330fa1) (w 0x14d46828679103d 0x201c10887d1106a 0xdd4182881e8423 0x192c2f282551b0a)) (q (w 0x180c33685ad0d8a 0x226a182c3c703ba 0x844403830512f2 0x8460ee8a310836) (w 0xc7c17d822712a1 0x28d42928603083e 0x8462d682111462 0x17424380c10271)))) (q (q (q (w 0x112c478845880bb 0xc1602b87ec85f7 0x110c22483ff0ce1 0xff4192844088a7) (w 0xc961cb84530cee 0x151c2a98d270fb9 0x115673c881088a7 0x104223ec5b311d9)) (q (w 0x15c435d441182da 0x150e294881e88ff 0x22642c0c54f1d9d 0x164e64a85878fd2) (w 0x6f43e185350979 0x185420d8a370a02 0x180c40c44bd878e 0x13bc00845979046))) (q (q (w 0x190c29e889e8bab 0x243c539841b16ee 0xf5434a89d114ce 0x107c1e9889e8bbf) (w 0x7042ab46158836 0x1f7426388268c37 0x1f3c44f81d1121e 0x185445687c30c36)) (q (w 0x164c38386e50ec2 0x1fa4663878d102e 0x24ea263c547102a 0x18dc32088231252) (w 0x1fda30dc53f0d52 0x20ec0ac84e912fa 0x13ec33684bd0b56 0x205c40f85930a66)))))) (q (q (q (q (q (w 0x204c41388150f1a 0x22d435488c30d1e 0x131c2aa86430fba 0x205c2c985470c36) (w 0x1fda25ec8150f1a 0x1f0c5e884e9007e 0x185433688ad0916 0x190c34c88230e0e)) (q (w 0x1aac41386370c82 0x1fa425e8a730d5e 0x1e3440b881f0b26 0x2c3a245c815198e) (w 0x11bc292868d154e 0x131e06085b0897b 0x3a7c32187cf0c2a 0x11bc25e86ab0d52))) (q (q (w 0x209c336883b0bfa 0x1fa41e383d507a6 0x122c40c8525198e 0x205c40a881f0b26) (w 0x19f43aa45b18f1a 0x22543748c93117a 0x186e20c831f198e 0x209a318c19718a5)) (q (w 0x18c430d83750f62 0x16c4598841b0fee 0x122c40c85250fd2 0x1e3440a881f0b26) (w 0x317a245c363102e 0xbc401145b18ad6 0x1ce42d883eb0132 0x1abc2a787550dee)))) (q (q (q (w 0x111a011cc9d198e 0x18c61cb82010b9e 0x189e2e784fb0c4d 0x23a31cc21f1371) (w 0x294066808f931e 0x1a240be850310ea 0x64261808682fb 0xba200cc2e305ca)) (q (w 0x1cb400584a10de6 0x262c41b40878df6 0x30c2172c8d90d32 0x8ac3718989010e) (w 0x107c0e48c83144e 0x62043c0430636 0xbd411582930c12 0x320c20c8a2705f2))) (q (q (w 0x21a00cc31b187e 0x6611580191196 0x2a0414880470f25 0x1064503822b0032) (w 0xc6c20f81c91906 0xb9666382e4810f 0x95412f85f50b6d 0xbd6268899685d3)) (q (w 0x97c2fa825500cd 0x21dc1bf824a80cf 0x97c30482550bea 0x19a125c605112e) (w 0xa3448740678556 0x181403382e9114a 0x20c308826e851b 0x15641bf84b08557))))) (q (q (q (q (w 0xa3442f86d70556 0xba4452808309f6 0x181412580671b36 0x19e12f82550bea) (w 0x92e2438cd50901 0x1a6c4618c9509c9 0x29ca146c3df067a 0x2042146c28d0a9e)) (q (w 0x13ec2ea42ab802e 0xc1e1838b5085d3 0xdfe1ad85c706b9 0x11f62f4847d0bc5) (w 0x1f0a243c53d0ea1 0x22ac37644c383da 0x134628e88f717a2 0x1344272c45f11ed))) (q (q (w 0x134660689790faa 0x18dc2728a7511ed 0x1f52272c6950d52 0x134427287c11b4e) (w 0x9bc47b44d1981a 0x140e75384b089cb 0x18dc4bc82290fa9 0x33343e645b793a2)) (q (w 0x1f4423b85650bab 0x224445a853d1cf6 0x1f2c2db87c117c6 0x18dc34a86ab0f02) (w 0x25e43ea89d10c86 0x70445144d189a2 0x344c3f4841b0c36 0x1f2c26887c507aa)))) (q (q (q (w 0x30ca268c6950f02 0xf5e34a8d4d07ae 0x5e446c8889083d 0x1f2c0bcc3d70d2a) (w 0x2652268c4d10f02 0x16b436285658c96 0x11bc4c345b787f6 0x13ec05386d68bc7)) (q (w 0x19ee69481de8ca7 0x23da268c4d10f91 0x22ac2fd87d50332 0x154c21787be8cfb) (w 0xef452d87be885f 0x174431b8c5c8d3b 0x1a946ac8241085e 0x123c3e6869d08be))) (q (q (w 0x1f543c087cb0fa2 0x19f417b868d0bf6 0x19f629982ec885f 0x19f434ecd5b0f99) (w 0x1f542f4846d085e 0x97c2ff82850bf6 0x12fc448836a885f 0x1a341e886ab0d52)) (q (w 0x17fc0b982f71172 0x1f241a487810f96 0xa141b1842f073e 0x19f61868704885f) (w 0xbdc19185b50e09 0x17fc0b0834d01ae 0x1a720b0c33504be 0x17a41a5821f129e))))))) (q (q (q (q (w 0x1f0c19a825f0bfe 0x17ec3ea442f885e 0x14a444b442f885e 0x371c5c88c268d3b) (w 0x17ec74a88e68d3f 0x1a9e217825f0bfe 0x2f5200ec5ff0039 0x1b7437480550646)) (q (w 0x7423887430e92 0x11434f82f10226 0x23da00ec5ff04be 0x11b400e851d05da) (w 0xbdc2f488b90b6a 0xa146ae88e71c8a 0x10bc353825f0bfe 0x17fc08b88e6803b))) (q (q (w 0x76217801d04be 0x1aac64184bf0f9d 0x39141e886a9192a 0x97c473819f008a) (w 0x15617b85b30d1a 0x2e02176c5ff1172 0xef421c84af043e 0x5843f88823085f)) (q (w 0x4ac176885f14b6 0x1142fd8e45003a 0xbdc346825f11ce 0x5862ff88b9078e) (w 0xe4c6888ee50029 0x206422f84528873 0x18dc21c881f091e 0x296c35586a9011a)))) (q (q (w 0x239c0228e45003a 0xbdc34685ff04be 0x87c01e443982c2 0x114e247881e807b) (w 0x114e2298e7b1031 0x114a257ce7b13e5 0x23431b84af077a 0x391421c8a5b0d52)) (w 0x17fc47380450bd2 0x58417b868d04be 0x58617b869111c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1153061704890245222),(6,106115154387097),(7,9445795941159391469737),(8,9445732883617782431840),(9,1148524020402397338),(10,1327236),(11,6752319071829623316532),(12,436884901539946505),(14,684607623412506665),(15,97926238358055094761816089),(16,163418362088262686699541340166),(17,20937531674036586578066784264296808476),(19,572010482681241625),(20,4630945797),(21,869295345544495252),(23,140200014946461),(25,100616656592982),(27,125357748953229),(29,5192831711502730727315548369199200),(30,743151115872550929),(31,905332388095271008),(32,15638241382),(37,8560320675132556468377),(38,1144045712696524903),(39,17114718310),(40,2435262985793991778310),(42,272378244514559804922728472617),(43,702631366697082908),(46,31435318265738588806365201),(49,5354813653491273922465216791248900),(50,9740205143287027277828),(51,57728051781671),(52,7969822190145161535621),(53,824258248886706329),(56,76773541869103832089215041),(61,70126147119322284827148440),(62,900803498022609028),(63,900812294115631236),(64,130857454321766),(65,69825498636343),(66,130855172620390),(67,4649016391476346994729),(68,54429986807834),(69,5152299074203235237216973235216480),(70,864744459064385564),(71,4705974644994263388395753490677863),(72,130854165962854),(75,7099081074480936255838558519197713),(79,1823983139865886726),(80,783718705347731559),(81,311992929976338370547667189790),(83,15638012006),(84,9445804952208547586144),(85,130857521430630),(87,103366643687583),(88,11878801470),(89,11678236816),(91,7379521881134630494280),(94,10805059625),(95,60755311598650549368684640),(99,846776789799190556),(100,534850550051423518200377278596),(104,77077728895065830550995046),(105,17114120294),(106,6789226068577572364336),(109,128108473950310),(110,2576106199980947193263770852098054),(111,8449473580253670703168),(121,77380624392205601189535840),(122,819754096751550516),(127,9445705857618749947999),(128,633883637795511625313502494816),(130,628942758081436107518057357438),(140,423386749323370515),(142,172880558153629027388860613832133929508888),(143,84023517550922875531362322),(144,10256777044239291973655),(145,10256777044239291965458),(147,10604445847),(148,12215107735),(155,1070555559890055266666592121752667925910716422),(158,7121298997547969658976),(160,468429892825489444),(161,77077839516983477786771552),(162,554003234286264358),(163,56630687899670),(164,7121271958906030162016),(165,109961968525449),(166,15637749862),(167,9445602263834016809120),(168,6778331172),(169,455610297135174820400791478325),(172,95668317429856),(173,20937491124075077819245240001363460121),(175,824258248618221716),(176,33249260505579033134030889),(178,1003636990740810627375020448828161969449205766),(181,77077728908576628560568423),(182,100616656707686),(184,125906229436578),(185,36288246276151),(188,572010483419717638),(190,42540123653067608339101475412367958113),(191,3959857178),(192,7121289991448561950816),(193,140200484061280),(194,15369273446),(197,9445881488110492541084),(198,1031443075413286933),(200,549474892626935839),(204,125907571744864),(205,2170381253509525752884017812783108),(210,19949674348098083476480006),(211,31133492715769044853112836),(212,77378373754336014710923415),(213,100617462030488),(215,869297544702009501),(216,16040943718),(217,1148548759615135841),(219,15302344796),(220,1153061708178464870),(225,1153052362195927216),(233,16040452198),(238,463926293466521665),(239,57430913249740347497693287),(240,237698391407338813264566026246),(241,240186966424658276016449552390),(244,88521357631584),(245,106114751668377),(246,12282405033),(247,869299194305118304),(250,88521223381088),(252,88521223315552),(253,106113677893728),(255,9408695264887715364960),(256,106113677860960),(257,106113677795424),(259,100616522457190),(261,7121298999746523037792),(262,127558718136483),(263,869299193969369241),(264,3800484182883068985376),(265,16118755648479384767643574040193662982),(266,3726508045507269828643),(269,163424407639797053169464451076),(272,262470491963644306756775067654),(276,15839568041),(278,7971244485712583221896862419271686),(281,6778429481),(285,982961267451935292378220634118),(290,1058473471150301353),(293,802216581217981573987859767366),(294,125356406538405),(296,9445602263834016686233),(297,869298094726373530),(304,15369576575),(306,10846928735012546469922),(307,9371815286989087023200),(308,9445723876418057928800),(311,1153042464376094816),(312,15369314413),(313,9408776336827094974560),(314,109962437927015),(315,1783483733065171010),(316,1071984266945257574),(317,1071967224515027046),(318,140200686092475),(319,99517144965268),(320,584378729834503880285938278503),(321,1062975419899781222),(323,292768064330965033),(324,1338799979950018800216235059494916),(325,727940178971584252433408524322),(326,4685909880173924638748),(327,5192774760820905035055854571028508),(330,130683051886368373828956212501438299029510),(334,141574580437405604305259580156853203550212),(335,141568431885727010705488292658911910182918),(336,100617462030484),(337,7449616431),(339,1648386740300103745),(340,3984965150914137309189),(341,6641589058989466239028),(342,140203504705719),(343,2435262984144589889542),(344,1058471817855279154),(345,125907235201077),(348,9408839397669386854496),(350,8707768532430694457440),(352,8032096675654088038385333802631174),(353,869295343665283174),(354,9445723872017259429983),(356,9445723868171183792224),(358,328785315336847385),(361,12148088985),(362,9445602264933595349150),(363,125906229436456),(364,35738289135666),(370,123314012566315788698779654),(371,32039855021072293331976208),(372,77379443782593026330927200),(374,4058747620308396990505),(375,56631157776457),(378,8744810659159710703764),(379,495452590436704297),(381,3911160153072286081028),(385,572013232198787127),(386,85770430242844),(387,8633981548987755470900),(388,140203102093414),(389,7969822202239789465736),(390,30239120072723),(400,35736879603729),(401,468396903785209861),(402,9445881489759759835289),(409,106115020169369),(415,1159778962943591811177549497094107076082466820),(419,120894722026998438381764626),(423,572010484828921908),(426,8523374642),(427,8187682853),(434,70124449807177977076711526),(435,28413003779748564375486486),(436,3837386676579804274711),(437,6789086398157802405912),(442,1148517971879534617),(443,217711557312578),(444,129757741351014),(447,864794494897659968),(448,7121271975399778410649),(462,140201155698790),(466,100615582302248),(468,14647012061240264728582),(470,4362559543),(473,1941563),(491,69823418081327),(498,567022783390098398910527619076),(499,869298094323605652),(500,630813),(502,2555823798236346395029036312240144),(504,38085258972452033805811718),(505,1783461189855199238),(512,53330676260889),(516,122602459422793),(518,1153061704621613152),(519,15053092658833045274690),(520,69218382699329952165331046),(521,69822948237350),(526,125907571105888),(535,477902285819016984940834529318),(536,1062977070777540770),(541,38387195193896963911598121),(542,1044943977483362406),(554,6715425547392951681049),(555,292764215704543254),(556,1459221259950268420),(557,57181383393316),(558,15369609417),(561,7969862727489610219665),(563,140200686051430),(568,179226167279687),(569,1031434828875243616),(570,6577152055),(571,1638599),(572,29017208385591553942601734),(574,1226682560499601457882515749519248162675621894),(575,572024228724326431),(579,32040076422542922355327004),(581,105565196312628),(582,9445804952206467006560),(583,2089328376143321511229624991162374),(585,121503283060772),(586,477899867524660401515835531397),(588,360328107062009881),(589,633902377252655413823825887328),(590,9445732883617312669792),(596,1824016129241743426),(597,6936804533563036999813),(598,499935296457424943),(600,1917132),(606,4538362960727824130103),(608,59380540940341),(609,824251650742321176),(611,3837319124235667644433),(612,69825498636350),(613,8117468220120018092129),(614,8117468195930493427781),(615,14622846728855224093293410681727688724),(616,105563317854232),(617,28413003779744165188018198),(619,436897547735506969),(620,7121285486199331594393),(621,55617339958258088631001161),(622,9445705857621770371168),(623,1044945627690377318),(624,60755643707594021924831328),(625,106115490029721),(626,9445723845628443492441),(627,108863933456486),(628,311992022949801648114515648518),(631,95668317397088),(633,1513254010118275088),(634,1513262256791060496),(635,125907571744870),(636,14027432032),(637,14027399264),(638,222852179097150054639113224198),(639,106115020128413),(640,14026940512),(641,15705374949),(642,1153061708312879201),(645,14623272696601147028767161335404470278),(649,129757741392034),(655,463924094242054217),(657,855784546662424678),(662,3578997135614385790996),(665,14564270176),(666,14563876960),(668,119310501748832),(669,91812912341014),(673,98962019614745),(677,436900846807425041),(680,144295842350413742908637047449478901055492),(684,14832738400),(685,14832345184),(686,3557179397),(688,1071984266005733478),(690,1076416942367760457),(691,262472607214889259380116684806),(694,32644576203305541274058758),(697,633885753526385422555801624713),(698,129208187142246),(699,12913288357382577635358),(700,140202699120736),(701,17047478369),(702,468430992672546863),(703,17047478430),(704,794701),(707,3579073710554362601478),(708,125907571646627),(711,3246874671996763054100),(712,122610379268192),(713,436885452101181446),(714,122610110439520),(715,1026930678283706420),(716,60452046828804900686888982),(717,58337422993857403861794903),(718,140203102109798),(719,65591937322412338755010656),(720,9445732885817342951520),(721,8191345279406278180960),(722,9445732885817342558304),(723,9445732885816805687392),(724,140202632290479),(725,9445723876418527690848),(727,30529029805961730265759748),(728,436897548205547551),(731,633902376256382561173562384457),(733,257522661258232988006093234193),(736,140199075274854),(737,8117540229332121067556),(739,105564190449728),(740,3579064701703625629725),(743,141304358510688),(746,60451899254852311010959384),(747,9445881488103780835350),(748,824258248953856148),(749,1071984266945306726),(750,824254399589310608),(751,571993440922296326),(752,20937125941655522712030134606579761158),(753,495452590638293065),(757,224304801734709),(758,17281748978008222735762472295781793796),(759,3984793987736796372998),(760,106115691405456),(761,633891799004123791236437123168),(764,980482062716517995919611920390),(765,495452590638030889),(771,851279839670779932),(773,12953460894),(774,131403519107230),(775,855784545856987280),(776,17248559200),(777,140200686117008),(778,27203635143701673508339718),(781,237704437217172632211934085126),(783,3556974597),(786,58830785011785),(787,77076990899202092266946656),(788,7121271958905895845984),(792,77076142299425759340732512),(793,4685909880173521739782),(796,6899897518665293332504),(797,6913040437),(808,1648378493627318318),(809,905329638778912864),(810,106115691372688),(812,9445602263833748349088),(813,11879653534),(815,7248191529),(817,12148088997),(820,2324505951910792298504),(821,8818575088861592231974),(822,17249067104),(823,3246811620502199779345),(824,106114751733918),(826,12148031637),(827,106114550341785),(828,118759403888793),(829,470474041341872926701439352935),(830,1338775218731381430860732013002756),(834,106115020169373),(846,125351037181977),(850,125906699329684),(858,38387195198408261328429094),(862,14647012061239056580612),(871,1153027620096893081),(874,1648386740300103719),(877,1751958535203815490),(880,14647012050793696116740),(881,1783450743219552262),(882,1806001730732261442),(883,2150187987981889525463080228667396),(884,1841997538375368710),(885,9445602264932320272537),(887,3252489),(890,9445602263833815474336),(893,1765436344710070278),(894,123314935083683803256209442),(895,1805968741356404742),(897,468404600568045576),(898,163418362088262686699541282820),(899,1769972933713297474),(900,3252501),(901,1153061704890040464),(902,5152266887761955594441840479379552),(904,3252503),(905,77380661366776685923803232),(906,3350807),(907,3219739),(908,5719941592802364574673127533150226),(910,20272937941218944191049868701333684247),(911,869299193969320086),(915,3252519),(918,3219755),(919,77378373745328265700442265),(921,13221798050),(924,3350847),(925,869299743725199456),(927,3252549),(930,15369412773),(931,2760999),(933,77379443800615672452685920),(935,1783483732595408962),(936,32040076413534073833144348),(937,3247018783885699997704),(938,1837526928123854914),(941,29139809837081),(942,70124486763715967778242662),(945,35736879603737),(948,572004985391734809),(950,1058450378654703779),(951,257520544789345295032733892632),(954,855784545856987238),(957,109962035494984),(958,92369849450536),(959,139648849444990),(961,9445723876418326364256),(963,89070911914012),(969,311979932621640291905047756806),(971,869298094726135952),(975,65288783422205408773849233),(977,129757741654118),(978,123615100264523036400721926),(980,125355198283876),(982,1071965574308085862),(987,247727119315181573),(988,55617339679014018328371236),(990,6789226035035890851876),(999,262470491963644309505084358662),(1001,14462819345579271913478),(1003,1031424932129742981),(1012,4362526767),(1013,128656551936028),(1015,14610393299268996825094),(1017,127558718529717),(1026,396364600662482969),(1028,255037713424214246811702206489),(1030,215421515808933400127878594564),(1040,311980235037580650697946431494),(1042,534850550051491080441796223129),(1048,869299193969549478),(1058,1338770269389075937576639440928772),(1059,56631627382837),(1061,163424709428498568361369796612),(1063,8523726910),(1067,314463368781781092510665482246),(1068,140203101831270),(1070,1783492529762345026),(1072,970583378695953333385852747782),(1075,1012654901366972714194714017796),(1077,262473817026188621641226010630),(1079,125901397082149),(1081,1783492529426800706),(1086,1031434826929086567),(1089,14610114065644726231046),(1091,1026932878649893001),(1092,15089873537195483340806),(1093,824258248953725061),(1094,1648386740300103743),(1095,38385830035745321546653702),(1096,22972025835654951278452742),(1097,15772459177),(1102,262472608100382516163746652166),(1103,27203635143701673105670150),(1104,29015916919841163728584713),(1107,14610114065644726198278),(1109,10201342041),(1110,14462540113055049785350),(1111,2576128490155725788161253572739078),(1113,436896997308817433),(1114,572009935274524700),(1115,54429986775078),(1116,4058752127206357917737),(1117,262470491963644302907209203716),(1118,224307687669826),(1119,3578965623612878561286),(1120,15089733908562725355524),(1121,884795),(1122,32039854998554296940249104),(1123,29016544167688114276597769),(1124,3691421716),(1125,3959857188),(1127,77379960349964539975245969),(1128,2109608302914132157939473117839384),(1129,69826371133527),(1130,3959857172),(1131,53330676531225),(1132,224308560142402),(1133,463904850171019305),(1136,3557179433),(1138,1941725),(1139,4058752127205888016406),(1140,842272647127736468),(1141,103366241058973),(1143,1053963821054165046),(1145,101167217803417),(1146,1941626),(1147,13423018073),(1148,4685936913316762279977),(1149,32039854976034099578814468),(1151,35737349365785),(1152,125906229436548),(1153,9445602264933595226208),(1154,129757741818020),(1155,1787965339506778118),(1156,1144042963044647008),(1158,129757741351061),(1159,69823350890544),(1160,127558718529700),(1162,9445602261084834865248),(1164,7969862734087149789334),(1165,125906430894233),(1166,13221847205),(1167,9445804950007913652393),(1168,833265447134036008),(1169,7416419879478747119752),(1170,6198831172425498492968),(1171,1049448671051579432),(1173,8781713156154108223584),(1174,990910678432129177),(1175,8412440461270913384512),(1176,129208187396198),(1178,105563988983872),(1179,36875816463859355668840454),(1180,9445804952204789031008),(1182,77378373754335464418156640),(1184,127558718398628),(1185,125907571646628),(1188,9445728375619639058601),(1189,6980149316),(1191,15369576612),(1192,6913040420),(1193,846777897163497635),(1194,17614096549201299612075528564729053190),(1197,828762948092846230),(1198,106114550341728),(1202,869298094457823328),(1203,15705120965),(1204,30240126828564),(1205,14966546529),(1206,125355600338984),(1208,1148524020201087126),(1209,753723),(1210,77378373754336014912364713),(1211,999525),(1212,1040485),(1213,328798509677707289),(1214,9445881498006969508009),(1215,140200686084277),(1216,869298094726267024),(1217,1153027620029784245),(1218,1031424932129874068),(1219,60480052568134),(1220,29139474128901),(1222,869297544769233046),(1223,8560118009301034098824),(1225,9445723876411010965585),(1226,495452590436966473),(1227,1031445275444060308),(1228,7416311779893550694536),(1229,827484),(1232,572024229395619902),(1233,1067479019459887158),(1234,842274297670262934),(1235,14647012061240331747334),(1236,9371810715761507786807),(1237,38085258972476226149040174),(1238,129204898570342),(1240,7969898771131109802080),(1241,10805059632),(1242,139650124816510),(1243,7121298999747529744544),(1244,6899897525270080618520),(1245,753715),(1246,14647012061240600272902),(1247,69822948237334),(1249,1144035809843478556),(1251,824258248953856152),(1252,3837319124235667931153),(1254,10846928735012479344649),(1255,1026919682362122292),(1256,1040492),(1258,15705350341),(1259,59380540940324),(1261,85768417255452),(1263,129208187396292),(1264,1143983581363085341),(1265,11073396786),(1267,6778593333),(1268,7121271974842505527324),(1269,262472306053458114634186244126),(1270,436887651258654745),(1271,127558718136453),(1272,262472306053458114634186244119),(1274,4685770268035451887622),(1275,6789217063020538429468),(1277,1031423831812808852),(1278,9445602264932320223377),(1279,7121298997547969486944),(1280,59380608049188),(1281,3691397127),(1282,1143983578275848215),(1283,3959857193),(1284,486445941139406884),(1286,7416419872882147139732),(1287,468400752277266437),(1289,9445795925764081000593),(1291,3246955742287815188500),(1293,125355600306229),(1294,35738288889881),(1297,38387232132428803246161937),(1298,1031430430157873321),(1299,53330676416541),(1300,833265441161150488),(1301,14966800539),(1303,103366442524825),(1304,4362412064),(1306,463926292795432998),(1307,391847256133091353),(1308,463904850170945558),(1310,3691421732),(1312,59379802349604),(1314,855785096552505513),(1316,76771438521382533326905352),(1318,139646433173529),(1320,3984965149814424313933),(1321,30240126844950),(1322,1876169),(1323,9445800448059164459184),(1325,8188076061),(1326,6510043165),(1329,83019034189894),(1330,105014568083506),(1331,8523595838),(1333,6174449684),(1335,16040419490),(1336,9445602264933326987424),(1337,1040476),(1339,6174449705),(1341,62870636635070971071570060),(1344,3691421737),(1346,125355600289829),(1348,7121294495598011400220),(1351,77378373745326614822183049),(1353,1062975419295539364),(1354,55529028624425),(1355,77378373745322217379725465),(1361,102816485245085),(1365,1031443075883933894),(1370,1153052360450637933),(1371,2576128491667288936085706539925510),(1374,1941733),(1381,486444289992597540),(1387,486445941139087396),(1388,1076417492459208742),(1390,391843407506751513),(1393,423386749323370521),(1395,9408708773487305949344),(1402,55617303037778584380014728),(1405,1148521271623344298),(1406,35737819144217),(1409,109961364119641),(1411,1144024266716463193),(1412,900819991233503286),(1415,463924643527991334),(1417,53330676359193),(1423,12215083159),(1426,32439284391977),(1427,4685936917165052977193),(1432,4362584105),(1435,56628808589347),(1437,3579064689608527872017),(1438,2576128492272046993798200480104454),(1443,128656552149046),(1446,3732416507834016463859367297622024),(1447,486445941139456041),(1448,128656552132660),(1449,572010484829003835),(1452,3557105684),(1454,48380189507591),(1455,128656552230976),(1456,6980149284),(1459,69822948040727),(1460,1053968221651796116),(1461,3837377670479926861830),(1462,128656552034344),(1464,8187830322),(1468,4685869343927108313108),(1470,35738087710761),(1471,35738087579673),(1473,3837233542096906035205),(1475,869298094457921684),(1476,48380659310599),(1477,100063745957947),(1479,69823350923305),(1480,468400752277372933),(1481,53330676531229),(1484,396351403905458196),(1486,869298094457921700),(1491,9445602264933595349041),(1493,1076452127142633570),(1494,3246811620502199762961),(1496,468396903650959368),(1497,1148524020133961894),(1498,32439284260889),(1499,727940178934492593807220350984),(1500,468400752277348360),(1501,855785096552423587),(1503,468404601037856803),(1504,8052374124127189899089050991738886),(1505,3246955737339543060497),(1506,8449437544858776797320),(1507,12214222855),(1509,1157550457016320096),(1511,35736879570961),(1512,1630311),(1513,628911625031406149845175746576),(1516,463906499706937385),(1522,2109588495269298967992738181750792),(1523,8449437547608025669768),(1525,104465954168871),(1526,33551602663466231138893873),(1527,499956736397221924),(1528,69825230233662),(1529,67076786413587),(1530,58830852235305),(1531,131400163344478),(1532,7099155351487940967603626408411166),(1534,7379512870086816366620),(1536,122601452789830),(1537,57181383442473),(1539,572024230268117079),(1546,1058448727910678691),(1549,29140413816857),(1550,3246811622151735681029),(1554,15704875175),(1557,53330676473887),(1559,102266796204086),(1561,572013232198787134),(1563,824258248953847960),(1564,463919145969852438),(1565,463918595274367001),(1566,106115154485405),(1568,101167217672229),(1575,572013781484757033),(1576,3837386664484639416328),(1579,103366240927781),(1580,1810554),(1585,436900846807261209),(1590,3556974611),(1591,1062975419630133268),(1596,14647012061240264695814),(1597,110621361574202984026677284),(1598,3557105699),(1601,53330676359185),(1602,9445804950007443751057),(1604,396345906414428165),(1609,745501),(1610,794715),(1611,118757188673605),(1612,855787295844008087),(1617,884787),(1619,119988322720108007177494534),(1621,1941631),(1624,1144016568390000669),(1626,3800452665933491150870),(1627,396364598179258390),(1629,3800425643785031442457),(1630,391847256133115929),(1631,125356809191464),(1633,1144044612849598590),(1635,107),(1637,553990587083579417),(1638,463922444571959369),(1643,77378373745322217379700889),(1645,990910678767476869),(1646,8560158544446459527332),(1647,7379517376985113370756),(1648,827451),(1650,3557007379),(1651,7379553414028603498597),(1659,6174449700),(1661,6778429460),(1662,55528894210073),(1663,827445),(1664,53329870954521),(1665,6778789917),(1666,6778445877),(1669,6980149301),(1670,876645),(1671,819747494782476325),(1672,1031427681110368419),(1678,8523620381),(1680,534850550051423522048869318800),(1683,990902432094724249),(1684,10403119255),(1685,846777347407552660),(1689,17114341551),(1691,941305654743367768),(1692,680091924392255496),(1693,77380034159485221967626304),(1696,125907571744937),(1697,815244452360814616),(1698,9445777915215808602288),(1701,572024229798068271),(1702,572024229798092847),(1703,119988322805680797674160132),(1704,127558718095469),(1710,30239120105491),(1711,1153061708312830135),(1717,680100174488068169),(1718,1810491),(1721,59380540940329),(1723,842274297670394025),(1725,574464631308560197744541761668),(1726,70125077104573321095487640),(1731,139653681873022),(1735,69825498628125),(1737,6980149289),(1741,125357748199465),(1742,32439150026777),(1746,6778789965),(1747,6913040425),(1749,7248551965),(1751,129208187396260),(1754,1031430429688012966),(1757,1810559),(1758,1031427680908845189),(1759,15571132580),(1760,3579064689608527888401),(1763,3800358068347996520473),(1765,1031427680908894356),(1766,1148520721598955670),(1767,31435502800738821360656454),(1768,827433),(1769,69823350890537),(1770,869295345544437913),(1779,905319193217540233),(1780,495233748711197223085636001940),(1784,6789226070776797757576),(1789,54406347819577128927174708),(1798,314473646127153998485709750338),(1800,328789163828871193),(1801,900812295524974729),(1809,53330676359197),(1813,69825498644547),(1816,864780199165861952),(1823,6973684503757633945628),(1826,60480119693379),(1827,51682952798215),(1828,7379400247656378327068),(1831,65288783422205408773832849),(1832,57177826205703),(1833,59380608049219),(1837,572013784035156041),(1838,69825498644487),(1840,3837386676580341112870),(1843,864790645600198720),(1845,102266796236867),(1848,3837386691973973581859),(1850,396364600662204435),(1853,15839568073),(1854,1153052362330144817),(1858,1031445275443667077),(1862,125357748199527),(1868,688312495490894232518423412759),(1870,15369314468),(1871,418884799030812742),(1873,102816686710941),(1874,815240603466113052),(1875,128658431582413),(1878,77378373745326615895941265),(1883,391847256401567769),(1884,8412165691662844444697),(1890,9445804936813304217769),(1894,6778749005),(1896,16040419495),(1898,125355600855080),(1899,48384350609439),(1902,4501424438782214946858),(1906,129757741490309),(1908,102266795630643),(1920,9445777926760882086064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471332 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58221ccbf90b15 0x1562ff88b900aa 0x246a0b0c5ff1171 0x87c4a744538726) (w 0x21dc229881f12d2 0x17ec176889710b6 0x1d2438a811f01ae 0x4ac29585e908e2)) (q (w 0x148417b8691003a 0x97c2ff88e700aa 0x35e23785e880ab 0x1a2a08fc81f1032) (w 0x1c4a176c4fb0c2e 0x2124627889b0cd6 0xe4c22381ef076e 0x15445c83c70402))) (q (q (w 0x11c62ff825f003a 0x1aac45084bf1121 0xc6c14c8a310d52 0x11c442d83d10bfe) (w 0x1a343d588690256 0x22e4473819f05ee 0x17fc12f801d00aa 0x216c1ea889a88e3)) (q (w 0x22e423886110cda 0x225a238c0550bfe 0x2a0440f84710bf6 0x50c55a86ac88e3) (w 0x50e27d86110c4e 0x151c0a18a731149 0x1a3443d85390592 0x35c1c982f70bf6)))) (q (q (q (w 0x8042ff825f08e2 0x50e02a8611003a 0x2a040a185fb1045 0x50c229801c8287) (w 0x47e239811e85ef 0x97c2ff814305ee 0x2a045e88055003a 0x97c2ff811e8287)) (q (w 0x2a045e88055003a 0x47c02a8198823f 0x47e1ea84e880ab 0x1e84432885502c2) (w 0x1542ff825f01ae 0x217a02ac14308e2 0x17ec43687b3023e 0x11c40a1805502c2))) (q (q (w 0x35e1e489a880ab 0x47e3df81170fd9 0x1aac31185551355 0x50e34d8c930d52) (w 0x281c22283bd0f85 0x15e430587bf03f6 0x5863e485cf0d96 0xa7c17bc31d07e1)) (q (w 0x50c0b08d5d198e 0x104c5928bd90c96 0x236c1ee83c7178e 0x1a6c5c5825f067a) (w 0x28143ec416186c6 0x104c02a85ff02c2 0x58619e825f06e2 0x232c11882230cf9))))) (q (q (q (q (w 0x10bc413823191aa 0x2c9406b81430fea 0xcf41b18bc70826 0x8c206bc12b078e) (w 0x8c619e8363178e 0x1244066803100fd 0x3f42d5851102aa 0x1f72018c5350ab6)) (q (w 0x80429a80311232 0x19b4018407f8b9e 0x8c403f87e303ea 0xcf41b8810d050a) (w 0x58406b81430256 0x1542ff869b1716 0x236c2098b2517b2 0xc619e836304be))) (q (q (w 0x152c5f2407f94ba 0x113c2f340d780b6 0x1b4442d4143889a 0xcf41b8811717b2) (w 0x18b438c416184be 0xfc438b84a70d46 0xf7419e80d70df6 0xa64116829681af)) (q (w 0x35c0ec81310df6 0x14bc0b086cb0ac6 0x2c9402a864b1aba 0xd8c5e383710826) (w 0xcf446d83dd078e 0x17fc12f81430062 0x13fc3e140d780fe 0x87c0a181618462)))) (q (q (q (w 0xa5c5ec87c90f7e 0x1fc06b85ff04be 0x1ba434d88d8845b 0xf740a180310176) (w 0xcf41b18bc711b6 0x8b42ff825f164a 0x87c0b087be845b 0x35c3e4822d0526)) (q (w 0x17fc12f814317b2 0x28141b840d780fe 0x104c06b87d9067a 0x1fc04640d784be) (w 0x207a0b0cbd90062 0x236c1e3842f0462 0x4ac12f8143067a 0x17fc29087ed045b))) (q (q (w 0x14c620829688e3 0x1fb424787e71246 0x8c43ee83930206 0xdc40868363178e) (w 0x17fc12f8143067a 0xbda239c4710256 0x8c217bc3070c42 0x14c14c82f70256)) (q (w 0x50c08684131332 0x2c941b18bc707ba 0x236c1e3842f03e6 0xbde12f833d06e2) (w 0x8b2118c2311031 0x10bc17b8231091e 0xd8c5e3805508e6 0x50c19e88db078e)))))) (q (q (q (q (q (w 0x11c409585ff04be 0xc406b807f02c2 0x1fe2a187c28063 0x20d206bc2650bd1) (w 0xb2c10e41618066 0xf7c06e422d84d6 0x89411a886681bb 0x8c61a588d50bd6)) (q (w 0x39c3d288bd0ad9 0xd2c64a834d044a 0xcdc11840e7866a 0x9961db8a248463) (w 0xdda135c33909f9 0xbde32182cb8d7a 0xa62183c3b7145d 0xf7603082cd06ae))) (q (q (w 0xb1a217c05b1761 0xfc2163c2db1186 0x15446d84ad07a6 0x11ce30c8dae88e3) (w 0x12c2047c08f0575 0x13e426e42bb8ab2 0x12b62c0889c894f 0x1cba257c0190535)) (q (w 0x1c3226ec44303d6 0x13a610088250c16 0x137439783310be1 0xb9644482e489bb) (w 0x13f618d8a310fd2 0x137222bc11b08ad 0x36941bb44dd876e 0x80c0a7437790e6)))) (q (q (q (w 0x1ba445e44ff8be2 0x152e54480c68a87 0x16ce20a83351dd2 0x361c5e886470505) (w 0x185c22f8aab13be 0x1442141c53309f6 0x33ec07180ed1386 0x179e14188a50a66)) (q (w 0x2460d880910029 0x20f454a84df101d 0x179c23089670122 0x211a048c283114a) (w 0x13ec5e8849708a2 0x24414188a50a66 0x18745b5880e8123 0x24423d87bb0bea))) (q (q (w 0x21fa048c283114a 0x137e048849793ce 0x179e55e8229101d 0x137c452841f0636) (w 0x14c1c58bc48c47 0x87c50b813b101e 0x29344648351107a 0xe2c6be813c80a7)) (q (w 0x330a09dc32d0c32 0x14a313c8a50c8e 0x21fc5ac880f065a 0x218c26f88a50122) (w 0x182c49e40538c46 0x624133816907de 0x1fd42ad81fb0772 0x184402980e301da))))) (q (q (q (q (w 0x3c02029c62310c6 0x281c2f3409189f2 0x137c452805310a2 0x1af417b885c80a7) (w 0x3bc26fc56d198e 0x21c43dd8b590adb 0xb022f3cc9518da 0x137a160ccc70d7a)) (q (w 0x322464a88710f76 0x14e526805318da 0xa0c311cdd11149 0x45c09c806110fe) (w 0x26d4407889b0a52 0x218a316c053104e 0x18b441e8c3d1462 0x14c41389b5101e))) (q (q (w 0x21fc0308a488c5b 0x16bc0728a168cd7 0x226c2948c1d003e 0x2d3c2e2874f0e7e) (w 0x1eec302822f17ea 0x1534313801f90e2 0x1fd431b86ad0aaa 0x209c4da880f0c5a)) (q (w 0x3b9448045af80a6 0x226c08b883d0056 0x18450b813901c6 0xa0c43f8b070c4f) (w 0x203c51888630256 0x16bc0298827136a 0x153400f467d8d36 0x229432086ad0aaa)))) (q (q (q (w 0x18b43fa869b0cfa 0x14c41389b5101e 0xa0c313887e8cfb 0x1ab42aa801f114a) (w 0x218c526862d0fea 0x209c4da880f1462 0x22ea00fc5af00a6 0x18450b870301ca)) (q (w 0x2294141887f0c12 0x1904321863d0b5f 0x307443887bb003e 0x21444c1883d149a) (w 0x28c443186110cfa 0x26d4407862d0fea 0x19aa00fc053104e 0x190445286278506))) (q (q (w 0x1fd400f854d0d5a 0x260c41e8a4d0c5a 0x218c308867d10a2 0x209c4da880f1462) (w 0x190c2d7401f80a6 0x307443887bb0c82 0x21444c1883d149a 0x28c443186110cfa)) (q (w 0x26d4407862d0fea 0x1a5c34c8053104e 0x293431345af803e 0x19f44288983107a) (w 0x203c51888630c22 0x189e0298827136a 0x189c4528605169d 0x203c00f868d0b5e))))))) (q (q (q (q (q (q (w 0x7e0298827136a 0x209c4da8dd1101d 0x1e8c43f45af80a6 0x21fa313c5ff0c12) (w 0xde43d1821f1c22 0x384407282208c5b 0x87c2e9466b942e 0x13cc30b845f085e)) (q (w 0x18b42ff866b10fe 0x18dc2d788a50f76 0x21c464986db0eae 0x14bc26b84b9198e) (w 0x26d440785530d5e 0x13ce00f8053104e 0xb7c5e9819d02f5 0x12e4279831d062a))) (q (q (w 0x318c6498cc70d5e 0x7c297855309ae 0x14c41389b5101e 0x5ee120877e803f) (w 0x218c1de88eb1b7a 0x1fd44da880f1462 0x209c2d788a5003e 0x6842bb401f80a6)) (q (w 0x11cc5ac880e80a7 0x1fd40768351043e 0x270a0cec55b1212 0x6c473e42df839a) (w 0x135e32280410c5a 0x720bdc24902f5 0x13ac41e86870c96 0x114428784890056)))) (q (q (q (w 0x184322817b0ba2 0x4ac58384d70c12 0x203c484828310fe 0x18440ce8827136a) (w 0x7600f82df10c6 0x20f42e8850f0055 0x371c14d825f043e 0x182426b801d0626)) (q (w 0x242443f864500c2 0x26d440786110506 0xb7c431819d104e 0x30427a401d803e) (w 0x20f41c28b4c8183 0x26d440782991096 0xfbc09d419d90e2 0x2d6441e8851101e))) (q (q (w 0x361a16fc8c911aa 0x24451e821f08e6 0x26d41968619104e 0x3a9c6c344f38c22) (w 0x226c61d804109ae 0x21fc30884f3101e 0xf4414344d78506 0x28f43db8223108a)) (q (w 0xe7c4288ea3104e 0x1eec095828502e6 0x88e431836310e2 0x87c096853b1af5) (w 0x209c1cd8a3d1192 0x203c4da861913de 0x7140e687f50446 0xd8c26b886303ae))))) (q (q (q (q (w 0x88e0958283003e 0x27bc74e823f0029 0x10f43bf42878c32 0x21fc44d846f0082) (w 0x121423684690506 0xa0c43f860908a2 0x174410f897a8737 0x203c030839b157a)) (q (w 0xa0c583887f050e 0xa1e111883d0256 0x8ac0968cb70529 0x5bc61e882705be) (w 0x226c111883d0f76 0x4ac583828710c6 0xa5600f828310fe 0x111c1fc80f30ca9))) (q (q (w 0x1b8c4de8827070a 0x21c43dd8313062a 0x218c308883d037a 0xb7e072875281e7) (w 0x88c0798a0f0339 0x1fd416f81cb037e 0x218c304889b052a 0x18400f801d050e)) (q (w 0x4ac1418b0710fe 0x743ad8826803b 0x104200ec2950fea 0xe2c09d86550116) (w 0x218c00e880f065a 0xa0c111883d050e 0x33fc413401d8256 0x74452808b936a)))) (q (q (q (w 0x2454133818081e7 0x203a0cec3bd0c22 0x7407982238c46 0x3ce117845a803b) (w 0x22e6e8808b101d 0x39c42881af1079 0x1eec4da88270462 0x1fd40ed886310e2)) (q (w 0x6be00f801d039e 0x22c452817b1545 0x179c41381cf0fea 0x7400f81af101e) (w 0x1a6c592893684cf 0xa0c13388508507 0x7640e388710f76 0x22940828385107a))) (q (q (w 0x73c3fa83bd0116 0x6bc40785e7104e 0x7c00e81db10c6 0x7e663889c803b) (w 0xb220d7c1c70f9d 0x68405141c78c22 0x99e18c8c508343 0x1fd2141c5b10df5)) (q (w 0x173c0c54287860a 0xb4c3df429587ea 0x1f7c18187f506ea 0xb263f187e503da) (w 0x1fa43fa82e50305 0xc6c3f28785121e 0xb9659883c71462 0xa4c3f8821f0309)))))) (q (q (q (q (q (w 0x19143f541859b26 0x1fc43f387a308ba 0x9540c286050c12 0xf1c17287df06f6) (w 0x1f7a0c2c31b1662 0x6143ed4305850e 0x1fd20c2c7e30592 0x1efc3ef83750606)) (q (w 0xb263f28395070e 0x25e431b83790fe1 0x2c4c0c187f513a2 0xe243df83c706a6) (w 0x1f8c59882e50fbe 0x5443f84353830a 0x87c70887e709ee 0x1f7c1c483610f7e))) (q (q (w 0x1f6c18d835305ca 0x1f8c33a81850592 0x1ddc32886b682a3 0xf64457809f0a7a) (w 0x27e34a83d714e6 0x60c3fa88b50946 0xe243df8b13179e 0x331c17283c70fbe)) (q (w 0x1f8c3f287851662 0x170418242c9830a 0x54416487db070e 0x17041434151830a) (w 0xa1e2b788b4830b 0x1a543f28c070d6e 0x1f7c13c864b0fda 0x5342e087f5030a)))) (q (q (q (w 0xb8c0958020830b 0x8741bd82bf0742 0xcec1e387df040e 0x238418d8b311502) (w 0x1f943c2822b16b2 0x1f740c287db0412 0x140a010c7e302a2 0xafe020821d9262)) (q (w 0x840a88185049a 0xcec09987048043 0x2384518829b0036 0x60a099c22b16b2) (w 0x10c41bc4185880a 0x1aa43f886370082 0x1f741a5868f19fe 0x36c4f78786849b))) (q (q (w 0x8ac11b87db0fe2 0x5443ee8021049a 0x36e63e81328043 0x1a64321857d0f9d) (w 0x331c35586af0d1a 0xfcc483861a82a3 0x14942cc424d862e 0x1efc019887d0fce)) (q (w 0x9340e28193032e 0x1e140d284170fbe 0xc6c3ed80210fca 0x7fc3fa41938fc6) (w 0xf341ec81978fc2 0x1db428141a5878e 0x1f8429a8e850f0e 0x241c2f585470f7e))))) (q (q (q (q (w 0x18641f986e902a2 0xf1c0d28317063e 0x28c420d841f0fb6 0x1f8c01087e50f0a) (w 0x1b8a0d2c349078a 0xb260f081ff920e 0x1864742820d0f0d 0x26ec15887ea841b)) (q (w 0x1f6c10685470ab2 0x1f8c3df876f0a6a 0x65a106c1a50326 0x75c45387ef0796) (w 0x10641e3820d120e 0x1f943c281a50326 0x64e1a483c50fc6 0x64c2fe841d0fcd))) (q (q (w 0x3bc16041938042 0x14bc20d841f03c6 0x1efc0cbcc6d03b6 0x17fc3f387db10fa) (w 0x843f287850bfa 0x39ea0d2c1930fc6 0xec40c581b30cce 0x1f7c3fa87e1080a)) (q (w 0x117c2c981790566 0x64c3f187e50f0a 0x37320c5c349078a 0x1f7c57d8c2514c6) (w 0x843f685931c92 0x1f9c29581790fea 0x6ce3f287850fc6 0xd241e282b30fc2)))) (q (q (q (w 0xb62106c1930316 0x1f844e483370ace 0x6943f681b31c92 0x1f9c2958349078a) (w 0x64c66387850316 0x11443f287e30042 0xc6c06d418b841a 0x11cc48e89de81b7)) (q (w 0x186432286570c6a 0x1fd406d87db0316 0x1f8c3f2878502f2 0x1f9a0c5c1a50326) (w 0x1fb40cc819385de 0x22d40d9c53d034b 0x843f2820d94e6 0x373a158c18b0fba))) (q (q (w 0xb6674f8751096e 0x6940d0c1a10a31 0x1aac35786990c86 0x39242fe852505b2) (w 0x1f943f681990fce 0x8415881a5998e 0x1e1a158c18b0fba 0x62c3ee82410492)) (q (w 0x57c58987be85c7 0xac44c287db05c6 0xb8e0c587dd0fc6 0x40c3df8b130fc5) (w 0xb96158818b0fba 0xb943ed838712b5 0x76c2978135021a 0x38c08186750f7e)))))))) (q (q (q (q (q (q (q (w 0x62c3ee82b105c6 0x22fc3df41358fc6 0xac43f287850206 0x1f7c3f1818b0fba) (w 0x1e1445f42e3826a 0x1f7c3f182b10fca 0x331c1f842e5826a 0x106461583d507a2)) (q (w 0x1e1418d80551906 0x1f7c3f182b10042 0x27ec3ed4135826a 0xb8c17287bf026a) (w 0x1d4209ac18b0fba 0x64c3f6418b8976 0xac6336826f0327 0x14fc09a89770fe1))) (q (q (w 0x4d432087f085c7 0x12ec66388fa85cb 0x16fc2de8239060b 0x17dc3f187e503ba) (w 0x4d43f880210b5a 0xa2c3158bf283bb 0x39244ca87270dc2 0x155c23d87ed0ebe)) (q (w 0x89c25d83050ea2 0x35cc2df85bd0552 0x16b42fb87e50f0a 0x77409a87f10042) (w 0x1fc2010c2e305ca 0x8601081351336 0xd4209ac9790fe9 0x63653b822b031a)))) (q (q (q (w 0x1f743eb890111e5 0x3429b87db031a 0x181a0c6c021071a 0x90468885d10766) (w 0x3a940b8802a83bb 0x8420a838503ba 0x31b430f84de82e3 0x1efc0b887dd03bb)) (q (w 0x32543f28785031a 0x250c3ed417188be 0x63651e8a81043e 0x1ce40d182f907d5) (w 0x22f451b83710a2e 0x1aac35789bb0d36 0x28e44468054844f 0x332a145c6370f46))) (q (q (w 0x1f6c14586a90046 0x12a43bb8607144a 0x1efc08f82270a9e 0x15c0c687dd08a6) (w 0x8420a81710fbe 0x8e3f28c95198e 0xdc43ed82551b69 0x8c461833d0516)) (q (w 0x89c2a784a90eee 0x1f7422987bf023e 0x5c43ef8057031a 0x325401084150fca) (w 0x18640b54023998e 0x30ec24787bf0fb6 0x1e1402b87f50612 0x145202bc0210fca))))) (q (q (q (q (w 0x158c28f416b88fa 0x1f6c0b5864b0d96 0x92c27584f1001e 0x1b4418485fd1c92) (w 0x1f943c287f507f6 0x11dc3f385b90042 0x15a46668e0c82d7 0x15c3ef816b0d2a)) (q (w 0x18dc321874f0e7e 0x1f9c6638c950fca 0x265202bc02308ee 0x5ae1848b0f0daa) (w 0x1a342a784a90eee 0x274435486af0fea 0x8c3f3847700ae 0x1fb46638c950fca))) (q (q (w 0x6e4068402393b6 0x181c461863708ce 0x842e784150fba 0xfd40c140578046) (w 0x8c1a480210786 0x21bc461405780ae 0x1672068c7e11196 0xa5406887dd09ee)) (q (w 0x15e011802100ae 0x1042e5893113a9 0x15c3fa89d10c6e 0xbbc13087e680af) (w 0x29cc3f688b50a7a 0x34602b80230fca 0xbbc21982ed0fcd 0x151c3a8853d0562)))) (q (q (q (w 0x5c601085cf0fca 0x238410f8a930fb5 0x190c0b889bb0696 0x331c3ee80570c6e) (w 0x8c06887f50fda 0x39242fa82d881a3 0x250c28e89110fce 0x38c10f87db0a22)) (q (w 0x151c1a6834b11c2 0x34435486af0d1e 0x15c3f28cc70fda 0xb2a068c0230fba) (w 0x29ac25c801b1cea 0x120424286af0d56 0x3924312852505b2 0x117c3f385fd0fda))) (q (q (w 0x1e143ee80d108a2 0x6e02b80230fca 0x1aac32181b30ea1 0x181c663869b1186) (w 0x8420a87e50036 0x69200dc0570046 0x15c01187e5041a 0x1d440b188c081a3)) (q (w 0x17ac0bf8235044a 0x1f6a0b1c8cb12e6 0x31b447087bf04a2 0x7ba0b8c0210676) (w 0x820c6c61109fe 0x9840c941a584fa 0x1d4429e81a50fea 0x58c3f0801b00ae)))))) (q (q (q (q (q (w 0x190c31e80d10fba 0x15e3c287e50046 0x1aac4dd855d05ed 0x58c3f0817100ae) (w 0x18f430880d10fba 0x843f287850c86 0x1fd202bc01b0046 0x8c01089d1052a)) (q (w 0x15c46187e10036 0x1f9c2db81828047 0x8c3f8895d04de 0x1fac2ac83fb0da2) (w 0x34cc3f68021055a 0x299406940578042 0x15c3ef8da70306 0x1f7c19e80230fe2))) (q (q (w 0x369c0c140d180ae 0x8401187f107ea 0x34c06887e081a7 0x3924299849c81a3) (w 0x192c02789870fda 0x1fc42d486cb12ba 0x34e01086d10046 0x13ec4be89490935)) (q (w 0xe720b8c6d10a66 0x14a428d81711c92 0x34c2b187ed023e 0x15c3ef86310f7e) (w 0x8406887db065a 0x14d41cb879e81a7 0xcf41b7810d023e 0xff430987e112ba)))) (q (q (q (w 0x1f6c06983c707ea 0x8402b87df01a2 0x18ec4bf87dc80af 0x34601187f10042) (w 0x34e0118ce10fe1 0x1fc46af8d050fbd 0x47e01086d10046 0x1a6c354823b06ed)) (q (w 0x64e3f081719196 0x1fc43f28785023e 0x1b2a08fc0570046 0x1f841fa801312d6) (w 0x1b4408f87dd01a6 0xa3a009c0570042 0x1f8430385fb07ea 0x10545d980d30fbe))) (q (q (w 0x179412a80210da2 0x13c2fb864b0b5a 0x8601187f10026 0x64c00980d1009d) (w 0x1e1402b80210fba 0x4d401187f10fca 0x1fda009c0230fe2 0x8620a83971242)) (q (w 0x4a011c01d0fb1 0x138c431405783f6 0x14cc329826881a3 0x47e4da822281a7) (w 0x1eec03884fd1079 0x4d64da880f10e2 0x203c09a8b130fb1 0x32c400d4135936a))))) (q (q (q (q (w 0x218c08f83bd076e 0x4d4068401b826a 0x4a00dc0230036 0x375443140d18212) (w 0x8c00989b500e2 0xa4403388d0826b 0x1fa418d821f118e 0x21444748a311662)) (q (w 0x4ac00d887102e6 0x20f4009802301f6 0x6e4da880f026a 0x218c1de83930209) (w 0x47c00980230036 0xd7c0bd811e8037 0x41601181030726 0x1eec3f483e91121))) (q (q (w 0x218c4da880f10e2 0x8a00dc01b020a 0x218c00d883d00e2 0x28c200dc9b5020a) (w 0x21c43dd89bd1106 0x2d62038c01b104e 0x29dc00d882702ee 0x209c0388319083e)) (q (w 0x29dc41340718036 0x14d427441058036 0x154c308820104de 0x218c1c681050a8e) (w 0xa1400e87d900e2 0x4944d24071907a 0x281c42884d90c16 0xe34009801b104e)))) (q (q (q (w 0x20f4431801d0fb2 0x18dc313410580e2 0xce445286a90266 0xc6c4708cff0d1e) (w 0x41403888710f76 0xb62038c01b104e 0x3b4009410588de 0x55c03985dc823f)) (q (w 0x4a099c4ef02ba 0x27bc3bf41358ab6 0x203c41e86190096 0x1f6404588a500e2) (w 0xc3426f401d803a 0xe5c19682b504aa 0x18641a68025192a 0x7419a834b043e))) (q (q (w 0x21c43dd801b104e 0x161c4314071914a 0x21c43dd8c9500e2 0x1eec2c94071803a) (w 0x125a0bdc01d10e2 0x218c1cb81f3141a 0x278400980fd02f6 0x1c600d882700e2)) (q (w 0xada0a9c07302a5 0x11cc5b4417b861e 0x22c45285350ab6 0xcd41a5821f00e2) (w 0x209c00e88c901c6 0x35441f240718036 0x94038801301d2 0x1eec1a588c9043e))))))) (q (q (q (q (q (q (w 0x209c00e833510e2 0x22c45286190036 0x203c540801c80e3 0x8c00d882700e2) (w 0x7607e80128037 0x2ca011c1b50251 0x2a3c0ab407185fe 0x3f60fa80128117)) (q (w 0x186a094c083100d 0x1fa420d8a1d0382 0x69627d82728327 0xc4c0d289790035) (w 0x180c40085f70832 0x6ce0c1801a834b 0x6940dac3c707aa 0x127a0d2c5f70ff2))) (q (q (w 0x1d74127873300de 0x6e6081838902be 0x19b40038ce10ff5 0x17dc0d289790036) (w 0x7d616b835e834b 0x184c22386730e25 0x27fa0fdc5cf0a02 0xa1c533420d8c16)) (q (w 0xbc00d8b53079e 0x38fc3ff83ad0ff2 0x201c00983bd0ffa 0x89e0b783c08447) (w 0x8ee1d184150446 0x28744bc83c70365 0x87c50041b38802 0x180c320810302be)))) (q (q (q (w 0x73410881b284a3 0xd8c11182510f82 0x94632189d08367 0x32d44034261915e) (w 0x9843c981a3033e 0xc7c18b8cc71926 0x1e243ff841f0836 0x9860e688010a62)) (q (w 0x1554134c3d9113d 0x29cc619841f0a9a 0x73413081850036 0x1fec3c487ff0802) (w 0xe240fa418586c6 0x202c0c287c10206 0x200411d82230366 0x98629288068367))) (q (q (w 0x1ffc68e83d50325 0x7443e742738f12 0x12f435486430c2a 0xf441848cc71926) (w 0x11dc2c9819307a6 0x1ffc139801b100e 0x1fe440082230f12 0x325c4cd42738366)) (q (w 0x180c354868d0b7a 0x40c139880b0c82 0x15540a842739002 0x6d4649889f04ea) (w 0x107c0c9831f07a6 0x9cc3e08401039a 0x1e243ff81b30ff2 0xfa444f41518446))))) (q (q (q (q (w 0x64c1e9841f1926 0x1a3447d85bc8367 0x2d8435485550472 0x324c66386411336) (w 0x6d40cc880a836b 0x54423d82230ffe 0x9f63a2894084e7 0x9cc2fa81a51016)) (q (w 0x266c405427382a2 0x9f2143c5f504fa 0xa1c0da880b0c2e 0x54423d82730aa6) (w 0x1f020a8c2230ffe 0x9ce29985370802 0x7340d981850ff1 0x9cc3c487ff0802))) (q (q (w 0xc5c3218212830b 0x154c4038a271b56 0x6143e0853503aa 0x1ffc11d81510a3a) (w 0x14d20a8c2230f12 0x29743fd418594ba 0x5443fe8223076e 0x25b402087f28427)) (q (w 0x5443fe83b70ff6 0x15e428682b88083 0x2840fd81270056 0xe144b88bb312ba) (w 0x16a42ca8ae68057 0xae1c2802b0652 0x1a1c001864b01ad 0x2644e4843305f6)))) (q (q (q (w 0x92c27584f50b4e 0x18dc39287590e7a 0x331c46187070db6 0x158c29e85470aaa) (w 0x6c4bc8ccd0d56 0x10413a846f0056 0x147434d87ff0c22 0x88c1db87fb030a)) (q (w 0x84c40385331002 0xe0a887fd06c6 0x95400d8c3b10b1 0xcf465f8371137e) (w 0xae40381170ff6 0x14cc40080030ff2 0x88c0c287c10426 0x5443fe83b70ff6))) (q (q (w 0x1060cc896c8007 0x1ff41db87fb14ba 0x51a04cc22302a2 0x1fe41c28971021a) (w 0x1ff41db88070056 0x1672015c80102a2 0x1a6c0158ed50132 0x5443fe83b70ff6)) (q (w 0x31642d5402b8132 0x1ff4368892503f6 0xac3e08a2914b6 0xedc3fd869b0446) (w 0xae00181510ffa 0x18dc40582d706f1 0xedc3fd88c312f2 0xac00d81510ffa)))))) (q (q (q (q (q (w 0x35e13088008133 0x11bc66689930495 0x331c36d873d100e 0x1aac2a3854d0aaa) (w 0x35c04c827512f2 0x1ffc40082130c22 0xedc3fd869b0446 0x6c00181510ffa)) (q (w 0x1043fd40038056 0xc0a887fd076e 0xbc00940038426 0x1f0420a8401073e) (w 0x1904352880a8057 0xc4bf87fb1186 0x25fc3fd402f8212 0xbc009404194ba))) (q (q (w 0xae01587fd0082 0xe143fc834f100d 0x1e243ff81790ffa 0xae015801b0692) (w 0x2042017c08d0ff9 0xc4c24640418916 0x35e01089fe8133 0x202a084c201152d)) (q (w 0x1e0a0a8c5f70bfe 0x1a220c2c4f90be6 0x1da441c419989f6 0x16aa0fdc84d112e) (w 0x39c2109c50103f2 0x4ac47b42238b6a 0xe3403482c28477 0x6361db818c80d3)))) (q (q (q (w 0x17fc41c886d0605 0x6a125c01b0c0a 0x11744d142739ba6 0x92c139882f0f46) (w 0x872125c5ff0c12 0x5e2139c5ff0bea 0x27a13ec86d0f66 0x29cc3ea84bf179e)) (q (w 0x2cc40dc8cc70d52 0x1a5443687b3050a 0x9f427d801b0a66 0x6c44b341b98036) (w 0x336c693801504f6 0x6c6009855b0a66 0x30cc321863d013d 0x75c1eb82c8813f))) (q (q (w 0x28c40d887d5038a 0x6c43687b3111e 0x1ecc0bc81b91046 0x9cc43d801b10da) (w 0x18242ff86050496 0x20c44b41b98bea 0x1ea2139c8390497 0x1a629b81f300d2)) (q (w 0x1a4143c6330fa9 0x1ecc42f887b0036 0x4c13c883910da 0x234c68e88390c96) (w 0x18242fa88970106 0x6c30281b90bfe 0xd3c2cd883880d3 0x1a43ea88970a42))))) (q (q (q (q (w 0x6c0dc860510be 0x225c2b48c628107 0x217c1398c3d0026 0x1a44e781b90c0a) (w 0x6c041852f050a 0x18446dd826e80d3 0x217c034801b0ca6 0x17fc30481b910f6)) (q (w 0x23d41bc40698c0a 0x17fc10e80688107 0xe4c1af40698bea 0x1cec0f741b98206) (w 0x8761c286110cb2 0x195421185010d15 0xa2e1c984dc84f3 0x5520c7c18f0025))) (q (q (w 0x18444814155963e 0xa46125801a851f 0x6c02786d10a09 0x6041468031052b) (w 0x20e41d1816f10da 0xef4342880b187a 0x28f40ce88228303 0x21b414885df10be)) (q (w 0x2a8c10f801b0f66 0x2a044118181109a 0x21b400d85df10be 0x1f4c35c41818f66) (w 0x676383831d17da 0x357443d80991781 0x192c14587d507ba 0x313c02a825f109a)))) (q (q (q (w 0x184454088230d2a 0x21b43d985df10be 0x1f4a04cc0690036 0x394087836f012e) (w 0x6c0348bc10682 0x14d43a540698eca 0x6742b180690faa 0x151c30880991c1a)) (q (w 0x27445398d1d0c6e 0x1d3c38381810026 0x1ecc2ef885f0d2a 0x4a034c01b10da) (w 0x94400d40978302 0x25e64980968133 0x25c04c8cc700d1 0x1ecc436859280d3))) (q (q (w 0xfc405c8298812f 0x15412f81510133 0x1ac414287b30306 0x1fa466383c707a6) (w 0x1a418d8a310832 0x1b441924069812e 0x132444b40978036 0x26dc66b83c70c22)) (q (w 0x25c0f98397065a 0xcb430881088173 0x25c05c80131a3a 0x2e611e87a8812f) (w 0xb9a084ce470f55 0x11c14b41818a32 0x14a443440438086 0x17f44e486e884a3))))))))) (q (q (q (q (q (q (q (q (w 0x11dc0b583090ef2 0x112c3ce844d10ca 0x6c43484a5089e 0xacc18f879282d7) (w 0x16c4459816b08be 0x1e7422688691c56 0x107c1788cff10da 0x5ae29788d703b6)) (q (w 0xa4634d833716e1 0xa8c4e6874709e9 0x39140a184850902 0x87c04185fd1392) (w 0xd341a888c90d1e 0x944250844b089a 0x21b40b58a5510ca 0xbc423c42a999fe))) (q (q (w 0x4bc20f841b0906 0x21a428c8115025a 0x94452a88650552 0x112c250886d02d6) (w 0x45667f844d0f3a 0x4540cf831f03fd 0x23dc20f82f11712 0x4be20d812b14aa)) (q (w 0x1a4435482dd0695 0x21da0b5c5e5028a 0x86c0b585fd0a2e 0x241c6638a310bf2) (w 0xf640d1801b0612 0x4e405d81ff15fa 0x106c5c482f1025e 0x11dc0778115083e)))) (q (q (q (w 0x2ee0958a5511ee 0x1fbc00d866d0bad 0x295443b87a1120e 0x4be1e3812d03ae) (w 0x30e43548271100d 0x36c15182f9028a 0x295447b81150592 0x17f40e281d70256)) (q (w 0x12428c87aa81b7 0x454096812f01b6 0x3b40958a5511ee 0x1eac0a387a081b7) (w 0x45406d8419049a 0x36e09681c514aa 0x29cc04f853d0211 0xc2400d89d1116a))) (q (q (w 0x11dc076811501b6 0x75c0958a5511ee 0x19b400d409f8176 0x36e2c184868177) (w 0x106c50e81c50591 0x42448387ee8213 0x4b611584ae8213 0x4a097c0db0a2d)) (q (w 0xc6c3b741478776 0xf44074828882d7 0xfca012c025044a 0x294c3c841ff9a9e) (w 0x351210dc045008e 0x6a41be424d89f2 0x22ea0d4c3851062 0x1ae2128c0f101d2))))) (q (q (q (q (w 0x9c63508bef07c2 0x21b43d9869d10ad 0xcd42f0428999fa 0xd34157831f062e) (w 0x734076841f143a 0x21b43d982890d3a 0x1ecc157428999fa 0x84c38542a390da)) (q (w 0x2f2c41c8213881a 0x229c3f787e90036 0x156c3d9841f03ae 0x1ecc1448013120e) (w 0x1064151884d10da 0x21b43d981088553 0xab61548317063e 0x6c5e5821306e9))) (q (q (w 0xaa418d880b055a 0x4c2ad82a3109a 0xb6435542138512 0x3a344ca846f0d1a) (w 0xf1c65e88388553 0xa9c1548183000e 0xa8c42682890cda 0x331c44b853310f6)) (q (w 0x84c28e89070ee6 0x1e35887b310da 0x106c35b831f0bf1 0x22d4453853d083e) (w 0x6c1eb869514e6 0xa244838cc7000e 0x21b40cb886d0f66 0x8ea003ccff0f66)))) (q (q (q (w 0x29aa0c1c00714aa 0x47e2a3855b023e 0x31bc1a686371945 0x1c299899701c6) (w 0x87c4864197823e 0x1a3c354863706a2 0x81a109c007069a 0x305431a825515b2)) (q (w 0x12c42fa8015059e 0x14442e6846508d2 0x1a4408f80070426 0xd4410f88d51086) (w 0x18dc0cb88c9105e 0x47e1a6868f0d52 0x18dc08f85070ba1 0x87c1a6868f0d52))) (q (q (w 0x1c04f800706a2 0x65e1048014823f 0xd34347835706a1 0x1e4a103c007013e) (w 0x75c0e2857d0212 0x17f4103841f0832 0x1a3c348821f0106 0xd3446a83511192)) (q (w 0x1c08f809f16ba 0x78a003c183022a 0x2e2464a81150ada 0x1c0c18c6d03b6) (w 0x20e0ac8012800f 0x134a04fc5351259 0x222a084c529022e 0xe341c0410b8216)))))) (q (q (q (q (q (w 0x47e0068d7c822b 0x9120acc32f1425 0xedc4ba41838c32 0x78e19682bc83af) (w 0x852025c6190095 0x14c450b42078686 0x84e29c82e88413 0x23ea0d2c6050349)) (q (w 0xe3c09942158896 0x91600684948267 0x1b9a09dc00d0275 0x109c13c4289889e) (w 0xa8e2a0855084f3 0x1ad20b5c00702d5 0x12940cd42a78a4a 0xaa6368801a8337))) (q (q (w 0x6a156c4050035 0x13c00d42af8d82 0xac632b801a809f 0x6a159c65d0035) (w 0xfd400d42b787f6 0xaf6205801a8573 0x6a161c3fd0035 0x101c00d42c987fe)) (q (w 0xb3e330801a8597 0x6a171c5cf0035 0x1b2c00d42e58af2 0xba6362801a85cf) (w 0x6a176c6c70035 0x1ac42bf401b8d86 0x136358804c85f3 0x4a17fc6b10af5)))) (q (q (q (w 0x157c009416982d2 0x3ee07d80128607 0x4a182c3bd0025 0x7cc00943098772) (w 0x7c60f8801283e7 0x4a0fbc1f70025 0x3e40094107820e 0x79e0f3801281f3)) (q (w 0x4a0f2c1e50025 0x7a400941f983f2 0x6260c4801283d3 0x24a009c1870025) (w 0x5bc1e1409382de 0x5be0b78204830f 0x81605d804f0d01 0xc3629989e710a9))) (q (q (w 0x6b432d8a5712cd 0x13ec137861d0b42 0x192c2f1804e8633 0xcbe15982e8864b) (w 0x6ea1a0c65b1d89 0x5720ddc40302d2 0x24d2037c06f01f2 0x144207cc10b186e)) (q (w 0xba2085c01d026a 0x149c2424343855a 0x29c054434f88de 0x1eb21a9c04f0153) (w 0x4fc6f84357809e 0x9b41c785c712b6 0x29c642413f9c62 0xe5c0f98448814f))))) (q (q (q (q (w 0x281c3e3426d865a 0xa7a1bac7c10f86 0xa7e6ae8b8b164a 0x8721bbc2b705d1) (w 0xadc1764379860a 0x140402686888703 0xe6e32a83f70846 0x140429a82f90021)) (q (w 0xe7615b865507f2 0x6a1cfc1ed1029 0x184448f43b38176 0x2ca1dcc61d09f6) (w 0x1122161c2c90586 0xb0a1ddc057060a 0xc44026808f00e6 0x23e1c989fe80e7))) (q (q (w 0x1fe44038eb70ff5 0xef60e681348623 0x1fe20d0c1a105dd 0x8dc52043c19a0a) (w 0xf1615e82e88787 0xf2e41c806910bd 0xf3e40587ff0369 0x4561c681150419)) (q (w 0x4434382f9055d 0x51c1b043d191ca 0xf6601b818e87af 0x42a1f2c0d106b9) (w 0xb8c22343d987b2 0xaa417443e9856e 0xaa422343eb809e 0x1c40f43f38662)))) (q (q (q (w 0x76c1de43f590b6 0xfde15882e8877b 0x11bc12c8223052d 0xfaa091c1230dc2) (w 0xb9417642238586 0xfa14bc4470ce2 0xfe65e887f71342 0x4610086110021)) (q (w 0x1ba431f8a51081d 0xfee2b8856f156e 0x20621fecda71045 0xffe1fe852514aa) (w 0x2adc40c84eb0b75 0x151c25f81c70b4e 0x8043088a7313a2 0x158c2ff878d102e))) (q (q (w 0x6ee09281ba838f 0x193c0e38b311029 0x132442786bb0c9a 0x44409141c787fe) (w 0x30c02e870f1706 0x12d455b87070e9e 0x11bc24c8061069e 0x193c2b78a551032)) (q (w 0x23e442786bb0c9a 0x17fc3c6881708fe 0x71c3e183ff07fa 0x14941fc881880bb) (w 0x24aa061c05d00fe 0x186c40a41119956 0x1e3440b86190222 0x36ec2d241118256))))))) (q (q (q (q (q (q (w 0x106c40a82010c22 0x16b41fd84c70a6a 0x158c2b881111046 0x1aec325864d0c9e) (w 0x17f423784c9109e 0x1e3440b83f91032 0x17602e87f70186 0x14d440f8a370f85)) (q (w 0x204c40885ab067a 0xb0c15c82b70a02 0xf1c17440c3878e 0x115c05d861b0223) (w 0x1c19a87e90b26 0x6433480868247 0x2a1400ccb310636 0xab43ba80bb1016))) (q (q (w 0xcd442688390686 0x1c3ea804f066e 0xd942568838810f 0x1ecc64a87a900da) (w 0x331c00387d510da 0x1ecc0918896838f 0x4ca091c04f10da 0x2ec0918839078a)) (q (w 0x5342b081c70a6a 0xd2c071821f150a 0x1f540278087069a 0xaf45dd4087800e) (w 0x1bc0ae824f1bce 0x48e768837a80df 0x14dc0af89b300dd 0xf2c03583890636)))) (q (q (q (w 0x1ae20a80d11016 0x28bc0a38b8f1099 0x105440583cb0712 0xe243de406b80d6) (w 0x1ac6cd84150796 0xf2c1c48c411016 0x1ae405841501a2 0x1aa037c2430171)) (q (w 0x2132035c0d104fe 0x1bc1b08147075a 0x1f3a05cc0d11072 0xf3431e8643063e) (w 0x230c64a841f05e2 0x17620e3c1db11ae 0x1be06880b900de 0xd412782170705))) (q (q (w 0xd840c4818f1a52 0x4c40ad8bb6806b 0x1c9c28b887b1b36 0x36c5e588a704de) (w 0x230c5c78b7d097e 0xd40a3884d036e 0x6f45988cc7078e 0x2c4c44b8529083e)) (q (w 0x1f54068886d0f66 0x10541e5831b00d6 0xd6037880b00d2 0xc6c01a83bd083d) (w 0x1ac3ea806f1016 0x202a034ce23006b 0xdf2034c06905a6 0x10043ea406b855a))))) (q (q (q (q (w 0xd0a034c03500d2 0x2c4343406f8562 0x6c1748591078e 0x12c44728bcb0562) (w 0x151c53980690ab2 0x2c6513853480d3 0x2c428880d50e65 0xc6c1e5838902be)) (q (w 0x105408182d31016 0xd2034c069006a 0x1a43ea880b0ec6 0x10040d940b183da) (w 0x21b43d980b11072 0xd403487d5039a 0x1a60f6880a806b 0x2c601a821d10bd))) (q (q (w 0x2e6426833d1d71 0xf1c01a885f031a 0x217c0f780b11072 0x7dc05940b1806a) (w 0x4c615b81a881ab 0x32541b786430e39 0x1a6c19e8a5d1186 0x21b41e382b9109a)) (q (w 0x182a0c4c03510be 0x6a652e818f83ce 0x213405780711301 0x110422180cf0352) (w 0x217c09888390312 0x63a038c0b1006a 0x110c03880b11a3a 0x2be01a885f0882)))) (q (q (q (w 0x195468e81f70de9 0x2c401a885f1072 0xa32067c0af00e2 0x2c443680cf1a3a) (w 0x7dc0a740cf80e2 0x33c42685f11a3a 0x217c0588071015e 0x34741824071806a)) (q (w 0x2c601a885f015f 0xedc4268a5d0609 0x33e01a885f00e2 0x53e01a838110bd) (w 0x4ac0a782e5024d 0x217c15b837d019e 0x1a441c414f806a 0x17fc0698d9a80d3))) (q (q (w 0x158c5fb868681a7 0x14cc13785a10866 0xf8c23f418f89f6 0x884138842f0f9e) (w 0x21ec030889705be 0x18dc31e80d3031e 0x230c2a385550a9a 0x1ecc0a7806914e6)) (q (w 0x213434d830510da 0xd442f8071076e 0x1a634e8839019e 0x93429986750a21) (w 0x78c31788e50962 0x217c19683b90c3a 0x32ec44b414f806a 0x6a643d823b031f)))))) (q (q (q (q (q (w 0xc3c09e804d0585 0x263c11e8077056a 0x18740f1814f0c5e 0x1a406781a90772) (w 0x53e01a885f065a 0x88a0d4c36303f5 0x78e02786890a02 0xcb40a7814d0352)) (q (w 0xd442f8071076e 0x53e4058069019e 0x21320f6cadd112d 0x19bc09b41ef9186) (w 0x21b43d9887b00c2 0x225c08b8529006a 0xdc412f8352826f 0x213419e836303f6))) (q (q (w 0x213409b8897022e 0x1a40a781ef0c6e 0x1c41db8305019e 0xaa2034c03510be) (w 0x1a401a885f03f6 0x1a2038c3a306c6 0x33e01a885f0c22 0x4de3cb81690165)) (q (w 0xd442f8d1d0551 0xedc06783e5029f 0xd442f8071109a 0xc145c3407180d2) (w 0x1a401a885f029e 0x10fa067c0711072 0x3474068414f83ee 0x2eec3d44217819e)))) (q (q (q (w 0x33c01c8217056e 0x1c441c803510be 0x217c15480688073 0x2c45ce40cf806a) (w 0xd442f8039019e 0x1a430880711072 0x9ca01cc03510be 0xd442f8039070a)) (q (w 0x1114194813680d3 0x217c1db8057051e 0x15c16a4071806a 0x15402740b182d2) (w 0x85e17480cf8c96 0x87601a885f0552 0x225c110c52915c5 0x217c1c288390ac6))) (q (q (w 0xcc409b423d806a 0x8f401c42438652 0x16c17080c4847b 0x162c59e842f063a) (w 0x192c02a81d280b7 0xbac02d84eb0d0e 0x6f40fb81e70166 0x90c2978637088a)) (q (w 0xedc43687b31a3a 0x8744e8863d0c86 0xe1441c83911016 0x16e01c803510be) (w 0x39427d85ed10f5 0x324c2a388bb0b4e 0x283c5df807114e6 0x1ecc4ae84450626))))) (q (q (q (q (w 0x18f432183b710da 0xe44405821d13a2 0xd442f83851072 0x1c602d823d0072) (w 0x2efc5e080e5099d 0x97c0898372818b 0x6743e781138fa6 0x1c1c3a780c5063a)) (q (w 0x11140de80571926 0x1ecc03882eb0652 0x190c34a83b710da 0x202c10e89d10c7a) (w 0x217c1c288390722 0x1a7402d8039006a 0xc7464a87ce80b7 0x22ec0878dc080e3))) (q (q (w 0x1c45078bbf0f9e 0x35745e040718a5e 0x1d3c038831504b6 0x18440138c9500e3) (w 0x2744321863d00b6 0x202c43687b3043a 0xe41c288390722 0x20202dc03510be)) (q (w 0x43c4df80cf0156 0xe44405825f04aa 0x217c01c83851072 0xa243494081806a) (w 0x2efc14f825f0102 0xcf434d87b3141e 0x20e45da83911016 0xd442f8039070a)))) (q (q (q (w 0x95c12f86fc8103 0x2c945da86e9067a 0x31619e81ec8157 0x1ecc040831d0155) (w 0x20e41c8880b0d36 0xe401a885f070a 0x2ae02d81ee8103 0x16c42680810189)) (q (w 0x217c01c83851072 0x16e055863d006a 0x1a4040c2b90171 0x217c01c83851072) (w 0x1a602d83c7006a 0xf1c1c280811071 0xe401a885f00b6 0x169c47286868103))) (q (q (w 0x14042f881fa8157 0x10ac214842d0156 0x158c427864b00d2 0x1a5402d83c70d76) (w 0x217c01c83850102 0x3fc1b3405b806a 0x14a408b83730a66 0x184427d8653112e)) (q (w 0x20e440580671b36 0xe4402d8151070a 0x19e01a885f0072 0xe41c288390496) (w 0xfaa034c03510be 0xe4402d806902a2 0x62401a885f0072 0xe1441c806700d2)))))))) (q (q (q (q (q (q (w 0xe601a885f0072 0x1aa452e86371271 0x7f41988449060a 0x33c111869b0726) (w 0xaa4145884d0062 0xd442f80390faa 0xb9c172820c80b7 0x297410640678552)) (q (w 0xadc182871f024a 0xa2c42683930d9e 0x217c01c87d50552 0x296c1824069806a) (w 0x1a6c1c989ff0882 0x1f54154828b109a 0x16c405832d0072 0xd442f80691072))) (q (q (w 0xa2c52e884c8103 0xb0c0fe8449060a 0xe43ea83930102 0x16c405832d0552) (w 0xd442f80691072 0x140429a803a8173 0xcb404082c30172 0x1a441c805b1016)) (q (w 0xe43ea82a90726 0x169a01dc03510be 0xb24305405b855e 0x3482034c4430892) (w 0x14e448c40818a6a 0xcc419683930102 0xe43ea83290cee 0x20e2040c03510be)))) (q (q (q (w 0x2040868125137e 0x110c42683051a3a 0x182c01d83930516 0xe43ea83290cee) (w 0x1f52040c03510be 0xd442f803909c6 0x217c04084350173 0x2bc05c4081806a)) (q (w 0xd442f8081011e 0xee01d80390faa 0xe43ea839307c9 0x297401a885f060a) (w 0x204183884c8103 0x217c01c87d50726 0x8c48c4081806a 0x80401d83630a6a))) (q (q (w 0x217c01c87d50102 0xf442d54023806a 0x8c1ce8838815f 0x20410086110076) (w 0xd442f80390faa 0x14e404584e08047 0x32c70940358402 0xee3058eac8073)) (q (w 0xdda040c2b905d9 0xae4174408b8c96 0x23240128a3c8173 0x7fa012c41f00a2) (w 0x28f41e980e901e2 0x4a028c0511192 0xf62062c0371456 0x3fe09a8535003a))))) (q (q (q (q (w 0x183a087c3f70961 0x21ea0c4c38f1c9e 0xcc1c780bf0a4a 0x67615e860e817f) (w 0x74e0118a811045 0x111c1e381530585 0x74c4058397065a 0x8c41181f30552)) (q (w 0x1b40aa4153803a 0x1e0c01b846b0026 0xf2c4058bcb04de 0x3f429a81350216) (w 0x164c41c8153003a 0x21b43d9815310be 0xb8c0f1406d9072 0x8c50d882282a7))) (q (q (w 0x190c31e816282ab 0x5340a941639186 0x8ec0c781d3865a 0x4d40aa826f10f6) (w 0x1c42f82e300ae 0x39c01188230faa 0x21b43d9806d0faa 0x1b641c80231046)) (q (w 0x208c41c8a811015 0x27d442f418f8046 0x8c411886d0f66 0x52408689be83c7) (w 0x25c184884d003a 0x20e40c781e3072e 0x2fc43a8410d80da 0x82c25f863d078e)))) (q (q (q (w 0x6a41848a7313a2 0x1c42f818f00ae 0x208c436810d0faa 0x43603688390046) (w 0x25c18480dd1099 0x8c411886d0f66 0x1b4086815503c6 0x39c3ea406d9072)) (q (w 0x208c43687b300da 0x1b608688390046 0x3fc258806f077d 0x14d45e5826f0f06) (w 0x1c3ea80fd026a 0x1b4011882310be 0xc24058825280df 0xb8c15b8a07109a))) (q (q (w 0x8c411880b00de 0xe2c14b406f80da 0x2c61718057056e 0x14d409982bd0311) (w 0x1c3ea80fd003a 0x208c03780b110be 0x64037c06d0046 0x8c4118a851016)) (q (w 0x111c107860a8163 0x1b415b81f3071a 0x2c6058885f0552 0x153c63c8cc704ed) (w 0x2a1405887d514ee 0x208c43687b31016 0x2132058c06f0046 0x2cc18f8d770ace)))))) (q (w 0x7c40f2841f0836 0xe3c43687b3037a 0x1b400387d5198e 0x208c037885f0162) (w 0xdd8046 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,103915996905512),(3,4362510361),(6,106115154387097),(7,9445795941159391469737),(8,8191327260608715497568),(9,8117288053044910587932),(10,1327236),(11,6752319071829623316532),(12,4649016391476346953764),(13,140753462083710),(14,10268876828),(15,29319771881897885132316678),(16,869296443176157224),(17,15302303844),(18,19949674348098083409338374),(19,572010482681241625),(20,4630945797),(21,6826110551174266232872),(23,864783493941952540),(24,56628808704041),(25,100616656592982),(26,633886055757840326211551789152),(27,125357748953229),(28,900817243528798345),(29,77378373745326614687981713),(30,743151115872550929),(31,905332388095271008),(32,105565331554356),(33,57177356402695),(37,1031424931324518553),(38,1076488965479981159),(39,16040050790),(40,19949674348098083476447238),(41,12913288357382577635351),(42,60480052191273),(43,106113677393948),(45,633897541549340921010334974048),(46,445704660241359649037070352436),(49,5354813653491273922465216791248900),(50,9740205143287027277828),(51,71938207566067982320779360),(52,9445602263833815285886),(53,842274297670189182),(54,125356540198940),(55,1026889990984695836),(56,144297005506039696148127773231424070688774),(57,325348827401290810495617364372725725077607),(61,70126147119322284827148440),(62,900803498022609028),(63,98966247776308),(64,1153043563351072894),(65,95668316930076),(66,130855172620390),(67,8412282807246408654901),(68,54429986807834),(69,1153027619760881775),(70,864744459064385564),(71,7121298995898702045280),(72,9445777926760680521824),(73,112159649464349),(75,8412584595705073705060),(76,171520758116787425317332887002969255690246),(79,990899682308989024),(80,783718705347731559),(81,311992929976338370547667189790),(83,9445804932963335544934),(84,9445804952206466400352),(85,77380034105428831225774176),(87,633890589783079709683548930144),(88,1026913082473742364),(89,11678236816),(91,7379521881134630494280),(92,1153052359444095102),(93,17248010336),(94,10805059625),(95,4624842526769978831794369620344921),(96,1513262256791060513),(97,5192841610489831459229368985583668),(98,4624941577388401800008058644103196),(99,846776789799190556),(100,534850550051423518200377278596),(103,131400095686697),(104,12147925020),(105,77379665161531906677538857),(106,869290396399943708),(107,58337681351871520808796200),(109,32040039520038229161287708),(110,8412580077259153244188),(111,8449473580253670703168),(121,57181383393321),(122,819754096751550516),(124,7084373982553421578304),(125,99516071190556),(126,88520954478620),(128,633883637795511625313502494816),(130,17614380569793580833649384103101349916),(131,10000310300),(132,423386197419933721),(133,972885281919991836),(135,140751180120190),(136,140753461297215),(137,7951019032533302474366585011306502),(138,7121298996997542584416),(140,423386749323370515),(142,172880558153629027388860613832133929508888),(143,8560190076241860485289),(144,10256777044239291973655),(145,1076464776895717547),(147,10604445847),(148,756674562896617512),(150,3837359652233126740009),(151,2150165701433962252970064957636630),(152,9445602263833748349054),(153,65288746551240207293907040),(154,14831845404),(155,7121289991997847896092),(157,69218382739866198042026080),(158,7121298997547969658976),(159,7084373975955278045248),(160,468429892825489444),(161,57181517406246),(162,554003234286264358),(163,103916399665180),(165,109961968525449),(166,15637749862),(167,58337681405931764136943644),(168,125355600715879),(169,8560158541694794252384),(172,1153051260469190801),(173,20937491124075077819245240001363460121),(175,824258248618221716),(176,92919000907830),(177,3542072132166790381574),(178,1003636990740810627375020448828161969449205766),(180,102815008776220),(181,3837355148633499312156),(182,100616656707686),(183,7084274890716094791709),(184,3726679188341027938310),(185,36288246276151),(188,572010483419717638),(189,72241877803954047448023176),(190,42540123653067608339101475412367958113),(191,3959857178),(192,2150158273793320685286200870879248),(193,129207985676457),(194,77379369995618930717474912),(195,103916332548125),(197,32040076413534073363382300),(198,869297544769216608),(199,125356540756068),(200,549474892626935839),(201,29016654933736894184529926),(203,1081379),(204,9445804950007443751008),(205,264937002018418704203653365764),(206,6752296553831487111294),(208,171519927288423036588599584409590642032706),(210,756662468537483329),(211,31133492715769044853112836),(213,100617462030488),(215,17614238560733868625125095324390653958),(216,7416415360482533965852),(217,29016654933733044350328838),(218,468429891416113181),(219,15302344796),(220,106115020128409),(221,67102282895142189979082780),(225,1153052362195927216),(227,3578965623613146996742),(233,869287645271605344),(235,9445602264933528412329),(238,3579073710553557049350),(239,57430913249740347497693287),(240,237698391407338813264566026246),(243,106113677910044),(244,88521357131804),(245,106114751668377),(249,106113677860892),(250,1031425481885515816),(251,106113677795356),(252,88520417607708),(256,106113677860960),(257,106113677795424),(258,8707908152262124159072),(259,454896001648762915),(260,328785314934104084),(262,7121298997546761527392),(263,869299193969369241),(264,3800484182883068985376),(265,9445732875369163464800),(266,3911115109379162546180),(267,1153025966667653161),(269,12214247431),(272,51682885427225),(273,106112536789094),(275,105565801365533),(276,15839568041),(278,1058442131042238627),(280,297270014556446726),(281,6778429481),(285,13422501913),(290,58336906507555635004022917),(296,2150158270166174214993048353546246),(297,869298094726373530),(304,92364950020136),(306,1031430430090764457),(307,3837386673830488252424),(308,314463973613630291498422902790),(309,222852179097150063984962060294),(310,9445602263832808595484),(311,1153042464376094816),(314,109962437927015),(315,1783483733065171010),(316,71335183515813066667647072),(317,1071967224515027046),(318,1026890540740517953),(319,99517144965268),(320,584378729834503880285938278503),(321,970574310497882595056565747718),(323,564546601781202169278346207238),(326,4685909880173924638748),(328,4496777269),(330,106111328632929),(334,141574580437405604305259580156853203550212),(336,100617462030484),(337,17614238568158485365624658790394675204),(339,4685936913317500543014),(340,17248559230),(341,6641589058989466239028),(342,105015911309438),(343,131406606360702),(344,16040943742),(345,16040452222),(347,106115691372670),(348,106115691405438),(349,15705284704),(351,1876070),(352,16118674464364354028860660448546045956),(353,106115691053182),(354,9445723872017259429983),(355,10994736874783047458850),(356,106115691176062),(357,105015911243902),(358,328785315336847385),(359,131407411535998),(361,12148088985),(363,125906229436456),(364,17614380552461513404817397249126973468),(367,3247018786085058797576),(369,141300197212256),(370,122606217838688),(371,1153052361390276734),(372,140753461821566),(374,140752388079742),(375,56631157776457),(378,8744810659159710703764),(379,37178490640624629477064708),(380,14966571135),(381,3911160153072286081028),(383,14966317153),(385,14832738332),(386,106115557138460),(388,106115557187612),(389,7969822202239789465736),(390,8006751674650180714549),(392,6863008542915272441881),(396,633896937086467147992808104032),(400,35736879603729),(401,468396903785209861),(402,1076429586952806473),(407,140750240473214),(409,106115020169369),(415,1159778962943591811177549497094107076082466820),(416,9445804936813304160414),(417,1153052359041409150),(419,120894722026998438381764626),(423,31435871731112847029248008),(426,8523374642),(427,891805646093008998),(436,3837386676579804274711),(437,6789086398157802405912),(442,837768498012946456),(443,1153052359444062334),(444,869295345543938076),(447,864794494897659968),(448,1153043563351040126),(461,42540042523427078370521400097104519264),(463,864791745110999092),(466,100615582302248),(468,14647012061240264728582),(470,4362559543),(473,130856782905440),(476,1071967225186164832),(477,77378373727310568118550556),(480,819747497936592936),(481,59380406648885),(482,1153052358772908158),(487,8412471959528390590493),(491,842272647127662620),(494,4501473968481303314457),(498,103366442524700),(499,869298094323605652),(500,58337460022480482365063264),(501,106115623796838),(502,2555823798236346395029036312240144),(504,38085258972452033805811718),(505,7121298997546895679614),(506,105565196566553),(507,140753260494974),(512,53330676260889),(516,122602459422793),(521,69822948237350),(535,468396903651024913),(540,866596112242148767599620784158),(541,38387195193896963911598121),(553,125907034874009),(554,6715425547392951681049),(556,1459221259950268420),(561,7969862727489610219665),(568,2555846084480677153567385814433798),(569,129207985578148),(570,6577152055),(571,1638599),(581,105565196312628),(585,121503283060772),(588,360328107062009881),(595,1153040265621274720),(596,1824016129241743426),(597,6936804533563036999813),(600,1917132),(606,4538362960727824130103),(608,59380540940341),(609,824251650742321176),(611,3837319124235667644433),(612,69825498636350),(613,8117468220120018092129),(614,8117468195930493427781),(616,105563317854232),(621,55617339958258088631001161),(623,29319771836854738878513156),(625,106115490029721),(626,9445723845628443492441),(627,108863933456486),(637,14027399264),(638,3578965623612878692358),(640,14026940512),(645,14623272696601147028767161335404470278),(649,129757741392034),(657,855784546662424678),(662,3578997135614385790996),(665,14564270176),(666,14563876960),(668,119310501748832),(673,32946549295694778917322758),(677,7121285485642058743836),(684,14832738400),(690,1076416942367760457),(697,633885753526385422555801624713),(698,129208187142246),(702,468430992672546863),(704,794701),(708,125907571646627),(711,3246874671996763054100),(713,436885452101181446),(715,1026930678283706420),(719,65591937322412338755010656),(720,9445732885817342951520),(721,8191345279406278180960),(722,9445732885817342558304),(723,9445732885816805687392),(725,9445723876418527690848),(728,436897548205547551),(729,869294787197820956),(737,8117540229332121067556),(740,3579064701703625629725),(746,60451899254852311010959384),(748,824258248953856148),(749,1071984266945306726),(759,3984793987736796372998),(771,851279839670779932),(773,12953460894),(774,131403519107230),(776,17248559200),(781,237704437217172632211934085126),(788,7121271958905895845984),(793,4685909880173521739782),(796,6899897518665293332504),(797,6913040437),(810,106115691372688),(813,11879653534),(815,7248191529),(817,12148088997),(824,106114751733918),(827,106114550341785),(828,118759403888793),(829,470474041341872926701439352935),(850,125906699329684),(871,1153027620096893081),(877,1751958535203815490),(880,14647012050793696116740),(882,1806001730732261442),(884,1841997538375368710),(885,9445602264932320272537),(887,3252489),(895,1805968741356404742),(899,1769972933713297474),(900,3252501),(904,3252503),(906,3350807),(911,869299193969320086),(918,3219755),(927,3252549),(930,15369412773),(935,1783483732595408962),(936,32040076413534073833144348),(938,1837526928123854914),(941,29139809837081),(957,109962035494984),(958,92369849450536),(969,311979932621640291905047756806),(980,125355198283876),(982,1071965574308085862),(988,55617339679014018328371236),(999,262470491963644309505084358662),(1001,14462819345579271913478),(1003,1031424932129742981),(1012,4362526767),(1017,127558718529717),(1026,396364600662482969),(1028,255037713424214246811702206489),(1030,215421515808933400127878594564),(1040,311980235037580650697946431494),(1042,534850550051491080441796223129),(1048,869299193969549478),(1063,8523726910),(1072,970583378695953333385852747782),(1077,262473817026188621641226010630),(1086,1031434826929086567),(1091,1026932878649893001),(1094,1648386740300103743),(1097,15772459177),(1102,262472608100382516163746652166),(1107,14610114065644726198278),(1109,10201342041),(1110,14462540113055049785350),(1111,2576128490155725788161253572739078),(1114,572009935274524700),(1115,54429986775078),(1117,262470491963644302907209203716),(1118,224307687669826),(1119,3578965623612878561286),(1120,15089733908562725355524),(1121,884795),(1122,32039854998554296940249104),(1124,3691421716),(1125,3959857188),(1127,77379960349964539975245969),(1129,69826371133527),(1130,3959857172),(1131,53330676531225),(1133,463904850171019305),(1136,3557179433),(1138,1941725),(1143,1053963821054165046),(1147,13423018073),(1148,4685936913316762279977),(1151,35737349365785),(1154,129757741818020),(1168,833265447134036008),(1171,1049448671051579432),(1175,8412440461270913384512),(1178,105563988983872),(1185,125907571646628),(1189,6980149316),(1191,15369576612),(1192,6913040420),(1193,846777897163497635),(1194,17614096549201299612075528564729053190),(1198,106114550341728),(1202,869298094457823328),(1203,15705120965),(1209,753723),(1212,1040485),(1220,29139474128901),(1222,869297544769233046),(1226,495452590436966473),(1227,1031445275444060308),(1229,827484),(1235,14647012061240331747334),(1238,129204898570342),(1240,7969898771131109802080),(1244,6899897525270080618520),(1245,753715),(1246,14647012061240600272902),(1251,824258248953856152),(1252,3837319124235667931153),(1256,1040492),(1258,15705350341),(1259,59380540940324),(1263,129208187396292),(1265,11073396786),(1267,6778593333),(1268,7121271974842505527324),(1269,262472306053458114634186244126),(1270,436887651258654745),(1272,262472306053458114634186244119),(1275,6789217063020538429468),(1278,9445602264932320223377),(1279,7121298997547969486944),(1280,59380608049188),(1281,3691397127),(1283,3959857193),(1284,486445941139406884),(1286,7416419872882147139732),(1287,468400752277266437),(1294,35738288889881),(1297,38387232132428803246161937),(1299,53330676416541),(1301,14966800539),(1303,103366442524825),(1304,4362412064),(1306,463926292795432998),(1307,391847256133091353),(1308,463904850170945558),(1310,3691421732),(1314,855785096552505513),(1322,1876169),(1325,8188076061),(1326,6510043165),(1333,6174449684),(1335,16040419490),(1336,9445602264933326987424),(1337,1040476),(1339,6174449705),(1341,62870636635070971071570060),(1344,3691421737),(1346,125355600289829),(1371,2576128491667288936085706539925510),(1374,1941733),(1381,486444289992597540),(1387,486445941139087396),(1393,423386749323370521),(1402,55617303037778584380014728),(1406,35737819144217),(1409,109961364119641),(1412,900819991233503286),(1415,463924643527991334),(1417,53330676359193),(1426,32439284391977),(1427,4685936917165052977193),(1432,4362584105),(1435,56628808589347),(1437,3579064689608527872017),(1443,128656552149046),(1448,128656552132660),(1452,3557105684),(1455,128656552230976),(1456,6980149284),(1459,69822948040727),(1462,128656552034344),(1468,4685869343927108313108),(1470,35738087710761),(1471,35738087579673),(1476,48380659310599),(1479,69823350923305),(1480,468400752277372933),(1481,53330676531229),(1484,396351403905458196),(1486,869298094457921700),(1491,9445602264933595349041),(1493,1076452127142633570),(1494,3246811620502199762961),(1498,32439284260889),(1500,468400752277348360),(1504,8052374124127189899089050991738886),(1505,3246955737339543060497),(1511,35736879570961),(1512,1630311),(1523,8449437547608025669768),(1525,104465954168871),(1530,58830852235305),(1534,7379512870086816366620),(1536,122601452789830),(1537,57181383442473),(1549,29140413816857),(1550,3246811622151735681029),(1557,53330676473887),(1559,102266796204086),(1564,463919145969852438),(1565,463918595274367001),(1579,103366240927781),(1585,436900846807261209),(1590,3556974611),(1597,110621361574202984026677284),(1598,3557105699),(1601,53330676359185),(1609,745501),(1610,794715),(1612,855787295844008087),(1619,119988322720108007177494534),(1629,3800425643785031442457),(1635,107),(1638,463922444571959369),(1646,8560158544446459527332),(1647,7379517376985113370756),(1648,827451),(1650,3557007379),(1651,7379553414028603498597),(1659,6174449700),(1663,827445),(1664,53329870954521),(1665,6778789917),(1666,6778445877),(1669,6980149301),(1670,876645),(1671,819747494782476325),(1672,1031427681110368419),(1678,8523620381),(1684,10403119255),(1685,846777347407552660),(1691,941305654743367768),(1692,680091924392255496),(1693,77380034159485221967626304),(1696,125907571744937),(1697,815244452360814616),(1701,572024229798068271),(1702,572024229798092847),(1710,30239120105491),(1717,680100174488068169),(1718,1810491),(1721,59380540940329),(1723,842274297670394025),(1735,69825498628125),(1741,125357748199465),(1742,32439150026777),(1746,6778789965),(1747,6913040425),(1749,7248551965),(1754,1031430429688012966),(1757,1810559),(1759,15571132580),(1760,3579064689608527888401),(1763,3800358068347996520473),(1765,1031427680908894356),(1768,827433),(1780,495233748711197223085636001940),(1789,54406347819577128927174708),(1800,328789163828871193),(1809,53330676359197),(1813,69825498644547),(1826,60480119693379),(1832,57177826205703),(1833,59380608049219),(1837,572013784035156041),(1838,69825498644487),(1840,3837386676580341112870),(1843,864790645600198720),(1845,102266796236867),(1850,396364600662204435),(1853,15839568073),(1858,1031445275443667077),(1868,688312495490894232518423412759),(1871,418884799030812742),(1894,6778749005),(1899,48384350609439),(1902,4501424438782214946858),(1906,129757741490309),(1908,102266795630643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471332 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a073cd6b00d5 0x5fc73a8235044a 0x1a6c0c888d51196 0x39c42681b7066e) (w 0x374506887b08de 0x742908cc7010e 0x1c3ea8033071e 0x208c43687b310be)) (q (w 0x2c4037806d0046 0x7dc195843e80df 0x21346bb8309026e 0x341c587d50462) (w 0x1ecc058806f056e 0x1b4011882310da 0x366c0a881b080df 0x217c00387d502d6))) (q (q (w 0x202c03680231046 0x169418480c48163 0x4d4137801d0216 0x15c03685350d9e) (w 0x2e9c14d40c58c22 0x184426830907de 0x9bc069887b140e 0x184406287d5026a)) (q (w 0x202c03680b100ae 0x2c60118823150a 0x21b43d9817910bd 0xc8a062c0b100de) (w 0x22ec1f7835117d6 0x3254321863d109a 0x274419b83390676 0x21b43d98d9b11c2)))) (q (q (q (w 0x1b41c68a851016 0x8c41180b1018a 0x232c42640d380de 0x182c32a843f0612) (w 0x55c0ae812500ea 0xe3400e80d30a6e 0x314542806d03e6 0x2c414380231046)) (q (w 0x8c411886d0f66 0x474177407580de 0x283423b887b09ce 0xcc1c7801d017e) (w 0x217c00387d501fa 0xd8c011882310da 0x2c6037807500da 0x259418481631099))) (q (q (w 0x208c43687b30162 0x2c603a806d0046 0x2fe058827d00dd 0x2fc42f800d050d) (w 0x1ecc03780750162 0x1b4011882310da 0x1be172821280db 0x107c5ac817719ed)) (q (w 0x217c54280758636 0x202c03680231046 0x61c092898c8163 0x2fe1c686cf041a) (w 0xadc05f875b0fa9 0x202c05882e3031e 0x2c603680231046 0x92062c3191361))))) (q (q (q (q (w 0x208c3d9806d00a2 0xb0a012c86d0046 0x24bc29a844708c6 0x38c07687d5072e) (w 0x2c403680231046 0xcb4464885f05c6 0x217c01188230162 0x169a012c839004a)) (q (w 0x5d40bf405185ca 0x39c42681b711aa 0xcc1c78525010e 0x208c03680070faa) (w 0x21ec01280b10046 0x4f46bb8100810f 0xe2c17182b7065a 0x2c4011808710be))) (q (q (w 0x9ec3d44087804a 0x26c45e88461009e 0x1f5403c8539007e 0x2c40118823000e) (w 0x257201fc087004a 0x1e615b838b148a 0x19c4043c2e50701 0xe2c171807907d2)) (q (w 0x9401f885f01a7 0x269c1d440258162 0x1534663803f8e9e 0x1ecc5398ce50aaa) (w 0x8c411806d10da 0x15341354025804a 0x2c6672834d0aaa 0x29e15480a70445)))) (q (q (q (w 0x154c0118a771045 0x376405806d004a 0x29ac07fc0f109bd 0x4062a98c9519ca) (w 0x20e2086c2cb065d 0x943d9886d0b26 0x3c4160411d90be 0x3394535841f1726)) (q (w 0x1f5408e80330a42 0x1ecc42f800703aa 0x154c011882310da 0xce06e806d004a) (w 0x27f4375810d0165 0x25c0c382a90572 0x208c0368d010faa 0xcc06e80250046))) (q (q (w 0x8e03680251a3a 0x28aa012c0bb04dd 0xb9400980b3021a 0x16ac2d280370a02) (w 0x7429a810b04de 0x4e07e80bb026a 0x8a019cacb10a9 0x6945b040379ba2)) (q (w 0xc0688361043e 0x1ff43e080070fee 0x4e0118013006e 0x1ba036c2cf0789) (w 0x48c1da406f815a 0x3b3204bc343055a 0x156428840ad8aaa 0x37629984b112ce)))))) (q (q (q (q (q (w 0x4763e281730f8d 0x2802091cc9304a1 0x526001810318ae 0xf3c20d83250221) (w 0x5243e081cd100e 0x4c0d28d0b0fee 0x8c32080370ffa 0x24841ac40138176)) (q (w 0x5b41ab411181f6 0x13c0cc88548293 0x2ec2fa85f70c06 0x13c2ba8d3a82ab) (w 0x341440a4157829a 0x4c29a80230cf2 0x1bc1a0415d9056 0x4cc052819c82c7))) (q (q (w 0x4c29a815d027e 0x2d7c1588680814b 0x399c1b0413391ca 0x7a41a0413f8c0e) (w 0x576027826f09f6 0x146c32d846f02ad 0x1eb20abc56305ca 0x20141b9846f04aa)) (q (w 0xc940ab82e7078e 0x45c294885508ee 0x8b400a415790b6 0x198c23089670166) (w 0x9bc28881e903f2 0x205406881570a66 0x1f2400980231a0a 0x2ec09a80a51056)))) (q (q (q (w 0x4ce2ac813282db 0x5bc03b80c502b1 0x4cc13785a105ca 0x55c299861d09f6) (w 0x20ac3e480130046 0x1de05d816d014a 0x1ae0358d29012d 0x8dc01989d702b9)) (q (w 0x4c1cf8641026a 0xce05d802300ee 0xc9c32481330309 0x5544d684fb040a) (w 0x2b5c4eb88550bea 0x4c11b830d13ce 0x25e011864100ee 0xe1c1bf806b044d))) (q (q (w 0x2940098097102a 0xce05d803300ee 0x522035c4fb02c5 0x210a03bc477016e) (w 0x15d40e1409799c2 0x8a052c04f029a 0xd8c02080b79a0a 0x4ce1698012818b)) (q (w 0x1ac03bc077105d 0x342c4a88603009e 0x31415580bb046e 0xcc00980230266) (w 0x280431c87c680d7 0x19043e68603075a 0x7a41588340818b 0x4ce27d826f01ba))))) (q (q (q (q (w 0x2ec09a80d1018a 0x7440e08954818b 0x6cc0c9854d0d2e 0x1f2c35780ad0d52) (w 0x10406286410f02 0xcc0098363016e 0x176a056c06b0046 0x18ec2fa80b7809e)) (q (w 0x1ac05687c51a16 0x1f1426180230026 0x1ae009806b015a 0x331c729818b1295) (w 0x190435486991336 0xa940a383e4815b 0x180c1ab80a5012e 0x11dc05d80ad0bee))) (q (q (w 0x1c01180130916 0x20c01240978066 0x198c2308015045a 0x25c29980dd0a22) (w 0x4c245813501a2 0x292012c033000e 0x1a344328869132a 0x331c35481b307e2)) (q (w 0xc5c18f8afd1712 0x8ec23b841f0626 0x168204bc0bb039a 0x2a41a088e505ca) (w 0x2a627d80bb009e 0x2a42fb8e530369 0x9404b847b0a66 0x1ac01180130c82)))) (q (q (q (w 0x14cc05440258066 0x4c05685f70b2e 0xcc03580070046 0x20bc1a18842812f) (w 0x2b42fb8603009e 0x2b605d86411186 0x2ec06881350265 0x4c0118097015a)) (q (w 0x3b5c3c94097804a 0xc7c50e8ce1103e 0x1e3403f88ff062e 0x21da056c0070256) (w 0x67c05285170422 0x28745c487930346 0x230c1898317063e 0x73411d8477083e))) (q (q (w 0x20b2052c0bb0c82 0x25440da821f138e 0x11ec29980a90bee 0xcc01280ad014a) (w 0x1ac09580230026 0xe457a4013812e 0xeec01a84431bd2 0x15c07d839306b2)) (q (w 0x12444434025860a 0x42c2d58629098a 0x15c29a801d071a 0x25742224033826a) (w 0xb8c15b80be806b 0x1ae28080ae8073 0xb0a04bc2e3042d 0x80417182c900d6))))))) (q (q (q (q (q (q (w 0x129c1fb8b6c80d7 0x182c29a806a814b 0x2a6009806b8592 0x50408d854102c9) (w 0x2c941b783a70232 0x1f44057851d1412 0x140430580ab0ac6 0x1f1c19e869b019e)) (q (w 0x2d405487cb0f02 0xf1c15c82c90586 0x8bc302864105c6 0x2b600980570046) (w 0x25e05680970025 0x2fd42e2854d10d5 0x81c07987cd0232 0x1f4428e8d73014e))) (q (q (w 0x2ac47285630b56 0x33c30585010d0e 0x80c05487810f8e 0xb8c15c82c90586) (w 0x8bc30286410026 0x139204bc0970046 0x275c1f540ad8a8e 0x1904009822f012e)) (q (w 0x34143fb40978046 0xe4c0018068816b 0x25c3e08201016a 0x1a600982e30046) (w 0xdda04bc2b111dd 0x2fe4ae80b58566 0x8a012c0251021 0x28d440f40c58466)))) (q (q (q (w 0x954037804f1032 0xc1408a820d00ce 0x314012838d0886 0x4c100806905c6) (w 0x42012c0a90046 0x83403382e50ce6 0x204429a8393011e 0x32c08186288023)) (q (w 0x1c7c18081250166 0xe3401c84471062 0x2a401282330022 0x80403482e30046) (w 0xe401940118026 0xadc1c684430006 0xb8c10080110ff2 0x1f02008c0690026))) (q (q (w 0x369c02740258466 0x111c30582e505ce 0x1f0c1c280bf05c6 0x1f043e282b7004a) (w 0x4c17180230022 0x28dc403401180d2 0xadc1884025867a 0xce00983c70572)) (q (w 0x95416688b7105d 0x300c0538477010a 0x8bc30286411ae6 0x182c15b82af078e) (w 0x182c05540398592 0xe46b98501009e 0xb8c16482c30406 0x35cc1f540398c82))))) (q (q (q (q (w 0x8c00980390c82 0x19e05683c28073 0x54a01cc0390021 0x201a034c5f50bee) (w 0x852037c5630442 0xc9425986990d2e 0xac44038b6d0d5a 0x275c11c85a70a8e)) (q (w 0xc22286730b7a 0xacc4ae8d050fee 0xb9c02785ad0c82 0x13c0a882e300de) (w 0xb8c037803305ce 0x4c2019c0230026 0x1a456b406f8006 0x13a034c2e50c16))) (q (q (w 0x8dc03482e713ae 0x1fe415b806f0fee 0x8c32080390066 0x46008801305c6) (w 0xbb2019c2b30771 0x34143e1403985c6 0xe5c1c882b70f8a 0x341447280c2809f)) (q (w 0x105406385010d0e 0x80c164867105c6 0xe4415b82af0586 0x8c00980110842) (w 0x30c7748c1a80d3 0x1a4280868711ca 0x8c1718391009e 0x4416486710572)))) (q (q (q (w 0xadc15782c30406 0x1304061404f8026 0xb0c10182e303a6 0x8c1dd81350c82) (w 0x4402782c90ce2 0x2122027c01305c6 0x1a3c34d8c2f146e 0x91426a809280d3)) (q (w 0x1f42037c67114f6 0x1a435440858baa 0x2bc28e806f010a 0x74c28083b90d0e) (w 0x158c157804f0c82 0xae41e3802305c6 0x441648671056e 0x13e00982c30406))) (q (q (w 0x2ac2d382b10575 0x19c4101804f0a02 0x4c17182c90586 0xb9401c404f8022) (w 0x19c03f40398ce2 0x2b8c40f40678c82 0x8dc3e188110ac6 0xbb4034c64113ae)) (q (w 0xb8c0eb839703a6 0x25740198b0880df 0x1bc03f80671a0a 0x19e17181d7072e) (w 0xcc17388f700d1 0x19c09e89ff0566 0xcb40e982e303ae 0x204c23a88108067)))))) (q (q (q (q (q (w 0x74c2d689d7046e 0x13c32083910066 0xce01180130022 0xcb4019832f0279) (w 0x13c008801305c6 0x1e401c83e88067 0x4c02780330716 0x154c07940118022)) (q (w 0x443fe80230c0a 0x1fda009c011005e 0x1ffc0b840338782 0x124c2e140398f12) (w 0x19046858ce70a6e 0xe43fd82ad046e 0x8c3e087f70066 0x1fe2019c011006e))) (q (q (w 0xc0818d2b0b26 0x1ffc3c487c10066 0x4e0088013006e 0xac1ae840101a1) (w 0x1ff400387f70006 0x44009812b006e 0xce18184b08027 0x3444dc85d90239)) (q (w 0x8542de40378f96 0x13e0a680b68073 0x9fa00bc0170081 0x350c01b406781f6) (w 0x1904461813e806f 0x8c67f881501a2 0x33fc00b40698026 0x4c011806900ce)))) (q (q (q (w 0x1be682848a80cf 0x1e63e189e70f99 0x10440c8211009d 0x1bc03c800703b6) (w 0x1f1400388108083 0x1a5c2a7803880f3 0x1aa435782390d32 0x13c2d685f712a2)) (q (w 0x1bc020847b00f2 0x27b43e540398c82 0x1a3c501889d089a 0x32546d28d0d0d52) (w 0x151c26640418c82 0x13e301899b1296 0x34402782a1105d 0xe1c461836a809f))) (q (q (w 0x1e4a037c3490f8a 0x148c3c888350b62 0x107c1e38317063e 0x1bc0ed88d71186) (w 0x8544a5406f9156 0x8e434c86970a9e 0x19044a886a90d5e 0x13c23d806f0bee)) (q (w 0x19c32080390082 0x4c008802300d2 0x4e00880231a06 0x19dc1f9820f0165) (w 0x2d401cc38d056e 0xc1427140418552 0xb2401d82c2809f 0x19e19484468077))))) (q (q (q (q (w 0xc246828ce11051 0xaa4681800d04da 0x9b4184881280d3 0xaa40348d0319c2) (w 0x1a468587f680d3 0x440118da70bee 0x7ac22140698026 0x1a201dc03b0882)) (q (w 0x442037c0130666 0x190468189d7043e 0x44011806f0006 0x369c0348013082a) (w 0x6b406a40698046 0xc24086844505da 0x1832037c2a90572 0xbb42218441035a))) (q (q (w 0x1e615c83090172 0x53a042c32d00dd 0x94c0b481370ce2 0x1fda047c38b1aee) (w 0x33841178813010a 0x8c31d89511a06 0xb0a049c0130022 0xc14220844903ee)) (q (w 0xb0c0f38442814f 0xe44053832b0ce2 0x33844fb40a7860a 0x5f2054c0a70056) (w 0xcb41c88cdd1756 0xaa468180a88157 0x24c03480130022 0x1a60118da70046)))) (q (q (q (w 0x42049c1e701a9 0x460098069052a 0xc20a8921145d 0xc1409880c68027) (w 0x153c0384069882a 0x204c2b1808080e3 0xaa401d40a998c6 0x2b61c8802a8077)) (q (w 0x11141d881690c15 0x8c4bc8010815f 0x8e72d881e8023 0x2ce41282f90b49) (w 0x18441c8832d0775 0x2de00b8814816b 0x213a009c3330025 0x32ec40f40bf8c96))) (q (q (w 0x29cc47f82d88187 0x32e2378834818b 0x213a06ac0c11839 0x1f3a06ec3e10c9e) (w 0x22ea079cbad16f2 0x2042072c0e501d6 0x3ae4f487f90722 0x1fe2085c2911081)) (q (w 0x16e4008410d8252 0x46652a80108223 0xc1408dc6a50021 0x1e5445f411d81a2) (w 0x42092c8c3107e 0xc08d412988a6 0x4ce0a3811a8263 0x4209bc2bf0021)))))))) (q (q (q (q (q (q (q (w 0xc5ce813d85ae 0x50622f8010827f 0x420a4c6190021 0x1744008414d8ba6) (w 0x5462e68010829f 0x420a9c5cb0021 0x1194008415588d2 0x566323801082af)) (q (w 0x420aec11108b1 0x90400841638c2e 0x5a6124801082cb 0x420b6c2470021) (w 0x1914008416f847e 0x5ce088892682e3 0x420bacd110021 0x275400841779b6a))) (q (q (w 0x6264828010830b 0x420c5ce7b0021 0x3a1400840df81be 0x1ee03d8010831f) (w 0x420c8cd410021 0x2f9c0084193919e 0x6763a280108333 0x420cfcee50021)) (q (w 0x265c00841a5957a 0x6b64a780108353 0x420d8c7d70021 0x277c00841b59126) (w 0x70e43e8010836f 0x420e9c7f30021 0x144c00841d79286 0x60e0c1801083c7)))) (q (q (q (w 0x420f2cdbf0021 0x44417d41e78452 0x7a62c480108223 0x42025c04b0021) (w 0x4ec00841eb85ea 0x24604880108277 0x420f6c1f50021 0x99400841ef9b96)) (q (w 0x7d6239801083e3 0x52007c00f0021 0x344099401182ca 0x6c4008815e8267) (w 0x77664a81dc83ef 0x5bc0fcc16d0029 0x1824030848483f7 0x55408384ca83fb))) (q (q (w 0x325408881fc820f 0x1e243d0863d0c86 0x18cc4e880490002 0x7fe08c823a8003) (w 0x1134432823b03f9 0x331c0c042038896 0x2743c48a770a9e 0x11402480950136)) (q (w 0x12629781dd192a 0x63c1858cdf0191 0x26e20a854a812b 0x5d43be813d0955) (w 0x230c409409d8006 0xfbc18480ae8193 0x7a40fc81d68303 0x11344f6882c83af))))) (q (q (q (q (w 0x20820f4c21b03ba 0x370451c856b05fa 0x97c02a81170212 0x1f0c3fb881f0062) (w 0x42609b88110f1a 0x1f1408bca810f81 0x204a084c10903d2 0x4dc40887f70062)) (q (w 0xc2433d825283d3 0xc2404741f9826e 0x10dc057408f87de 0x1bc15482b9015f) (w 0x62c0db81ea840b 0x58c0a08537003a 0x10fc0dd860a8317 0xec0f983ef05fe))) (q (q (w 0x81401d41b7871a 0xaa4033403b8612 0xe615b838d0072 0x14cc09a80d10351) (w 0x6a60ef813680cf 0xba20a8c63702a1 0xedc15c83af14de 0x3394135834c8377)) (q (w 0x7ae187804c83bf 0x542070c0e1034d 0xd2c4e881a7843e 0x347407a81490b66) (w 0x45e0248116840b 0x432024c04906e9 0x81407a85b311c2 0x8c40c40f59a3a)))) (q (q (q (w 0x43609b81190047 0x1f3443287a103b9 0x210431987c6840b 0xd5411887d0840f) (w 0x23c3d58207066e 0x3408682051cb6 0x347409b80f50232 0x206403f8dfa801b)) (q (w 0x52047c1370232 0x396c3e84107820e 0x81409b8e2b0002 0x23c00681191606) (w 0x8e01181368003 0x1c1c2648a230505 0x15242a7863d0c9e 0x29cc4e888d30a42))) (q (q (w 0x1e8440088770456 0x4dc08c827510ca 0x212418481b6811f 0x4dc72d83a5140e) (w 0x8c0478e5b1b1e 0x3d400081370232 0x333409b4001801a 0x8e68087c0801b)) (q (w 0x1f0c1548a5d0151 0xf6c131836c811f 0x32ec21c81d90f9e 0x1c1c007876509d6) (w 0x325466386370c86 0x204c064833d176a 0x1f0c3c68817010a 0x4dc15481191032)))))) (q (q (q (q (q (w 0x420a88110212 0x5fa054c1191606 0x137c3e380d981b2 0x3d664a810b03ba) (w 0x21404d87ff022d 0x23841a6823501ea 0x410d85b30696 0x1f2c07f40858152)) (q (w 0x154c64a8ce514d6 0x214047821b1a02 0x21608c8b030002 0xcb4223811f0125) (w 0x24e08c838b0292 0x1bc18480af00f1 0x34e2037c2a9056e 0x114424483830b0a))) (q (q (w 0x82459d81ae80f3 0x38c03c84ca8137 0x151c12a825d0136 0x190c64a86ab07ba) (w 0x204c064869b0c7a 0x24c3fb806100de 0x20643e185fd0552 0x46458188170f1a)) (q (w 0x4dc0008085056e 0x24c085804880f3 0x415b82a900de 0x34da024c08500f2) (w 0x18dc1c0800f0ac6 0x154c53b86af0046 0x214024808f0552 0x8e00081191606)))) (q (q (q (w 0x111c0be82b100e5 0x4641cb8149065a 0x7a2024c1370552 0x1be0f980490076) (w 0x8d426f80d90ff5 0x42c64a88e1069a 0x12401d821b0696 0xee03785b303e6)) (q (w 0x1240be82b30ced 0x4641cb8149065a 0x236a024c1370552 0x1fdc037c055111a) (w 0x190c38387710092 0x325466386af1376 0xec40b88110aa6 0x1ffc26f4073826e))) (q (q (w 0x26ec07880e911c2 0x154c535821b192a 0x401d80730092 0x401180410046) (w 0x8e0c2814c8003 0x7e201dc46f100d 0x68c4f54041856e 0x192c35b86b90a7a)) (q (w 0x331c25f86370d06 0x12634a86ab13a2 0x4dc1cd817104f1 0x184408c813b12ca) (w 0x524196804880e7 0x43088869100e 0x1e60e58bc28093 0x7d403e817b0099))))) (q (q (q (q (w 0xd32026c13702aa 0x20bc07689950d22 0x2042042c1370f8a 0x23dc40c87c31976) (w 0x1d42047c1370232 0x23241aa822504a2 0x331c5398335147a 0x1d42049c9d10c86)) (q (w 0x15bc049882d010a 0x190c341864b0d6e 0x27445398cc70c6e 0x46434a808f0436) (w 0x52419680730c22 0x3b40ef40738002 0x190c74f8751010b 0x274423786ab0c7a))) (q (q (w 0x1e243ff87c10d2a 0x403987f71002 0x4dc08c804911ee 0x27fc1e3805c80e7) (w 0x1fdc010832d0d2a 0x2fc3414021826e 0x27fc1e389d10c6e 0x18440a4832d072e)) (q (w 0x454050814c811f 0x1954194867f08a2 0x13ac280859f0902 0xbbc2b185a50b4e) (w 0x18dc04987f9071a 0x29cc2a38e9f13a2 0x20043c4852508de 0x80408c808f04ea)))) (q (q (q (w 0x1cc09b80210c22 0x1f2a010c0010092 0x1d6c2d940498406 0x18440c040738f8a) (w 0x48c424808f80ae 0x18f4321833900e6 0x281c1a5804306a2 0x207c115865f1502)) (q (w 0x8402485ff0002 0x22d2049c1370232 0x45398e9f0092 0x23dc010881908de) (w 0x26e09b81190126 0x1c1c60e87590181 0x26c16f8cc71176 0xf7453982591d3e))) (q (q (w 0x18424c81fd096a 0x1e3440c87c308de 0x1242ff86950002 0x46404988f70042) (w 0x23c421409b826e 0x48c3a88e9f08de 0x190c3558c7d00e6 0xd2c02183510c7a)) (q (w 0x8ac32f8a81140e 0x17fc34a80010136 0x24c47b80210092 0x1e82047c1370232) (w 0x11609b80451872 0x207c21d8691161d 0x46440c881104be 0x95408a4093826e))))))) (q (q (q (q (q (q (w 0x207c02e82a7078e 0x46440c86950126 0x17c14c405d826e 0x4dc12f87d3063a) (w 0x11bc29282d880bf 0xc24424810b1086 0x184408c85b30d9e 0xe340594093826e)) (q (w 0x24c091882d0a6a 0x18f410081190c22 0x151c19c89d10c86 0x281c1a8804314e6) (w 0x174115834b1502 0x409b85ff050a 0x2062010c08f0042 0x34c40881190186))) (q (q (w 0x1fc3e181370fee 0x12c2021c0010042 0x28f402ec21f03ea 0xcb41718091011f) (w 0x1a24472805a8127 0x3e1618501001e 0x8408c8093105d 0x1741a5405b8002)) (q (w 0xb8c0a4832d0122 0xb8c007405d8b66 0x8d414e400f865a 0xd341a886910672) (w 0x20d463680ed08de 0x86c04787c5105a 0x16c02e81370bfa 0xb8c0a480910086)))) (q (q (q (w 0x34c19680010042 0x201a02dc0210002 0x20043fc805d9976 0x16c3e0811911ee) (w 0x15141d5408f826e 0x1ab445e82db05de 0x894460819b05b2 0x1a6c46a88cb01de)) (q (w 0x1e2402087fb066e 0x201c2378c6d0ffe 0x20043e088f704ea 0xd0a020c1370232) (w 0x1fec049c6910aca 0x1040768d9d069a 0x20043e0808f100e 0x84171804300b6))) (q (q (w 0x10609b81190002 0x4dc40c84550f85 0x2a0403988e08087 0x10e08c80410086) (w 0x169c02dc5630019 0x46440c82e3026a 0x1264275881f00ae 0x8447b881f08de)) (q (w 0x1f0c08c88190002 0x61c01a4073826e 0xb8c17380810566 0x46440c805b056e) (w 0x23043a0815c806b 0xd41898a0f1772 0xb7c1a78499096a 0x184039881f08de))))) (q (q (q (q (w 0x1243c688190f86 0x46447b80410bfe 0x4dc01080010086 0x212425f815a806b) (w 0x210c66389bb0d52 0x2384347818106ea 0x12414282e3140e 0x10409b80570232)) (q (w 0xd401080430002 0x192c4ca87d080af 0x1f341ba86910686 0x4dc142875b11c2) (w 0x104021803500ae 0x464000802105c6 0xcb400780d6806b 0x10610082850292))) (q (q (w 0xdb41e3840905cd 0x11bc292851906d2 0x207c021c1370bfa 0x1043fb825f019e) (w 0x204408c881905c6 0x3c5384041826e 0x8041718149072e 0xb8c29a80a480af)) (q (w 0x15c0358a810402 0x188463d405b8082 0x26f45a389950ee6 0x238429a84a70d22) (w 0x1ae09b882d0f22 0x20d403585b311c1 0x16c41787f91a1e 0xb8c08c805704ea)))) (q (q (q (w 0x8409b80410402 0xe2020c001006a 0x8401a80410402 0x254c5fe40018002) (w 0xc1408c839107ce 0x152403840218002 0x154326802714e6 0x20043d0886504ea)) (q (w 0x9e09b81190042 0x5d41ac81690ef5 0x9c3e6839301f6 0x34740008119060a) (w 0xd6a013c119105e 0xd60008305027a 0xe600080ad1a3a 0xe4009c0130001))) (q (q (w 0x218401e89b88073 0x1c1c1ee87810f8e 0x193c32685490a9e 0xc402a804914e6) (w 0x9c30086950232 0xc1420a80c704be 0x347409b80390002 0x1a5452d8001009e)) (q (w 0x4640108800804f 0x2d4130805c8043 0x1f0409b80210002 0x41a480eb016a) (w 0xf9c04e4039804e 0xc1401c839301f6 0x95420940398002 0x20040f881771086)))))) (q (q (q (q (q (w 0x352a01ec0010232 0x1e42c786e90fa6 0x38c08d4041826e 0x153438387550082) (w 0x1aa435584bf0c7a 0x1e243ff87c104c2 0x1a5400081f1076e 0x1340a640398072)) (q (w 0x10631b81930d06 0xcb4026c0910961 0x198c0a4804f83ea 0x15e01386110002) (w 0x1f043fd83df0049 0x9601e803900ae 0x52419680410d51 0x943fc86630722))) (q (q (w 0x184434a80010232 0x7ac09b4025804e 0x4e00980248073 0x28e459388f913e1) (w 0x961ee878100be 0x1ba201ec11d0001 0x35745e0831d0226 0x4dc12f87a10f9a)) (q (w 0x22f43a78707004a 0x1aa45398c93097e 0x97c02a864f0c9a 0x1242ff80270d2a) (w 0x4dc01e80130232 0x2eb40df86e8804b 0x155445e80e50412 0x331c649825d04b2)))) (q (q (q (w 0x1f141ee8a7313a2 0x94584882f0f22 0x4642ff8049007a 0x4e09b80130d2a) (w 0x18dc0dc819f0021 0x4c00086950d52 0x20040f888428023 0x8452e80010232)) (q (w 0x2ac3468a5a8027 0x46433180a70292 0x4dc00882a90002 0x1fec52e80348043) (w 0x8400181750376 0x405680130bfa 0x4e09b80110552 0xe4408c857307cd))) (q (q (w 0x198c02740218002 0xaa4000880102e6 0x109400740258232 0x41c881990042) (w 0xd7a007c2a9065a 0x66400784470296 0x198c1c88149065a 0x3e15480010232)) (q (w 0x3c3e0805d026d 0x46400988f7004a 0xaa405c40138022 0x2022010c1191086) (w 0x371c17983dd0d1e 0x4dc12f85ff00aa 0x8415480430fa2 0x192c12f80110062))))) (q (q (q (q (w 0x464009804900aa 0x296c0074013826e 0x3ac3fc81f1185e 0x4c00880010692) (w 0xedc0f781ba801f 0x2974296882901c6 0xaa40348119105e 0x352010c0110002)) (q (w 0x324c36d81110eae 0xb12012c4b5198e 0xacc04b800d12ba 0x46441a82a9105e) (w 0x5c45a340278022 0xb24305868702b2 0x9c17480110552 0x20d4237849909d6))) (q (q (w 0x1f1400882a90042 0x464009882f1612 0x2007c137001e 0x3e00780118252) (w 0x1f2009cd1d0079 0xe40168689019a 0xcb40a481990542 0x46433181f502ee)) (q (w 0x86000800f070a 0x664150814b088d 0x3c1c28119065a 0x22c0a240278002) (w 0x1a4013827514b6 0x9541b181190552 0x3c00982b71062 0x3ca009c1370002)))) (q (q (q (w 0x2cdc06e8027994e 0x153425f863d0e9e 0x210c4008a731186 0xde4308818d0042) (w 0x21943d087cd0476 0x400783850232 0x1842016c1370026 0x3a6404440318026)) (q (w 0xa9c587871516ce 0x1f1c3e888bd1872 0x1a541b183dd0286 0x153409f8013031a) (w 0xe1453989d10042 0x401685fd001e 0xd609b803d0062 0x1f4443480270e9d))) (q (q (w 0x97412c84db1092 0x331c01a804704aa 0x634539854d0aaa 0xe14010813f0026) (w 0xc4000802d007a 0x46447b8137001e 0xb8c04381268043 0x41c282b706fa)) (q (w 0x440108013001e 0x206400388548003 0x77440a400f8002 0x4600088530f32) (w 0x1c40b878d02f1 0x4e00084d10022 0x11bc74f808505b1 0x29cc663864307ea))))))))) (q (q (q (q (q (q (q (w 0x214c3cc881513a2 0x46411d800f0bfa 0x3332010c001026e 0x11bc062831f156e) (w 0x331c354864307ea 0x1c6a688170f1a 0x3c2fe86950042 0x134400981190476)) (q (w 0x22d2007c001026e 0x181c1b04013804a 0x344150882b051a 0x3474000866310a6) (w 0x8468e802e8043 0x39aa010c001001e 0xa841b08179028e 0x5e2012c0d10cc6))) (q (q (w 0x2e240128b130ffe 0x3c01081db0802 0x8600084d10a5e 0x524331815113a1) (w 0x3a7c0094025801e 0x216c237834f0932 0x943fe806114e6 0x8ec42988550bfa)) (q (w 0x4dc26880210232 0x3441eb40138002 0x20040828806804f 0x2122016c1370ffe) (w 0x2e3c06d8843199a 0x4cc0168a310092 0x27443218cc714e6 0x4dc268823b04ea)))) (q (q (q (w 0x1ffc13440318002 0x2874649841f1712 0x190c01881cd1462 0x8ec012800f13a2) (w 0x4c26880210232 0x39c41f400f8002 0x18dc01381248027 0x198c150882b0046)) (q (w 0x214c00880d10306 0xbc0a480010f92 0x18dc0f340118002 0x10ba010c5530d5e) (w 0x504462814d043e 0x4e2011c47b02c6 0x2154030834f00a6 0x1c1c08887650046))) (q (q (w 0x1a5c31b864318c6 0x32542c68c1d0d5e 0x14bc429855314b6 0x843fe85ff039e) (w 0xb42010c001026e 0x8400840238432 0x46000800f0f92 0x142010cc3b026d)) (q (w 0x1a2c193865b0106 0x54c228848109d6 0x216c23785fd0176 0x4dc09a811910aa) (w 0x8ec0a481a50002 0x400787c90232 0xe845038012804b 0x43fe800f102a))))) (q (q (q (q (w 0x199400d4013826e 0xbbc0ce8563029e 0x4c068851103a6 0x943fe81fd08a2) (w 0x84415846f026a 0x46411d885510b6 0x3c3e480110176 0x20fa009c001026e)) (q (w 0x3b46ce834d0126 0x3e200dc001026e 0x5a449a40258002 0x694000814f02ca) (w 0x943fe81fd08a2 0x20ac009801b102a 0x215442d846f0042 0x4405d81190476))) (q (q (w 0x4dc00087c9001e 0x4e15883b28023 0x132a00dcc990351 0x151c07181d7030a) (w 0x6d43c983ed1732 0x71c3fb8317063e 0x122c64a8a31083e 0x76c46b88170f1a)) (q (w 0x4400780070a5e 0x278c0fa40218002 0x962a380331376 0x94083816f03c9) (w 0x843e1814903ae 0x1f041158018804b 0x3c01087c3004a 0x4043e140198022)))) (q (q (q (w 0x6420087cb0f02 0x190c0d040198022 0xb6435586af0d32 0x20642fe881f08de) (w 0x205c03f8119198e 0x8609b8019001e 0x26ec535850b0695 0x1f442378cc705b2)) (q (w 0x46447b87cd0bfa 0x8400387cb0f02 0x8609b80190022 0x207c176846f1801) (w 0x2ec50e8819078e 0x3c003807f0232 0x4dc01080110032 0x1abc07882f6800f))) (q (q (w 0x6667286ab14d6 0x331c00c8555007d 0x1e043e18ce51926 0x1e01080070f96) (w 0x86003813d0359 0x55c00381830961 0xc015835c804b 0x151c01084cb004a)) (q (w 0x107c18b831f07da 0x3c46b8c951462 0x1c00881db01a2 0x75c0e9807a8043) (w 0x4dc003816317a2 0x1c01b8010804b 0x48407b80e0804f 0x11bc02c81670d22)))))) (q (q (q (q (q (w 0x1c4438d8b7d0afa 0x1f3c24084890e12 0x153c2c282770dca 0x1e043e580070692) (w 0xae09b80110392 0x1a3434d857d0f25 0x13340154031826e 0x72401886ab0a8e)) (q (w 0x28c464184fd1662 0x17f466380270f82 0x9458187cd192a 0x1c0688011001e) (w 0x4dc01087810f96 0x8420080108043 0x28c40c887c0804b 0x94008802103aa))) (q (q (w 0x17243e7402b800e 0x1a5c18b831f09da 0x325420f858d1726 0xac58187cd14b6) (w 0x1e043e581d50aa6 0x860088021004a 0x20ba012c1830099 0x132015c843075a)) (q (w 0x3c05d84190626 0x32ec42440338022 0x4dc00880330792 0x20d408286aa8067) (w 0x4dc2fe882d185e 0x60c0a48032806b 0xa840158035000e 0x19c47b8cc701a2)))) (q (q (q (w 0x4400380210266 0xb44b987fa8057 0x4ba016c13704ea 0x2cdc3558643101a) (w 0x21dc34d88c316fa 0x2f3c5188cc71086 0x3b7445e4033826e 0xd1446186ab058e)) (q (w 0x1b843c980310e5a 0x97c45388ad0dd2 0x371c1338bb9008e 0x71401980611c22) (w 0x28c45988a0f179e 0x9d401680490636 0x19c47b8cc70056 0x1c0108133001e))) (q (q (w 0x92015c1370022 0x107c18980070292 0x440e6800f0176 0x150a012c0210056) (w 0x6c3fd88c316fe 0xc3ff81b30ff2 0x2e2464983c7004a 0x107c18b831f143a)) (q (w 0x7345188021000e 0xe0ff80110056 0x654263857d03c1 0x1aac5188b310d1a) (w 0x331c01382d90f82 0x1f343e8846f0bfa 0x443e587810232 0x6e09b80030042))))) (q (q (q (q (w 0x1f3c25e85550d55 0x1fa40e081d10c36 0x4dc6498cc70366 0x1e0d58006804b) (w 0x1aac2aa80a30019 0x2cc419081c10062 0x1f1400387c11462 0x1f4400d8c93004a)) (q (w 0x331c08c87cd0bfa 0x843c087cb001e 0xe09b80110006 0xe001811911ed) (w 0x396c42d40078256 0xc3fe81c310aa 0x5e2006c001026e 0x360068e2b1cba))) (q (q (w 0x232411a8e7509bd 0x18dc0f1400f947a 0x12c073883f1186 0x11bc007882b071e) (w 0x21543cc885310b6 0x400187fd0386 0x3440a8c95026e 0x164c03b400f8002)) (q (w 0x4600188650f42 0x5843d58869003d 0x27241f8401b8006 0x1fa42c9844b1c8a) (w 0x4dc23785fd1856 0x18c11a8988803f 0x572010c007090a 0x1cfc37780210052)))) (q (q (q (w 0x112c227833e8043 0x8413b80050016 0x6c2378045003e 0x2dc00885fd0b02) (w 0x4dc6638c950316 0x160008003000e 0x160413b803b0041 0x1fdc13a88010ffe)) (q (w 0x4dc0c58cc7000a 0x16007800d0006 0x400180170fed 0xd2c16e8daa801b) (w 0x3452d8a270d1e 0x21da002c00f000a 0xc29585210386 0x142908807026e))) (q (q (w 0x3e18d812c800b 0x1f3c237825d1cc1 0x205c3c68819103e 0x325466381c9001e) (w 0x28c459885811906 0x17fc142818b005e 0x3e0018001026e 0x388c2a98a771029)) (q (w 0x160008005001e 0x3e001839503d9 0xc00281030261 0xc0028103001e) (w 0x5e03781368023 0x6c40af81651269 0x1ddc00b801b9056 0x34744dd86430952))))))) (q (q (q (q (q (w 0x214c3578cc7192a 0xc000808d0aa6 0xc00880050206 0x1940af80ca802f) (w 0xa4c5c885e9043e 0x1f3c133825d05fa 0x1c09b80030206 0x2cc413b84fd0dde)) (q (w 0x32546638c830b02 0xc6c7288a310392 0xd52003c1370bfe 0xfc437f8b8f068e) (w 0x39140a1857d04be 0x1c004800b089e 0x320c66381c91ca2 0xd2418d8b311462))) (q (q (w 0x4400b81370bfe 0x89451e4005800a 0x232431e86430246 0x5b449a40078bde) (w 0x2600087fd02de 0x24005c14903c9 0x252004c0010ffa 0xc0028535026a)) (q (w 0xe641428363000e 0xa143cc885306c6 0x408c88150012 0x155412881de800f) (w 0x168c539856f01fa 0xbbc27585630026 0x11440c284810c42 0x149400285350a22)))) (q (q (q (w 0x46001813708de 0x142431a8023029d 0x2ec158834300da 0x23942ac8a7316be) (w 0x216c63e80110a8e 0x46442a80071056 0x242ff879910a6 0x4dc0008005102a)) (q (w 0x245ac8814800f 0x1e000800701c6 0x42004c1fb0015 0x1429a818f032e) (w 0x6409a400b8006 0x2004403800b0a8e 0x1fdc3c487ff04ea 0x4dc00281190012))) (q (q (w 0x13ac05e85a28013 0x149423785630902 0x1c40c881f05de 0x114408c80090bfe) (w 0xc00285350a22 0x1d40b5400b826e 0x2c09b822b0bfe 0x2e0028009000e)) (q (w 0x11c440983431021 0xac41908d6d1376 0x2d446dd86210176 0x151c00480070f1a) (w 0x4dc0028559026a 0x33dc10f81888013 0x2c00488e50a8e 0x1aa40d383508013))))) (q (q (q (q (w 0x24071834d0d1e 0x2c4535400b8292 0x3400587890ffe 0x2400e800701c6) (w 0x1554457400b8006 0x129c087400d94e6 0x6f41e3800d0176 0x324c5188b31198e)) (q (w 0x14d440b878d0642 0x7400380050016 0x38c5ac80030012 0x4c2003c00b0012) (w 0xc0038103001e 0xb6414082268013 0x540fb852508de 0x216c0c280df033a))) (q (q (w 0x18dc2a3809f031e 0x14d44e88a73198e 0xa1400280070206 0x4dc00088530bfe) (w 0x408c88550006 0x97c06780428017 0x2ec42d801b026e 0x215400381030016)) (q (w 0x400180050232 0x18dc14040018012 0x6140fb819d1052 0x63c00a83d513a2) (w 0x14d46dd8419013e 0xa1400280070206 0xc09b8b8f0636 0x262005c0090002)))) (q (q (w 0x394402a825f0fd2 0xc6c2ff8419032a 0xfdc5a3400d826e 0x1429a80bb094e) (w 0x1600183c7037a 0xe240af821f0f71 0x1064663800d000a 0x17fc00381031462)) (q (w 0x4dc00180090636 0x10016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h22 h28 h30 h56 h58 h59 h60 h62 h64 h73 h105 h107 h109 h120 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3987,(R u1 Z3 1),(R u1 Z3 1)⟩,Z803,Z1590,Z2657⟩,⟨⟨Z191,(R Z4116 u107 107),Z191,Z191⟩,Z968,(R Z1839 u164 164),(R u120 Z2906 120)⟩,⟨(R u106 Z481 106),(R u71 Z1161 71),(R u120 Z2057 120),Z3388⟩,⟨Z686,(R Z1392 u123 123),Z2435,Z3895⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4027,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u22 Z865 22),Z1633,Z2700⟩,⟨⟨(R u71 Z319 71),Z4152,(R u71 Z319 71),(R u71 Z319 71)⟩,Z999,(R u37 Z1874 37),(R u57 Z3118 57)⟩,⟨Z518,Z1199,(R u60 Z2229 60),Z3471⟩,⟨(R u7 Z723 7),(R Z1446 u124 124),Z2482,Z3915⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z899,Z1654,(R u62 (R u22 Z2771 22) 62)⟩,⟨(R u7 Z343 7),(R u22 Z1025 22),(R u37 Z1914 37),Z3257⟩,⟨Z575,(R u57 Z1251 57),(R u37 Z2285 37),Z3641⟩,⟨Z761,(R (R Z1550 u86 86) u126 126),(R (R Z2565 u58 58) u178 178),Z3940⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,Z932,(R u106 Z1753 106),Z2847⟩,⟨(R (R Z410 u41 41) u137 137),(R u22 Z1095 22),(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨Z605,(R (R Z1339 u89 89) u122 122),(R (R Z2379 u109 109) u126 126),Z3746⟩,⟨Z780,Z1568,Z2613,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z811,Z1595,(R u60 Z2667 60)⟩,⟨⟨Z284,Z4120,Z284,Z284⟩,Z973,(R Z1844 u164 164),(R u120 Z2910 120)⟩,⟨(R u106 Z485 106),(R u71 Z1169 71),(R u106 (R u105 Z2148 105) 106),Z3415⟩,⟨Z701,Z1423,(R (R Z2458 u64 64) u176 176),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,Z873,Z1637,(R u37 Z2712 37)⟩,⟨(R u71 Z327 71),Z1004,(R u37 (R Z1888 u5 5) 37),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z545 u73 73) u107 107),(R u120 Z1217 120),(R u60 Z2233 60),Z3505⟩,⟨(R u71 Z736 71),(R (R Z1471 u30 30) u157 157),Z2486,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4057 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z910,Z1658,(R (R Z2804 u86 86) u126 126)⟩,⟨(R u71 Z365 71),Z1060,(R u101 Z1934 101),(R Z3261 u125 125)⟩,⟨Z581,Z1288,(R u62 Z2332 62),Z3651⟩,⟨Z768,Z1554,Z2583,Z3945⟩⟩,⟨⟨⟨Z178,(R Z4087 u107 107),Z178,Z178⟩,Z943,(R u106 Z1758 106),(R u120 Z2888 120)⟩,⟨Z446,(R (R (R u22 Z1102 22) u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),Z3328⟩,⟨Z628,Z1355,Z2388,Z3756⟩,⟨Z788,Z1574,(R (R Z2619 u59 59) u179 179),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z825 1),Z1603,(R u120 Z2679 120)⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4130,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,(R (R Z991 u28 28) u148 148),Z1857,(R u57 Z2927 57)⟩,⟨Z497,(R u71 Z1175 71),(R (R u106 Z2169 106) u122 122),Z3425⟩,⟨(R u7 Z707 7),Z1431,Z2463,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,Z1643,(R u101 Z2736 101)⟩,⟨(R u71 Z332 71),Z1016,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3211⟩,⟨Z551,(R u120 Z1228 120),(R u60 Z2243 60),Z3559⟩,⟨(R u71 Z745 71),(R (R Z1496 u89 89) u125 125),(R u57 Z2497 57),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4064,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z915 u86 86),Z1712,(R Z2829 u56 56)⟩,⟨(R u71 Z369 71),(R (R Z1070 u69 69) u86 86),(R u101 Z1939 101),(R u120 Z3299 120)⟩,⟨Z591,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2344,Z3666⟩,⟨Z772,Z1558,(R (R Z2592 u113 113) u122 122),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z183,Z4101,Z183,Z183⟩,Z948,Z1787,(R u120 Z2893 120)⟩,⟨Z457,(R u7 Z1137 7),Z2029,Z3357⟩,⟨Z653,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2401,Z3820⟩,⟨Z795,Z1581,(R (R Z2644 u113 113) u123 123),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z843 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z305 7),(R Z4142 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z995 u28 28) u148 148),Z1867,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z509,Z1187,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3445⟩,⟨(R u7 Z716 7),(R Z1442 u124 124),Z2470,Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u22 Z883 22),Z1650,(R u62 Z2758 62)⟩,⟨(R u7 Z339 7),Z1020,(R u37 Z1908 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1244 57),Z2267,Z3612⟩,⟨(R u71 Z751 71),Z1529,Z2541,Z3930⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,Z921,(R Z1737 u42 42),(R u120 Z2837 120)⟩,⟨(R u1 Z392 1),(R u22 Z1080 22),Z1958,Z3317⟩,⟨Z596,(R Z1335 u89 89),(R u106 Z2366 106),Z3690⟩,⟨Z776,Z1563,Z2604,Z3959⟩⟩,⟨⟨⟨Z187,Z4107,Z187,Z187⟩,Z958,(R (R Z1817 u97 97) u107 107),(R u120 Z2900 120)⟩,⟨Z477,(R u7 Z1146 7),(R u120 Z2051 120),Z3382⟩,⟨Z667,(R Z1388 u89 89),Z2418,Z3825⟩,⟨Z799,Z1585,Z2650,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,Z1591,(R u60 Z2661 60)⟩,⟨⟨Z192,(R Z4117 u107 107),Z192,Z192⟩,Z969,(R Z1840 u164 164),(R u120 Z2907 120)⟩,⟨(R u106 Z482 106),(R u71 Z1163 71),Z2059,Z3390⟩,⟨Z696,(R (R Z1393 u89 89) u123 123),Z2439,Z3896⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,(R u1 Z41 1),(R u1 Z41 1)⟩,Z866,Z1634,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1000,(R u37 Z1875 37),(R u57 Z3123 57)⟩,⟨Z519,(R Z1207 u56 56),Z2230,Z3472⟩,⟨(R u7 Z725 7),Z1447,Z2483,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z904,Z1655,(R u62 (R u22 Z2773 22) 62)⟩,⟨(R u7 Z344 7),(R u22 Z1028 22),(R u37 Z1915 37),(R (R Z3258 u123 123) u125 125)⟩,⟨Z576,(R u57 Z1253 57),(R u37 Z2290 37),Z3644⟩,⟨Z762,(R (R Z1551 u86 86) u126 126),(R (R Z2566 u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨Z162,Z4078,Z162,Z162⟩,Z935,Z1754,Z2858⟩,⟨Z440,(R (R (R u22 Z1097 22) u30 30) u150 150),(R u101 (R u71 Z1988 71) 101),Z3323⟩,⟨Z618,Z1341,Z2382,Z3749⟩,⟨Z782,Z1569,(R (R Z2615 u59 59) u179 179),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3993,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z814 1),Z1597,(R u120 Z2674 120)⟩,⟨⟨Z288,Z4121,Z288,Z288⟩,Z974,Z1845,(R u120 Z2911 120)⟩,⟨(R u106 Z486 106),(R u71 Z1171 71),(R u106 (R u105 Z2152 105) 106),Z3417⟩,⟨Z702,Z1425,(R (R Z2460 u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4035,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u22 Z875 22),Z1638,(R u37 Z2714 37)⟩,⟨(R u71 Z328 71),Z1006,(R u101 Z1889 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z546,Z1225,(R u60 Z2240 60),Z3506⟩,⟨(R u71 Z739 71),(R (R Z1472 u30 30) u157 157),Z2487,(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z911 u86 86),(R u37 (R u1 Z1666 1) 37),Z2806⟩,⟨(R u71 Z366 71),Z1062,(R u101 Z1935 101),(R Z3262 u123 123)⟩,⟨Z583,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2333,Z3661⟩,⟨Z769,Z1555,(R (R Z2588 u113 113) u122 122),Z3946⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,Z944,(R Z1761 u97 97),(R u120 Z2889 120)⟩,⟨Z451,Z1129,Z2011,Z3351⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1358,Z2389,Z3757⟩,⟨Z790,Z1577,(R (R Z2641 u113 113) u123 123),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z827 1),Z1605,(R u120 Z2680 120)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4131,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,(R (R Z992 u28 28) u148 148),Z1861,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z499,Z1182,Z2188,Z3427⟩,⟨(R u7 Z710 7),Z1432,Z2467,Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,Z879,Z1646,(R u101 Z2742 101)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1017,Z1905,Z3226⟩,⟨Z557,(R Z1229 u86 86),(R u106 Z2260 106),Z3608⟩,⟨(R u71 Z746 71),(R (R Z1498 u89 89) u125 125),(R u57 Z2499 57),Z3927⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R Z916 u86 86),Z1724,(R Z2830 u56 56)⟩,⟨(R u71 Z370 71),(R (R Z1072 u69 69) u86 86),(R u101 Z1940 101),Z3300⟩,⟨Z593,Z1325,(R u62 Z2345 62),Z3668⟩,⟨Z773,Z1559,(R Z2593 u122 122),Z3953⟩⟩,⟨⟨⟨Z184,Z4103,Z184,Z184⟩,Z950,Z1788,(R u120 Z2895 120)⟩,⟨(R Z462 u42 42),(R u7 Z1139 7),(R Z2034 u56 56),Z3372⟩,⟨Z656,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2404,Z3821⟩,⟨Z796,Z1582,(R (R Z2646 u113 113) u123 123),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2689⟩,⟨⟨(R u7 Z311 7),(R Z4146 u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z996 u28 28) u148 148),Z1868,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z512,(R u22 Z1193 22),(R (R Z2195 u59 59) u171 171),Z3446⟩,⟨(R u7 Z719 7),(R Z1443 u124 124),Z2471,Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z884,Z1651,(R u22 Z2760 22)⟩,⟨(R u7 Z340 7),Z1021,(R u37 Z1910 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1245 57),(R (R Z2274 u107 107) u124 124),Z3613⟩,⟨Z754,Z1532,Z2548,Z3937⟩⟩,⟨⟨⟨Z158,(R Z4071 u107 107),Z158,Z158⟩,Z922,(R u106 Z1749 106),(R u120 Z2839 120)⟩,⟨(R u1 Z395 1),(R u22 Z1083 22),(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨Z597,(R (R Z1336 u89 89) u122 122),(R u106 Z2368 106),Z3694⟩,⟨Z777,Z1564,Z2606,Z3960⟩⟩,⟨⟨⟨Z188,Z4108,Z188,Z188⟩,Z961,Z1818,(R u120 Z2902 120)⟩,⟨Z478,(R u7 Z1148 7),(R u120 Z2054 120),Z3384⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1389 u89 89) u123 123),(R (R Z2429 u107 107) u109 109),Z3854⟩,⟨Z800,Z1586,Z2651,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3989,(R u1 Z7 1),(R u1 Z7 1)⟩,Z805,Z1592,(R u60 Z2662 60)⟩,⟨⟨(R u22 Z264 22),Z4118,(R u22 Z264 22),(R u22 Z264 22)⟩,Z970,(R Z1842 u164 164),(R u120 Z2908 120)⟩,⟨Z483,(R u71 Z1165 71),(R u106 (R u105 Z2144 105) 106),Z3412⟩,⟨Z699,Z1421,Z2450,Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z869 22),Z1635,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z321 71),Z4157,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1001,(R u37 Z1883 37),(R u62 Z3166 62)⟩,⟨Z525,Z1213,(R u60 Z2231 60),Z3500⟩,⟨(R Z728 u143 143),(R (R Z1469 u30 30) u157 157),Z2484,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z905,Z1656,(R u120 Z2780 120)⟩,⟨(R Z360 u136 136),(R u22 Z1032 22),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125)⟩,⟨Z577,(R u57 Z1254 57),(R u37 Z2291 37),Z3645⟩,⟨Z764,(R (R Z1552 u86 86) u126 126),(R (R Z2567 u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨Z163,Z4079,Z163,Z163⟩,Z938,(R u106 Z1755 106),(R u120 Z2886 120)⟩,⟨Z441,(R (R (R u22 Z1098 22) u30 30) u150 150),(R u101 (R u71 Z1997 71) 101),Z3324⟩,⟨(R Z621 u5 5),Z1352,Z2383,Z3752⟩,⟨Z785,Z1571,(R (R Z2616 u59 59) u179 179),Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z817 1),Z1598,Z2676⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,Z977,Z1851,(R u57 Z2923 57)⟩,⟨Z493,(R u71 Z1172 71),(R u106 Z2156 106),Z3420⟩,⟨Z703,Z1426,(R (R Z2461 u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z876 22),Z1639,(R u37 Z2716 37)⟩,⟨(R u71 Z330 71),Z1009,(R u101 Z1892 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z547,(R u120 Z1226 120),Z2241,Z3519⟩,⟨(R u71 Z740 71),Z1487,(R u57 Z2490 57),(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z912 u86 86),(R u37 (R u1 Z1672 1) 37),Z2817⟩,⟨(R u71 Z367 71),Z1064,(R u101 Z1937 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z586,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u62 Z2339 62),Z3663⟩,⟨Z770,Z1556,(R (R Z2589 u113 113) u122 122),Z3948⟩⟩,⟨⟨⟨Z181,Z4091,Z181,Z181⟩,Z945,Z1765,(R u120 Z2890 120)⟩,⟨Z452,(R u7 Z1132 7),Z2022,Z3352⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2392,Z3773⟩,⟨Z791,Z1579,(R (R Z2642 u113 113) u123 123),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4019,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R Z833 u145 145),Z1606,Z2683⟩,⟨⟨(R u7 Z303 7),(R Z4140 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z993 u148 148),Z1864,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z500,(R u22 Z1183 22),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3430⟩,⟨(R u7 Z713 7),Z1434,Z2468,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4042 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u22 Z881 22),Z1647,(R (R Z2748 u113 113) u125 125)⟩,⟨Z334,Z1018,(R u37 Z1906 37),Z3231⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1239 57),(R u106 Z2262 106),Z3609⟩,⟨(R u71 Z748 71),(R (R Z1499 u89 89) u125 125),(R u57 Z2503 57),Z3928⟩⟩,⟨⟨⟨Z155,Z4067,Z155,Z155⟩,Z917,Z1728,(R u120 Z2833 120)⟩,⟨Z386,(R (R Z1073 u69 69) u86 86),(R u101 Z1941 101),(R u120 Z3310 120)⟩,⟨Z594,Z1328,(R u62 Z2349 62),Z3670⟩,⟨Z774,Z1560,Z2594,Z3954⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,Z952,Z1791,(R u120 Z2896 120)⟩,⟨(R Z465 u42 42),(R u7 Z1143 7),(R Z2035 u56 56),Z3373⟩,⟨Z659,Z1372,Z2406,Z3823⟩,⟨Z797,Z1583,Z2647,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z859 u89 89) u113 113),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z312 7),Z4147,(R u7 Z312 7),(R u7 Z312 7)⟩,Z997,Z1869,(R u57 Z3116 57)⟩,⟨Z514,(R u22 Z1194 22),Z2223,Z3449⟩,⟨(R u7 Z720 7),(R Z1444 u124 124),Z2472,Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z892,Z1652,(R u62 (R u22 Z2762 22) 62)⟩,⟨(R u7 Z341 7),Z1022,(R u37 Z1911 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z573,(R u57 Z1248 57),(R u37 Z2278 37),Z3632⟩,⟨Z758,Z1538,(R (R Z2562 u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨Z159,Z4072,Z159,Z159⟩,Z924,Z1750,(R u120 Z2841 120)⟩,⟨(R u1 Z398 1),(R u22 Z1089 22),(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨Z598,(R (R Z1337 u89 89) u122 122),Z2370,Z3696⟩,⟨Z778,Z1565,Z2607,Z3962⟩⟩,⟨⟨⟨Z189,Z4109,Z189,Z189⟩,Z964,Z1819,(R u120 Z2903 120)⟩,⟨(R u106 Z479 106),(R u7 Z1149 7),Z2055,Z3385⟩,⟨Z679,(R (R Z1390 u89 89) u123 123),(R (R Z2430 u107 107) u109 109),Z3866⟩,⟨Z801,Z1588,(R u60 Z2655 60),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3991 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,Z1594,Z2663⟩,⟨⟨(R Z269 u5 5),Z4119,(R Z269 u5 5),(R Z269 u5 5)⟩,Z971,(R Z1843 u164 164),(R u120 Z2909 120)⟩,⟨(R u106 Z484 106),(R u71 Z1167 71),(R u106 (R u105 Z2145 105) 106),Z3413⟩,⟨Z700,Z1422,(R (R Z2456 u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z871 22),Z1636,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z322 71),Z4161,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1002,(R u37 Z1885 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z541 u73 73) u107 107),(R u120 Z1215 120),Z2232,Z3501⟩,⟨(R u71 Z733 71),(R (R Z1470 u30 30) u157 157),Z2485,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z906,Z1657,(R u120 Z2791 120)⟩,⟨(R u71 Z364 71),(R Z1049 u5 5),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125)⟩,⟨Z579,Z1256,Z2329,Z3649⟩,⟨Z765,Z1553,Z2579,Z3944⟩⟩,⟨⟨⟨Z164,Z4082,Z164,Z164⟩,Z940,(R u106 Z1756 106),(R u120 Z2887 120)⟩,⟨Z443,(R (R (R u22 Z1100 22) u30 30) u150 150),(R u101 (R u71 Z1999 71) 101),Z3327⟩,⟨(R Z623 u5 5),Z1353,Z2385,Z3754⟩,⟨Z787,Z1572,(R (R Z2618 u59 59) u179 179),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),Z1600,Z2677⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4123,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z982,Z1856,(R u57 Z2925 57)⟩,⟨Z496,(R u71 Z1174 71),(R u106 Z2161 106),Z3424⟩,⟨Z704,Z1428,Z2462,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z877 22),Z1641,(R u101 Z2729 101)⟩,⟨(R u71 Z331 71),Z1011,(R u101 Z1896 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z548,(R u120 Z1227 120),(R u60 Z2242 60),Z3550⟩,⟨(R u71 Z742 71),(R (R Z1495 u89 89) u125 125),(R u57 Z2493 57),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z913 u86 86),(R u37 (R u1 Z1678 1) 37),Z2824⟩,⟨(R u71 Z368 71),Z1067,(R u101 Z1938 101),(R u120 Z3298 120)⟩,⟨Z587,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2343 62),Z3665⟩,⟨Z771,Z1557,(R (R Z2591 u113 113) u122 122),Z3950⟩⟩,⟨⟨⟨Z182,Z4093,Z182,Z182⟩,Z947,Z1773,(R u120 Z2892 120)⟩,⟨Z454,(R u7 Z1135 7),Z2026,Z3353⟩,⟨Z652,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3774⟩,⟨Z794,Z1580,(R Z2643 u113 113),Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,Z4020,Z35,Z35⟩,(R u65 Z840 65),Z1614,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z304 7),(R Z4141 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u148 148),Z1865,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z503,(R u22 Z1184 22),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3443⟩,⟨(R u7 Z714 7),Z1437,Z2469,Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4043,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u22 Z882 22),Z1649,Z2753⟩,⟨(R u7 Z336 7),Z1019,(R u37 Z1907 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1242 57),(R u106 Z2264 106),Z3610⟩,⟨(R u71 Z749 71),Z1527,Z2511,Z3929⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z919,(R Z1734 u42 42),(R u120 Z2834 120)⟩,⟨(R u1 Z389 1),(R u22 Z1077 22),Z1957,(R (R Z3313 u124 124) u126 126)⟩,⟨Z595,Z1331,(R Z2351 u42 42),Z3689⟩,⟨Z775,Z1562,Z2600,Z3955⟩⟩,⟨⟨⟨Z186,(R Z4106 u107 107),Z186,Z186⟩,Z954,(R (R Z1813 u97 97) u107 107),(R u120 Z2899 120)⟩,⟨(R Z466 u42 42),(R u7 Z1145 7),(R u120 Z2049 120),Z3380⟩,⟨Z665,Z1384,Z2408,Z3824⟩,⟨Z798,Z1584,(R u60 Z2649 60),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4026 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2697 u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4148,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z998,Z1870,(R u57 Z3117 57)⟩,⟨Z515,(R u22 Z1196 22),Z2228,Z3469⟩,⟨(R u7 Z722 7),(R Z1445 u124 124),Z2479,Z3913⟩⟩,⟨⟨⟨Z87,Z4050,Z87,Z87⟩,Z894,Z1653,(R u62 Z2770 62)⟩,⟨(R u7 Z342 7),Z1023,(R u37 Z1913 37),Z3247⟩,⟨Z574,(R u57 Z1250 57),(R u37 Z2284 37),Z3635⟩,⟨Z759,(R (R Z1548 u86 86) u126 126),(R (R Z2563 u58 58) u178 178),Z3939⟩⟩,⟨⟨⟨Z160,Z4073,Z160,Z160⟩,Z926,(R u106 Z1752 106),Z2843⟩,⟨(R u1 Z401 1),(R u22 Z1092 22),(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨Z599,(R (R Z1338 u89 89) u122 122),(R u106 Z2373 106),Z3745⟩,⟨Z779,Z1566,Z2610,Z3963⟩⟩,⟨⟨⟨Z190,Z4113,Z190,Z190⟩,Z966,Z1822,(R u120 Z2904 120)⟩,⟨Z480,(R u71 Z1158 71),(R u120 Z2056 120),Z3386⟩,⟨Z683,(R (R Z1391 u89 89) u123 123),(R (R Z2434 u107 107) u109 109),Z3868⟩,⟨Z802,Z1589,(R u60 Z2656 60),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
