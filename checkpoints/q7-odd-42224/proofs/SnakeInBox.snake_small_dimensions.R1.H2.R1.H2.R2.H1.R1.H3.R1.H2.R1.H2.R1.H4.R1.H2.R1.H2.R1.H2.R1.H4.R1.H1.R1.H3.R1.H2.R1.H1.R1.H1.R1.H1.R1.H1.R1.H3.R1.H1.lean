import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2072113 : Store4 := (node (node (node (node (node (lf 155653) (lf 106115288719513) (lf 7047028777) (lf 3375473)) (node (lf 29138736029701) (lf 106115489988768) (lf 991351) (lf 136350985551916)) (node (lf 35736342700049) (lf 132505178546321) (lf 3449251) (lf 138553498501216)) (node (lf 385063) (lf 68725987057741) (lf 3375425) (lf 385063))) (node (node (lf 40133852274697) (lf 9150418326558640242840) (lf 1941613) (lf 3539321)) (node (lf 10256777044239291965458) (lf 44535120453641) (lf 16712007896) (lf 105565330604086)) (node (lf 12953329809) (lf 990910679573102740) (lf 3326223) (lf 12953329809)) (node (lf 62125695639569) (lf 16980353237) (lf 3490121) (lf 62125695639569))) (node (node (lf 253969) (lf 12953559221) (lf 7584211051) (lf 98966247473176)) (node (lf 119309428007063) (lf 1786060) (lf 68727732019293) (lf 131953878499386)) (node (lf 1384489) (lf 119311441764553) (lf 3277083) (lf 1384489)) (node (lf 132503030800529) (lf 140202699612319) (lf 3408215) (lf 132503030800529))) (node (node (lf 14026940557) (lf 3959873583) (lf 132507192074449) (lf 117659019165736)) (node (lf 990895282853150860) (lf 15906611405) (lf 2089198) (lf 117661971955796)) (node (lf 1342130966160048171) (lf 136903761928345) (lf 3195187) (lf 1342130966160048171)) (node (lf 103366442524820) (lf 1013431976446263456) (lf 3473761) (lf 103366442524820)))) (node (node (node (lf 2483101701) (lf 136901614297241) (lf 66527500509225) (lf 3482023)) (node (lf 10182981044251920580612) (lf 1459208065542299652) (lf 8523800663) (lf 102266661453876)) (node (lf 10625612834976808763408) (lf 6107603027) (lf 3178761) (lf 2064508)) (node (lf 1450033) (lf 139103322218715) (lf 3506497) (lf 1450033))) (node (node (lf 9740205143287027277828) (lf 11585104749883086422042) (lf 68727060930637) (lf 3391869)) (node (lf 100066162573463) (lf 12101532530700077023240) (lf 136904768684216) (lf 123157516910646)) (node (lf 123705863905425) (lf 1761367) (lf 3211543) (lf 123705863905425)) (node (lf 106114751783085) (lf 53332690034775) (lf 3260747) (lf 106114751783085))) (node (node (lf 1433745) (lf 12685058221) (lf 8523735087) (lf 1245208)) (node (lf 7969822190145161576584) (lf 6241755205) (lf 208915598770268) (lf 123158187999296)) (node (lf 10920688686960707141640) (lf 136904298930391) (lf 3309861) (lf 10920688686960707141640)) (node (lf 3557187603) (lf 1843297) (lf 3539287) (lf 3557187603))) (node (node (lf 14027071633) (lf 8523309087) (lf 1085498367919587504) (lf 136350717116456)) (node (lf 253979) (lf 53331750395977) (lf 17114710238) (lf 136353669906516)) (node (lf 59926672416805) (lf 6241869907) (lf 3473717) (lf 59926672416805)) (node (lf 3691307031) (lf 7449665575) (lf 3359079) (lf 3691307031)))) (node (node (node (lf 2483200005) (lf 101716973658265) (lf 136904835670185) (lf 3539315)) (node (lf 1237015) (lf 14228717765) (lf 7986667575) (lf 117659824472116)) (node (lf 12953329823) (lf 1744981) (lf 3195149) (lf 139654083887216)) (node (lf 62126769446959) (lf 16980353243) (lf 3195205) (lf 62126769446959))) (node (node (lf 110512261243017) (lf 106115557187757) (lf 13429788193594314408012) (lf 3506557)) (node (lf 18143619768329) (lf 128107132035271) (lf 8389615707) (lf 138550679928886)) (node (lf 24741763391493) (lf 12618104422856248573974) (lf 3375385) (lf 24741763391493)) (node (lf 132504104607919) (lf 12913288357932669026334) (lf 3244369) (lf 132504104607919))) (node (node (lf 2214731789) (lf 4362559535) (lf 17047609518) (lf 139648178307096)) (node (lf 1270046982769172498) (lf 6241755149) (lf 139104060407996) (lf 138551351017536)) (node (lf 10920940892388331913224) (lf 136904298930389) (lf 3522857) (lf 10920940892388331913224)) (node (lf 11289668611578937106450) (lf 1585320401457348688) (lf 3277149) (lf 11289668611578937106450))) (node (node (lf 5570207763) (lf 11732696719620588290078) (lf 1007735) (lf 102266124582956)) (node (lf 14966595743) (lf 62128917192721) (lf 3227907) (lf 1753174)) (node (lf 11068532859376786243596) (lf 14832853147) (lf 3408183) (lf 11068532859376786243596)) (node (lf 12349530262) (lf 13208400242012188098598) (lf 3506535) (lf 12349530262)))) (node (node (node (lf 13745036271621) (lf 136902151184553) (lf 7315742763) (lf 3424633)) (node (lf 47830836387863) (lf 1638599) (lf 25233924214) (lf 136351522422836)) (node (lf 123708011454623) (lf 1531270608053633044) (lf 3211535) (lf 123708011454623)) (node (lf 35737416605713) (lf 139103322218701) (lf 3342663) (lf 35737416605713))) (node (node (lf 1207006484530044932) (lf 12685107381) (lf 132507057627309) (lf 3408255)) (node (lf 1261025489527668744) (lf 876621) (lf 8523833403) (lf 116560715481146)) (node (lf 1315079681447600132) (lf 999917878962077846) (lf 3490073) (lf 1315079681447600132)) (node (lf 132504104607917) (lf 140202833862871) (lf 3424597) (lf 132504104607917))) (node (node (lf 3288604689) (lf 4362526751) (lf 13577312605488510795824) (lf 102265856147496)) (node (lf 119859250970779) (lf 14027432077) (lf 8523800671) (lf 1638472)) (node (lf 1044936280432255112) (lf 136903762026649) (lf 3440941) (lf 1044936280432255112)) (node (lf 1387137825643986964) (lf 1585320401323032608) (lf 3342687) (lf 1387137825643986964))) (node (node (lf 1220629) (lf 175926222913568) (lf 1007667) (lf 117659287601196)) (node (lf 1318945) (lf 132506252353741) (lf 3293443) (lf 139652339056726)) (node (lf 1433647) (lf 68725987057755) (lf 3211583) (lf 1433647)) (node (lf 101717107974313) (lf 7584161865) (lf 3309933) (lf 101717107974313))))) (node (node (node (node (lf 17314234372) (lf 136902151184567) (lf 66528037642313) (lf 3408241)) (node (lf 46730922074117) (lf 106115221553312) (lf 8121147479) (lf 138550008840236)) (node (lf 53328528744465) (lf 132506252353681) (lf 3482023) (lf 139653010145376)) (node (lf 7449468967) (lf 68725718556749) (lf 3408193) (lf 7449468967))) (node (node (lf 40134926016521) (lf 9150449853405299277976) (lf 68727060930667) (lf 3187075)) (node (lf 100615985504407) (lf 57729259986953) (lf 16712007864) (lf 109963377180726)) (node (lf 15100813457) (lf 120960776315028) (lf 3457297) (lf 15100813457)) (node (lf 62126769446929) (lf 16980353229) (lf 3162443) (lf 62126769446929))) (node (node (lf 385041) (lf 12953559213) (lf 69826572574827) (lf 100065759117336)) (node (lf 119309428007061) (lf 1679437) (lf 1711436586065690716) (lf 138550948364346)) (node (lf 22542605918217) (lf 136903762043093) (lf 3178785) (lf 22542605918217)) (node (lf 132504104607889) (lf 140202699579551) (lf 3424599) (lf 132504104607889))) (node (node (lf 10805715081) (lf 3959873567) (lf 132507192074417) (lf 123156577386536)) (node (lf 1302559) (lf 14832738445) (lf 2089182) (lf 123159530176596)) (node (lf 1342130966965370923) (lf 8265118743802991411352) (lf 3375413) (lf 1342130966965370923)) (node (lf 12349513876) (lf 1013430876934635680) (lf 3490145) (lf 12349513876)))) (node (node (node (lf 4630585349) (lf 106115288703145) (lf 136905372803273) (lf 3539313)) (node (lf 12147957909) (lf 1459212463857246212) (lf 8523800631) (lf 105565196386356)) (node (lf 10625756950164884619280) (lf 5704933395) (lf 3211529) (lf 2080894)) (node (lf 26941189365801) (lf 15101305051) (lf 3522881) (lf 26941189365801))) (node (node (lf 9740205152083120300036) (lf 1540283) (lf 68727060930605) (lf 3416479)) (node (lf 117658348617879) (lf 114912455614661) (lf 136904768684216) (lf 1490998)) (node (lf 123708011454617) (lf 12618104422856248672326) (lf 3227927) (lf 123708011454617)) (node (lf 132503030849709) (lf 69825498701911) (lf 3293515) (lf 132503030849709))) (node (node (lf 11678236816) (lf 16980091061) (lf 13503584177088541573166) (lf 131951596797976)) (node (lf 7969822190145161560200) (lf 7315497029) (lf 16980476124) (lf 1572928)) (node (lf 10920940892388331929636) (lf 136903762043081) (lf 3408169) (lf 10920940892388331929636)) (node (lf 3959873587) (lf 53332690051153) (lf 3359067) (lf 3959873587))) (node (node (lf 7674638256168252833928) (lf 8523276335) (lf 8892402629997261095088) (lf 138549740404776)) (node (lf 253975) (lf 62128917192781) (lf 3162371) (lf 138552693194836)) (node (lf 11068262641749675245580) (lf 6241869851) (lf 3506485) (lf 11068262641749675245580)) (node (lf 11437512780695877238806) (lf 1612353545167503430) (lf 3408231) (lf 11437512780695877238806)))) (node (node (node (lf 4630683653) (lf 136901614280873) (lf 131957033337000) (lf 3252619)) (node (lf 30238247673875) (lf 1630279) (lf 2039929) (lf 123157382692916)) (node (lf 15100813471) (lf 51132995624981) (lf 3244301) (lf 138555109113976)) (node (lf 35737416605737) (lf 123709890928845) (lf 3227973) (lf 35737416605737))) (node (node (lf 92369178460297) (lf 12953559227) (lf 13429734148749316948012) (lf 3539325)) (node (lf 1261025489527685140) (lf 128106595131529) (lf 8389615675) (lf 139650191573046)) (node (lf 29139809902597) (lf 103367511432038389123694614) (lf 3408153) (lf 29139809902597)) (node (lf 106114751766697) (lf 12913288357382577635358) (lf 3342673) (lf 106114751766697))) (node (node (lf 2214731785) (lf 4362559519) (lf 1974385) (lf 94569274638376)) (node (lf 1270064574955216914) (lf 7315496973) (lf 139104060407996) (lf 116561655005256)) (node (lf 128104984289417) (lf 123709622493337) (lf 3195179) (lf 128104984289417)) (node (lf 1482805) (lf 12986944728738600452128) (lf 3211615) (lf 1482805))) (node (node (lf 1812127763) (lf 11732696716321784971294) (lf 974931) (lf 105564659515436)) (node (lf 10671579287) (lf 12396644407632368042000) (lf 3252619) (lf 131955757547606)) (node (lf 129754989985965) (lf 14967070875) (lf 3473719) (lf 129754989985965)) (node (lf 12349530262) (lf 1612353545167224870) (lf 3539303) (lf 12349530262)))) (node (node (node (lf 22541666164741) (lf 136902151184537) (lf 8255299691) (lf 3449251)) (node (lf 47832447000599) (lf 1753287) (lf 206716307161192) (lf 138550545711156)) (node (lf 10805780625) (lf 12544200348022960848916) (lf 3244303) (lf 10805780625)) (node (lf 62126769446957) (lf 15101305037) (lf 3375433) (lf 62126769446957))) (node (node (lf 11611021453) (lf 139100906021045) (lf 139104127393965) (lf 3441023)) (node (lf 101715094462613) (lf 876635) (lf 8255266875) (lf 117660227125306)) (node (lf 3154452519) (lf 122060287959190) (lf 3522841) (lf 3154452519)) (node (lf 132503030833297) (lf 123710025162911) (lf 3490133) (lf 132503030833297))) (node (node (lf 5436088337) (lf 8523358263) (lf 13577312605488242360368) (lf 105564391079976)) (node (lf 10805797005) (lf 14832738501) (lf 8523735135) (lf 131954818023496)) (node (lf 1044936280432255112) (lf 136904298930377) (lf 3457325) (lf 1044936280432255112)) (node (lf 169328347742228) (lf 1013431976714764496) (lf 3375457) (lf 169328347742228))) (node (node (lf 29138736029715) (lf 106115557105825) (lf 679987) (lf 123156845821996)) (node (lf 35736342749209) (lf 132505178579089) (lf 3326211) (lf 1835104)) (node (lf 401455) (lf 68725718605909) (lf 3244351) (lf 401455)) (node (lf 101717107974297) (lf 7584161833) (lf 3244399) (lf 101717107974297))))) (node (node (node (node (lf 872488965) (lf 101717107875993) (lf 66528037642281) (lf 3441009)) (node (lf 46732801155093) (lf 869298094524989600) (lf 8121147447) (lf 139649520484396)) (node (lf 53330676293657) (lf 1080978823225868432) (lf 3514795) (lf 1966192)) (node (lf 909359) (lf 12839366271999406669900) (lf 3440961) (lf 909359))) (node (node (lf 40134926082057) (lf 1531963) (lf 62129722712109) (lf 3219847)) (node (lf 118208171548823) (lf 57729796874309) (lf 16711876792) (lf 116560447045686)) (node (lf 15101075617) (lf 118761551593620) (lf 3490065) (lf 15101075617)) (node (lf 91882494582086001678942224) (lf 9298167940976811344076) (lf 3195211) (lf 91882494582086001678942224))) (node (node (lf 148437157003280) (lf 139101174472877) (lf 8523751535) (lf 109961363914776)) (node (lf 7969714099905612644488) (lf 5436448837) (lf 208915598884972) (lf 116561118134336)) (node (lf 26940786663433) (lf 119311441764505) (lf 3211553) (lf 26940786663433)) (node (lf 3691421747) (lf 1008928926708973726) (lf 3473751) (lf 3691421747))) (node (node (lf 11879456905) (lf 8523309111) (lf 132507057856721) (lf 1376296)) (node (lf 2214846487) (lf 8707854109071898083468) (lf 17114710238) (lf 1736788)) (node (lf 1417261) (lf 9150562459341049888920) (lf 3391797) (lf 1417261)) (node (lf 12617949332) (lf 7449944135) (lf 3514795) (lf 12617949332)))) (node (node (node (lf 2483134469) (lf 106115288703129) (lf 136905372803241) (lf 3359091)) (node (lf 14295441557) (lf 117111747322053) (lf 974935) (lf 109963242962996)) (node (lf 10625756967207516225552) (lf 6107619411) (lf 3227913) (lf 136355548954736)) (node (lf 35737416622125) (lf 139103053766869) (lf 3547567) (lf 35737416622125))) (node (node (lf 110511187435657) (lf 12617998490) (lf 62129722466349) (lf 3441021)) (node (lf 1253401) (lf 110514274869385) (lf 8523849851) (lf 131953610063926)) (node (lf 123708011454609) (lf 12618104422856248672278) (lf 3277079) (lf 123708011454609)) (node (lf 106114751783081) (lf 53332690001951) (lf 3342667) (lf 106114751783081))) (node (node (lf 1187857) (lf 16980091053) (lf 140203907735727) (lf 136349643374616)) (node (lf 1269787) (lf 5167947789) (lf 16980476092) (lf 131954281152576)) (node (lf 10920940888539839889416) (lf 136903762043033) (lf 3424553) (lf 10920940888539839889416)) (node (lf 3691405331) (lf 53332690051105) (lf 3178845) (lf 3691405331))) (node (node (lf 1543675923) (lf 8523276319) (lf 1085498367650955440) (lf 98967589650476)) (node (lf 778271) (lf 62128917192777) (lf 3187075) (lf 139652204838996)) (node (lf 11068532859376786292772) (lf 104576584825608357357961242) (lf 3522869) (lf 11068532859376786292772)) (node (lf 12349530262) (lf 1612353545167503398) (lf 3424615) (lf 12349530262)))) (node (node (node (lf 4630814725) (lf 136901614280857) (lf 136355079848104) (lf 3375481)) (node (lf 47830433718291) (lf 5839069255) (lf 206716307161192) (lf 1474612)) (node (lf 106113677910169) (lf 1531274456545771588) (lf 3326221) (lf 139654620758136)) (node (lf 26941055115281) (lf 139103322218709) (lf 3211591) (lf 26941055115281))) (node (node (lf 109962438246537) (lf 139101174472891) (lf 139104396091597) (lf 3359103)) (node (lf 1261021641035644936) (lf 8560262142083443769540) (lf 8523833451) (lf 105565599039546)) (node (lf 29140078338053) (lf 122610110881943) (lf 3424537) (lf 29140078338053)) (node (lf 132503030833321) (lf 123710025195735) (lf 3375445) (lf 132503030833321))) (node (node (lf 3288473609) (lf 8523358267) (lf 13577312605488510992464) (lf 98967321215016)) (node (lf 12550660251) (lf 14027432133) (lf 139104060407996) (lf 117661166649416)) (node (lf 101166882300040) (lf 136903762026697) (lf 3309867) (lf 101166882300040)) (node (lf 169328347856932) (lf 1585320401457348640) (lf 3277151) (lf 169328347856932))) (node (node (lf 3422740499) (lf 1581121) (lf 974899) (lf 109962706092076)) (node (lf 14966579355) (lf 12396716465226405969936) (lf 3260675) (lf 136353804124246)) (node (lf 1062952877965025420) (lf 1810525) (lf 3359035) (lf 1062952877965025420)) (node (lf 1499286) (lf 1908841) (lf 3359083) (lf 1499286)))) (node (node (node (lf 40133852209157) (lf 136901614182553) (lf 7449960491) (lf 3473785)) (node (lf 47832446984211) (lf 1646665) (lf 25233924200) (lf 139650057355316)) (node (lf 12953329817) (lf 1531274456545656852) (lf 3260687) (lf 12953329817)) (node (lf 35737416572945) (lf 16980386013) (lf 3424585) (lf 35737416572945))) (node (node (lf 13758505101) (lf 12685107373) (lf 131957301805228) (lf 92369177608216)) (node (lf 88520954929289) (lf 181426532859980) (lf 8255135803) (lf 123157785346106)) (node (lf 3691323431) (lf 118761685827734) (lf 3195163) (lf 3691323431)) (node (lf 106114751733905) (lf 140202833862815) (lf 3539285) (lf 106114751733905))) (node (node (lf 5436219409) (lf 8523358255) (lf 13577312604388730732592) (lf 109962437656616)) (node (lf 990879889287708812) (lf 15906480325) (lf 14093884496544902529118) (lf 138551887888456)) (node (lf 58827831877675) (lf 123709622395033) (lf 3522861) (lf 58827831877675)) (node (lf 103366442524820) (lf 1013431976714764448) (lf 3408225) (lf 103366442524820))) (node (node (lf 46730922074131) (lf 106115490054320) (lf 1666398940255895602) (lf 1409068)) (node (lf 53328528793625) (lf 132506252353737) (lf 3350935) (lf 131956428636256)) (node (lf 7449485359) (lf 53332555767885) (lf 3277119) (lf 7449485359)) (node (lf 136901614297269) (lf 8121032777) (lf 3285391) (lf 136901614297269))))) (node (node (node (node (lf 1409359877) (lf 136901614297257) (lf 62129453998121) (lf 3457393)) (node (lf 46732801122309) (lf 1613893) (lf 1040503) (lf 100067638165556)) (node (lf 53330676293649) (lf 5839167571) (lf 3547567) (lf 2031736)) (node (lf 16040468655) (lf 12839492374438441861196) (lf 3473729) (lf 16040468655))) (node (node (lf 9740061028098951421956) (lf 8254873643) (lf 68726792478765) (lf 3375485)) (node (lf 118209782161559) (lf 12101532526851584983048) (lf 136904768684216) (lf 117659958689846)) (node (lf 106113677861009) (lf 120960574849172) (lf 3178773) (lf 106113677861009)) (node (lf 97318524526761) (lf 1826911) (lf 3244363) (lf 97318524526761))) (node (node (lf 1302673) (lf 16980123837) (lf 8523735147) (lf 116558433779736)) (node (lf 7969822190145161576596) (lf 6241787981) (lf 208915598884956) (lf 117660629778496)) (node (lf 57727112224777) (lf 123709622509769) (lf 3178789) (lf 57727112224777)) (node (lf 3959857203) (lf 1144037465621479582) (lf 3490135) (lf 3959857203))) (node (node (lf 11879587985) (lf 8523309103) (lf 132506789224625) (lf 131952670539816)) (node (lf 270367) (lf 1712209) (lf 17114710238) (lf 131955623329876)) (node (lf 59926403964965) (lf 6376104027) (lf 3424565) (lf 59926403964965)) (node (lf 1499191) (lf 7449944103) (lf 3539297) (lf 1499191)))) (node (node (node (lf 4630618117) (lf 136902151184565) (lf 132506789159081) (lf 3391859)) (node (lf 14295670933) (lf 13691846853) (lf 974903) (lf 116560312827956)) (node (lf 10805829785) (lf 5839151123) (lf 3178765) (lf 138554572243056)) (node (lf 35737416622121) (lf 14832853205) (lf 3178821) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 12617998490) (lf 68726792233005) (lf 3473789)) (node (lf 18143619768341) (lf 119311039013063) (lf 8389615723) (lf 136351656640566)) (node (lf 29140078370853) (lf 12618104419007622332438) (lf 3326231) (lf 29140078370853)) (node (lf 132503030849705) (lf 12913153249393756520478) (lf 3178833) (lf 132503030849705))) (node (node (lf 1140957193) (lf 4362559543) (lf 16108085422) (lf 138548666662936)) (node (lf 50031738707987) (lf 7315628109) (lf 16980345020) (lf 136352327729216)) (node (lf 10920940892388331929608) (lf 123709622493385) (lf 3457321) (lf 10920940892388331929608)) (node (lf 3959840787) (lf 53332555735073) (lf 3244381) (lf 3959840787))) (node (node (lf 1812111379) (lf 11732417493144888000542) (lf 1085497268139327664) (lf 100067101294636)) (node (lf 10805829783) (lf 53331750363153) (lf 3195139) (lf 123159664394326)) (node (lf 11068532859376786292748) (lf 14967087323) (lf 3359031) (lf 11068532859376786292748)) (node (lf 1507511) (lf 1612353544764571686) (lf 3457383) (lf 1507511)))) (node (node (node (lf 1122313) (lf 106115288604825) (lf 7449976939) (lf 3408249)) (node (lf 30238650343447) (lf 179226167279687) (lf 206716307161192) (lf 131953475846196)) (node (lf 123705863954585) (lf 1531274456545771540) (lf 3162383) (lf 139654889193596)) (node (lf 62125695672361) (lf 15101305045) (lf 3227975) (lf 62125695672361))) (node (node (lf 1207006482650996740) (lf 103916399665325) (lf 139104396091565) (lf 3383707)) (node (lf 1261025489527685128) (lf 8560262142083443769480) (lf 8523833435) (lf 109963645616186)) (node (lf 1315075283132653572) (lf 122060287959238) (lf 3473689) (lf 1315075283132653572)) (node (lf 106114751766673) (lf 140202833862875) (lf 3391829) (lf 106114751766673))) (node (node (lf 5435957257) (lf 4362526767) (lf 13577312605488510992432) (lf 100066832859176)) (node (lf 14698373275) (lf 15906513101) (lf 2089087) (lf 123158724870216)) (node (lf 127555161366664) (lf 119311307448473) (lf 3375405) (lf 127555161366664)) (node (lf 169328347856916) (lf 1585320401457250336) (lf 3318163) (lf 169328347856916))) (node (node (lf 3422773267) (lf 4362477601) (lf 1007699) (lf 116559775957036)) (node (lf 14966579351) (lf 132505178579145) (lf 3285391) (lf 138552827412566)) (node (lf 1062952877965025420) (lf 53332555817045) (lf 3440955) (lf 1062952877965025420)) (node (lf 106115288719541) (lf 8121098345) (lf 3195245) (lf 106115288719541)))) (node (node (node (lf 22541666230281) (lf 7084382990303170461848) (lf 13355992209000642732074) (lf 3506553)) (node (lf 10256632915856673923090) (lf 44535120453701) (lf 136904835801273) (lf 102266795671606)) (node (lf 15100813465) (lf 120960776315076) (lf 3293455) (lf 15100813465)) (node (lf 62126769446953) (lf 14832804045) (lf 3457353) (lf 62126769446953))) (node (node (lf 13758734477) (lf 16980091067) (lf 1957999) (lf 94568200896536)) (node (lf 101715631349911) (lf 1794253) (lf 2072701) (lf 1523770)) (node (lf 3691372583) (lf 123709622509781) (lf 3244315) (lf 3691372583)) (node (lf 132504104607913) (lf 140202699612375) (lf 3359063) (lf 132504104607913))) (node (node (lf 82209907429036952849055752) (lf 8523358239) (lf 132507192107241) (lf 116559507521576)) (node (lf 990895282853200020) (lf 13758931085) (lf 17114710238) (lf 139651399532616)) (node (lf 1342104577880981547) (lf 136904298930329) (lf 3178801) (lf 1342104577880981547)) (node (lf 12617973941) (lf 1013431976714698912) (lf 3440993) (lf 12617973941))) (node (node (lf 46732801122323) (lf 106115490054304) (lf 8523817079) (lf 131952938975276)) (node (lf 53330676293663) (lf 123709085524113) (lf 3416479) (lf 136354475212896)) (node (lf 385067) (lf 68725987057749) (lf 3350935) (lf 385067)) (node (lf 106115288719529) (lf 8121032745) (lf 3309935) (lf 106115288719529))))))
set_option maxRecDepth 524288 in
private def p2072113 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe923fec7fd0f8522c60dc88af84860a02171c371074a0b8c0ba475f89061214353460d8932185431b860d0ebd22b622684e69157012c0d4828086e30dc411648a983b2153c0a548a7890a125c310858d0ada1cea452c307062d22461f2832a90f712b443d456583aa22442b24845890a071442248a3825e1992450c1c50ecd1ede1dc83368e330f84237836f0e3106f60de87b6913f08140f7489d8b7e185244dc7bf09912266237871985c20b02272c36f09c916ee38c85bb0d9619241ba8879023a225e3328217037e0a0a38cc3750e31225630c86170c3618ac31685b71127131c23b83148e33223426487190c5318a4448c62b0c2e1272447c307065d2236215870491170bb422e487990f21d9c2b285670c56186c30b862d093211c42634889880a125a443c23305021db440348858f7e1f0a441c0a303e1220623a847310d921fe256847f10ef1efc26347b588f611cc3a045bb86ea02142dd81d708ea11ec3da83168b770dd4042856b0bca16ec18b85670c3618b4239887690fb21e43a081d708e221ee2b387fd098d21e623a87bf0fe521de3f9874087530c341d4832a90eb18b426148738c4613ac00145938c26164a286c6130a191eae1ea85c38f56170a438c48f0d6521be0d9827c90db075c3b9c773062d16b62d682bc90d70214432486983fa07c2433c0b7103209e2432c5390171218e0e281ea8a7314e42f2856b03ad21861a0832290bf0bbc15447bf8f7e18a242ec1930f051eb6176849d0f5a18620eec24103b9216e04280b890b30dfc18b485788ee0c5a42ac09701261d0a429c24903bd21460ec87bb88f60c5a2a7c7bb0a9d1fd63fa8316909f0d24252484d898a212e3c0845c8a7706dc0d4804a8a6b186c29a45078a0e14ea28cc519008921263bc80b8908f086c3a948459022126a421c08f03c121060828702907f1cac40b40d981ea03623e5c7cb0a9d140e281854e907b01142d786230a2d1e0e3c1849c8f43120c183849b0f420c5a3a2c74502a1153630d854c907702440f847458e8a153241cc7450b3920de17683d88b4f169c15e47778eee16da1e6c3cd016520d608280b29067067c13c4831814e07c2417c21b105b0d34252482b804a02e2414c20906be1292413c0a7040a07c2412c0850631208e1fe849a8e831d0424c48218e82127240fc13102a116a62e884f7857a13dc2d440f381e6036240ec025093a02d430f881b8bca14e240cc7450a69205e0e38766902b04f4200814c902704143c584c490231cac0ea480f810a076a2dfc6370b7d20360228273101714742fe857c8a4f1cb426240898006022427586230a4d202623f8498876b0ed419b41af835e012a403c1c30362012a402c4350581061e23f849680cf019c0c3804a8b470a242d186230b1d13b627685a30579200e31284ee9003068c178845c8fff12b426247fd8c3618b23fdc48b088a0fec38e47f9860e0cb23fbc40909391fd631685b98c3616e23f9c479098d1fc610d84a486370c241bd831a8fdf111422a45a58b4a0af23f6c3b909c51fae04687d28fd30e843f3c23f099d1f963b6804a8f6708743d947e382d605c420c81628fc3102c25047df873a133a3eec24b099d1c7e208871e8fb70e843ecc247099d140628086190faf121424c46018c0217a23eac77306311f4e1d083228f5310dc3d444d5886e13523e8c48309311f3e16e82db09951f360ed84ff89fe15923e5c5030c391e0e30c85010b0a09e227fc4ff0f051f2624287c78f6209e23e2c58b04f11f0e25984c68f8315943dfc4ff0c2e12623dcc42b02e21ee426247bd86aa129a3ddc5030ad11ee6317855b8c12156a3dbc1ad00951ed63d084988f670d8420884a68f6316143d7c5010c3212623d6c3d90f5714042ef4763860e0c622c5c7630b151ea612284cc8a7b189429e47a78ace186c2ac47a586ea0c8a3d1c7290b05154e31285528f431cdc30b44ab86c212aa3cfc2fd056d1e76365812b82561bea3cdc6fb0e161bc41dc84de8f3307f42524797842a12923cac3430949180631b86008adf15bc31b85308f27011415e85190c4a16923c8c39706451e3e1d084ce8f1b0e9c271478b8eb209e22f1c5e50bc51e261ac84a68f0f0f543c2c6290c5617723c1c58304f11e063ab86028bdb186c2f646358c6e18d23bfc61b0c310e2e1cd838b05811df6283856c8ef702d43bcc5650eef18ac299477588fa131c30686370c4d1dce282856a8ee3183423e476f808a00ac28b86230a111db606a822c8ed7023c0f2476984720792290c375099113f602284fd0a411d9e09781d48ecb06e414047638936141c310476184321d1a3afc30708f91d76399862c8a0b14142dd474d881a1d323adc1c703ad1d662c187578c5618a23aac2090ea70d6425247518e9218523a7c1fd09451d3610984a28e9718dc2f447498c6e15ba3a3c40d09451d1630d85848e87000c02284ef0c4a1462279c00309e313cc27847418c2e13fc2b281d68e7f071c0ea473d838a075239dc1c503ad1ce6283858a8e6f18ac2db473580060af427886130b4d1cce28085668e6312cc26244fb800613f427d472f898a125c396c6290c56185a395c6170e5318ac2b24727808a069428b86230abd1c96091811300951c8e121812505011c8622684e08e3f084c253471d827a0fb238dc39107460b0238cc3f70e09) (ReplayFast.packedGroup 6 0x1a7426588d3084224ec34582450cda065c472493d91a61a2a49dc421033e239249cc26d04d6146249bc5c70b4d24d6311880f039204cc499c4f3120124c600f81010171147e0e7830b0a3d174616485d0925f07dc0f0492d858e0b1418e492b81d602ca494c2890ec5247600d801502a10b2618b82c90631174627b85d1070d173648e8517074a17342ea83af060e1d8c18b82c9070d249e23f84990c42141c00f80b900b6016430e8561080a2496222845a922f24741d7458d8172006c41585170b1e1014132858d0f42245c3b14923820a2486202819f0f05247e28b83a50b1e14b414480010036028405a491d86120d9c18b451b8206146a48cc5170a32163c277830b062e0c64164828891d7150c086451b803e0684178851a8b1b02cc05c88e1003614641d2858d0a5a246405042eb88ba115c17588ea92370c2c3b8491986160c5c18c891786fa0a2214ec665053a1c2248ac6b701690a7614e87069223111424384dc921b0244059490b86120ddc18b429d853a1b92484c7a303a923e621088e588ae210621f84e0907b23942a5429d853a23ea36fc20304fd0a76324829d0fb21b2a35bc09103e9101e10184a2853b0a74203883d11fe0214232880f0ad2140c1fa891102a2052c08280fb020200940c086df04aa1b0420586b68dbf119440785690a060fd40a880250996108436f840b0e091b7e232880f0ad2156c2b585050dbe1bec3f6890c907b1e6c265481d901e1de4415479b886e1c12203c40703261896312867c880f0214488810501f6040435f80850eb615ac2b485050a06156c2b0825504a2133c2658421049a1194250840706b60d2c33d86ef0a3205c41838908880f108437d840708ca2434012840102a11196097867c880f0ca447c429d810a067c4858911020a03ec08086bf07ea067c042875b0ad615a4282856104aa094426784cb0842117422b824d087e101c14e8465103a0c1c41282c5107a0bca232c3290f35101e1fa80850eb615a42b0819f0842115c21f825104aa156c281856b0a0a206c203832909c221041a484649217067c0428911020a03ec08086bf033e02143ad856b0ad2206c28285030ab6158412a8251099e132c210824d12161284489c3490df5244648386be921f153c0a8490b880e207418384a106b619ec4858518903b1bbc1ad881c880f02144868025080e02d40a8812f026613e433c809509e5243636a86750a320c1c485c12f02e2242628882cd904a003c1668036920f13fc3ad4905849a134a481c12f0f99240612e825f09f121063ad87290b0609e412a884091ff064c33e48fd891a17cc1f548fb899e092c34a48f98692207247bc5bf0a6123d60fe84a691e707f40ef48f1810e1cd2477c24704fd23b61bb837d0b5923ae22185a48c37102c30d43cd81360c1c2b1856b0b7e206c28283cc91d307642b48503102b009440a43cd8afe0f3418b48e7841e077a472c729102d238e12284d48b97172c0ec48e1803e040c05c48db804a101c0a8481d88ca1282388c34911b918de402867e8c570c2c18b4625849a133a311c08503ad186e1a584a08a6f148c29b461385d61e4a308c0030aaa0582232c3f508420f8c1ee82e708ca117438883b90de5183e2df86098f1a15fa303c19708b917f622e854d0c0917de40c80b88beb0c0c1f145ef8322179621187928baf13f42ec45cb8e5215c2016c02d060201aa2e3c1c909e516ae204881c8aff124446d452f8afe14ba28ac57f0a290af62eb82bc808b175c02240038bae000a27ac5fd09e914ae309852a8b2f184c2cb41d18c4a07422d2c6250b4913be31284ee8b2318942fb458d8c4a1642288c6250a21145e31185168aa316342a8455d8b1a15722cec61b0b39147e315851e8a37179428d45a18bca171a2cfc5e50b41017e304805e8ac3182430345258c1217ba291c6090b3d107e31b841e86db18dc1b6447d8c2211f228fc60f08f9107e2fa841e86db172c1b642bd8b560af20e8c56103a1017e291805e8a37149402f40458a3e011228bc517008913e628d8044800713e400144f589ea000a3d6c4030f5922d61de84e7116a0f7a46fc857098d23761dc83dc91b70c1c04d832c874b0e9402248038006200c29446198932186430d862d11b30dfc26348d78392235609984f291a702143ad44ef89de000a457c8af0d9523462028704919f024419e48cd8966149a2a3c37f0a8d1efe25987bf0989232e0e388208aeb18dc2ba45478f7e130a275c3b709c504de001813709d6188c2a348c9838e1d0418984b3038e12643b88614918f102424d41ab837606ac02548c581a608a2461c75b11831dc42b1488586261dc631b87708a7f0dfc44244f181a6000c278853e917f18d430a45b786de138a2b6c6210c2e1634315856d0b6e1eee3dd81d6917b131c3ae81da8feb1fd426345e98c6e17a41f548bb840209fa3fec0310195159e3fe85669107080444148b9809a1e4a2ddc23d04550e2e201849485c70e2c2dd82e30cf922de1d384e9887e13a2171c48105c60dd424c86190c3618b431445438a86011214fc3d1053e0caa171c6cb11661b2c25f831105c5042602281090a87145c3118542916b0b9c21f845a916706a40db82430fc9202e25684c68b47168c15e46298f861afa28ec271101601121d2c5fd0a390dc631487c285c7090c1b882e305c2)) (q (ReplayFast.packedGroup 6 0x2646394898f83b6075404085c6931b0d543f0498b8a3213e427785c700f6075a4c4c46309c1261e07781f09097212c26447bb86fe1dce04287730c6618b43be85b90f751dce04287f3098e188c23b8772930b138c19a81f08f7b10443de4981884626024c1c1910bde1e4c4c0c4af0989235e0ed88d703ad2166183808510b11e1e3c384c68f0b1e1426347ef85da0fe43f7497f80da027a4bec3f9052a0aa2419c105106525ee23c84c292f30eac1d6880c92ef1784198497584061b7c08889738a7609f24b8c2ed07ad02a619e833701ee02a2287c5170a1e00da4b7c1a304f125a625a896892db0c1c195496b820e09e24b4c4b70f25184e178861292cf05fc406481d810a207229cc539016518ee0e2896685c30b8426746018c020faa2f6c3eb0be217b42d0863b065611dc1b84967810a259a2b7c1eb0ade02d24b3c3cd0c4522a609e88a892cb0d4425049638e52188a4b0c351094923de19688f70165257e0fc81ee8bc316842f845238a4617824aec19f11b5256e3a583ee8e8b1d1413c49578d3e12cc358494f820a21aa48ec45d0ac2161a466c759098923261a183368bef02043e68279001217da462c081038202e429987290e6e07643c0c01510490706004800b0f0106be0e081ae9157128420582988fab04cc3a147ab81ee02aa3c0c7d503b11dde10184a48ecb023419145738a4a15ca391c099012a1d0a34ec1cd09dd17e63d5857e8b1f1e2c26445558ffe15263c084568a8b04f40a7437189120eac26e42bd898a1d740ea41cf8eee02d20bec2fd06b60f8a09cc1fd03c504361bf84b3020a067c3c584c680070ffc001407389fa10bc213837b0b59000e35f829d021a000c3238641093a185c3ab87c309022322001c10d053a12cc0e780730d1e05f4373849d0c42185c001877d0eae205c2628677048604e20bec49d0966185c001875708461312039c29d021a073c13a849d0c421df4469817d0d2e01cc458866c80e7127430b87570966131c1c1837b06fe1314213807300fa020c39a417d893a18843be88d30c2e1d5c25984c706fe1a4c1c1837b098a18742b08423085619b412182bd02fa1a7215ec5f90b5905f60be8722839f073c4a7868e839f12cc24e86150c42185c39c85510a0e1df439b875711a6131c262868b06f60e0c4a4825104a6073a0dbc07d010613ba086c10d0c9105f60c481b7115504e621387650ced0436372829d0966127430b875712ae233409c810d098e127430a84b30626090424088b50ee2072c355410d893a185c3ab84b3098e233413a84b306fe0dec1c1810d084e01ce24e86170e6e188428385510c2a15d42d3858f12c6016400f8151016a059c098807309e5043624e8241090205f430b86210a0e154430a84330832147c086801f016a02e402c895e821b090413a8575057a006c05c810d0a8a14f44ad80d3039608a215ec24112c21d0a0bec24112b905860c1817d029504e61b88139010601f4214842306f61cd209cc49d0c2e1d5c25984c7093a185c39b84290856108c13a86210a0e154430a857503a612cc1bf837b057a13dc4b185550a9215040218041003e06840a881610272231448e831892c716942c7854501ce04324b0c26112b5257e0a781e912b52576131895b916a1ab43b2866e92af127430b8757053a12cc4ab84c68b1f02e4059882b0b1d255e14e895712b61b2a0e7c1cf0f25256e24e86150c2e1cdc310873912920944129838306f6141c2a8879306f612cc0e7c419039e256603e80830e85073e2ba848109f20e942a088c506321dc40e784f30036247413b80b8918b11ec18588c492af127430b87570e620a724aac1931215254e12e825f0f2525461bf887e8007071c25986150c42185c2ba877d0eae205c3ad87c3098a01ec04082cf000613cc2aa85a706d608a40bf8160929f1b144a686210939253639c877d129709441298949128f1d6c28c807b010213ba2fcc5f900fa020c27d45f9893a18742b086210a0e251c4a5443388660af42fc48cd919a1272039c1cf00e5252e13482670f2525260ce85a9820209e21c2c5a90709163e00d85ad09da14bc2c7828906321d8c185894901d602824a4c01f04c609843c94947803e068405c805b124925161c184290985250e1bd8792853b0a7433249418202241a220c44107d524fe0d187c6927b13cc40fc01b103d22d60fb827e915722d4455493b820213e22cbc597052e0fba496c16d124f05ac1698036897b11dc25d84bd059216b2485c10504f10bae01f82e480e701cc114429d8e121b94324829d05d61afa47fc19502a123ee21d82c0900b201438242eb85d6021447d42eb85d6133c48584090fba1a540e388d30e8215ac2398483090a141441282c911fe247e12386ca91bb0d1c46e48ff89961e6c469856b103623fc48380fb0202094448f490b8fba242a491c4830ff1242e24e86210efa234c34a42eb92760bac04287dd099e091c12a868a85d7101424e82670c3a158430b87370c421df4283892704d21f7417582551216234c123868a92171344210893d125a16360c4828085d7101424e82670c42141c13489270a32185c39b861d0ac21df4485858d020a0bac469892285d7134421082eb03120a0449e492d89fa16cc22e892d05e623ac4154923848e248c345493b880a127430e85610c421df43ee84cf11a6) (q (ReplayFast.packedGroup 6 0x1b2a162ca5f14ba09d405681d30f4a081c16247a594ba23945238705131a0a645328a53067a0cdc3d28091074e0ee429985dd0cc6041405983d5148301e45204a65931a0a644728a47149a0cf419b87a501220ee429986d9004a1bec08280b694bb2974531c20714c3123c3554a5d94ba297e1a18a4c94bb23942298a470942104c52687a50b0619940cf8279121603e437d839711b91e9623884750e521e9252dc48d0de5294e2468660949b123437848e584ea02b40e988e5149a081c162834314a3123c52d42c5858a123c3564a4d91ca1c245288a4d06860d4424686ee949b29345234a51820a2394523847514a60d0c528856b0e66178c2c2827909c60e9c1ea837509961c1421b8a5d0326199252ec48d0cf1294652881d494a7291c4728a4d89c21c14250845f14ad23965238a4d11ca081c52984a108220a6424786a90f6e296e24686a694a70d0c1a886ef09221aa2472c47511ca294c0ea4a5194a2293a472ca4d148e15a42b08a5909420fd43848a57084223940cf819b14a2194a52cc3510df5295e1d084ca949b123c5264a55849e1afa526c475149a075452982070d55294e527870914a309343c74a4f914611943294a4d820a291c2b587330bc6161413c819f149a128433282070822293a526c355149a081c527ca430d45293632e8a438f1a25c2520c3750abd28b6516866b0f76197a516c0ad03a611c423a81051486192c0cf88131216290421185830e521d5c51681d694871c3c375819f1485292e09a898a949326043c94a47890e1c2a522c0851069290e27f862290f721ec0ea47a58eae1e924b7c079010a25ba29bc4750a6e054226cc4d90f0d290623a8909921209e251fc3d5058e0f5a51ec6eb14770e7c1c782c092df1bdc2af86ea894f081c253490d820e25ba19cc90d067128e603d808109f528de0d988ae945f066c5174a35852a0caa0f0c24903c128ce21584c483c3022c0f04a3191aa169a1fdc44507f6065c517c42b0aa928b64cf807b11a928ae04883309453111c2194a2783f6078a512c6210931288e09781da83c307ec0f044d1873a08fc2684a21811e1da250fc10709f928760fd851694370d1419b4a19846a1332497c08f125d285e240872e942b06643c94a138ffe18b43bf8808942316940c681990a31283e0c9812f02d907360e6809303d5149e29389b6941b1c24505c23f0455277e4ef86fa9413084c0ef4a078cce23443864a058dca0214324464b8dce1a5c32587bb0df927a609e81c50a6e27a2501c551029d2146042837f098618cc316877d0b7221423bcc7790165280610181ee9007021c03f880312fd27fe35589fd84b61b2a4fdc66513f30fec38242e185c213324fbc4710989008e011885e88db1ca43ab87f303ad0c5e042831688d301f431542d788da0b5c2344167838e185431086170aea1df43ab822903aa059c26249f583b61ccc31687fe8bff061426e4045808a17fa4f9c9a9131a0a62116c7370eae270206bc0d7045927c61c884ce93df0e9429680a093db1c2c4c1c25b0d55150e1c084c88a2f022c4e5410b8a86042a162c4a1094a103410f41038042040a14fc37f095a131c313863506e216fc1838489075618b42dc83150c62178c14f81850ff203ac1ea83d100b60b1428b85af088a0bd24bac1a3130515ce24885728e3b123c38e41c1810e07022f4c48d0bd123ee121897480c7102c031415b843a056a31bc8fb0c6d1e6e3cd867c93d709e4128810709f127a61fd819f0295172e0e280850b9607aa2a7c14b0a6f153c0ea410385de040c1548537016d279e003808893cb103425449e1827a27824f1c75d0991274e21589d293c310042e249df8db2275437849dd840e07ba4edc2950bd12766215870893af0e8c268486f848a21ba4eac3f9088a17b24e9c7570991170e2e1833093a312b426e445188a211b24e7c8690f56138a4bbc5bf0e960fac45b83308c03123c14a809b12ee0faa22ac60108a9178619585e107d5224e39b8757112514863ab8520939b10ac3ff40ef81de02aa4e5c23903c1272611d89c784aa1afa4e2c24b03bd24be120892e82b71044018815a9387041441540c98102007405c4035806a03224bdc7290eae25ec0ea45ed852a12241d585ec8287050c0f549c190ae130a4dfc2490ed51f2e0a587cb093526f602a880c937705ec1ec83d500ba03b427c44d3874610d4269498782420444025406784fe09f44c380669373015c02983d6936f12041ff8496936b0bb43b745ef8686129a2afc3430645069612b825909fa145c2af85ef06f20e044c185ad034a26ce2578427098917be28b855f098e132425784b10bde1e4c21781a4936317541d9477b81360714042877b0c4526be0d185ef885217ba2e9c5d3076126b61bc83810b49050e0a180b48f4b075c3d284c68b8b123c04d82950b8a0cbc23d857383d615cc1f745c5891e149629285c48e3304140bec37f07a9018e1ad82fd056e00cc03180650e3205f24d5c7570ffd26a61a180a8934f0d44252821f0f23023c3c84995858a1e4a1d4c4b10752265426349a586f212c426349a38702268621484c8933f131c26282cf133b0de42d3499b88ba212c426860b06f20e042578739133309e412c8257132f041c3c9496b833a25aa292c52507dd26563ab85c0909321240ed4993840e1d1a3d2c0790f49) (ReplayFast.packedGroup 6 0x1fa403a42f58d6e1fe2156c5bb0ca501d613783d500ea20c435c8a5f053e29fa03ac1e7015a20c403a82ad10620bd437089690dd50bd641881e7015a145c32a86910d360ffc538849880eb01d4156c6e90e260a7c37a407580ea29b432f407594ba1bdc03a866a84df0ab436540f1936e18843be86b5102e19cc30a86350972030407886c707562444366843707422412084c6d1095a089406081e7015a03c436383ab06e217fc4888109088e0e041bc84ed09ee16bc2be826f0082039c07583d706620a5417a4333878e0eac4e886990cd20ddc2c085830b0a16ec2df87290a9a0ccc34043c78c721d5c427880a86ef1a6425683ab0cd2274448884470b761a041bb86270c6616fc3be855106671d9c297847b07ca0cca156c2ad0e0d0dde12f825d095a202c262838106f2265c21942ad83f61e8415686890cb201e44db86210efa1d6c35f42ad8f420ddc15680c10d720f1c078c0a701e10f1e52f825512d21aea156c7a106ee03043f586b881e30cf414c833b06460c941b782ad078e03c406247a183f61a543d0866492d30eac3e8887f0c2a188430f838106f218d439c85e304ba274412f84470f26041c13c892980ba0f5a3d0c37703ea029c3d0408981120cb23d0ca0b136e18842a8877d07fe02b4293c52f0b76149a297c193025e1d9c0a881db0392279a293c9b70c2a18d43418679095a21fc29383ab059e0de453743e980f216ec511867286ef1b2c54683ab060e07d4048832d0b7e185414f849904aa1c4c35f87a5045501d624c86150b7e25b41d589230c3e178c30b87370c42154431a830707fe097c12e87a100ea0df41bb83e9137225a4544879287d30ddc1be83ff052a0eac0a8814f02660fa426e84b511da169c297859312fe24a203ac25f033a01d44804a8d94d61bc2036c30f00da0cba3d7c2550d79177e3d785de9517185424c4a89888e0dc237bca5d0ded2a1e50586be913b248c44e8498950b08e411548d9895a2362541c517138d2a0611c89c6907718542df883b124529fe12a86ba94fb08ec0ef4a7b91821cfa53cc20903dd1a162dd868494ef16ec4e34a75895a0eac4058787075218c407f81070bc61e4c17483d0818307bc06081f494e708ac4e343d59416271a084c5ff07aa0f44073805b021129c61bf87a080eb14ac03a4a6f895a27444888a2894db126430b87570c2a18d42df86eb0dc212b440583ab0112097c1b8838106f20cb422385a50a5201d24cbc99714c929ae05381f494d3064c0978a6504ba097c0a88a6780a6042a462c75b0e7e094c128807f11aa231427c496992d20e94164852d12fd1e8630f85e304be18542df83ab0f42248c1ea897f020e14ac4804a65832609e2044c4990c421df423d830f0e820754099808891e304bc3b389b303b607244784a638b7619ea530c3d5147e0ddc2d2407592fe027c03a874092db0eac4b64a5f84aa1b0a3cdc4530f351ae612a86b88d130954344465984aa196252ec4ad0c31296e14f870894a716ec34149038326240a26cc10508e20dfc26c40678902019a523c2e10581049e09381150095290e4c482828e2f1c5c24586b08e071c0c24486ee945b1c5c24486f693af0d143f548e58fda1bea033c06714c1237623888d880cf019c38348c5833a27aa274c4e908b1019e5268067105b082441645498a921312438c48710e122062088298909f0dd43b247a5847e271a033c0670c911c4603f88d4887710ec4eb46d381da203231bc1ff03dd0c5e240831688eb1c1420186d8851b0a3416040678902019a204c4090db111ce24186f0869320443fb406780ce1c1a18bc48d0de90b1627184e107860ac6226804a80cf121c15884a500ce0d24526884f091e2614354406780ce0ac42528a4d0f2a0c5c4c287a5058a1c4218bc4870e2e1bb4162c08506fe2202033c2b1148e0b14526879508ea15ac282824708e6133c0338375062e1c42162c2c50d9514de1a586d880cf019c27042c58562129416288dd0df50d26381834911c913961ce86e2858b13940a082b10e8e128c2088a2d058a291c23a85370e0911d623a86230dc90ce619c84ce858b1b4c16286da8a6f04142b585e31485139615884a3148e231451684e50f761b92272c4130db2199408283f508ea009443585370dd619dc1268453099a133c22f84e50c6d28b61588a5f0949231615888c50949270e07580b691f305ec4c548e5891a1be2158ca6305610ce61c882c08563298433282030d960ac419c88dd8692293219cc6fb067211d4311856b103602144e186d9118b0d2c52647b78336242a29bc12f032614da158c2b114c11e9624786b08e23123c35242b184061b2c1588664858b11d431187330b0a15ac40d808508e604144a78835118a243413c80eb02f61dba158c4a1058a291c05681d305621c4437287bb0f4a0a6452687b70df51e96205864b0fda296a388c4bf015a11c423a8453149a067c47c84130df628140eb87330b0a18b413c84c701f20dd446e42b18942291c239847505620ce4311856b0a0a1c1438487a5149a132c22f84df077e201219cc2c50dc90ac616286e508ea188c2b5881b010a1284229841307ea0b14523847310da0dd452682b1067223e438043398ad215840cf88e485630ee438883db01f20ac419c48f988a60f2451648e591f2132a3d2c375062d0b1653082c50406)))) (q (q (ReplayFast.packedGroup 6 0x1b241bd808700fe169c46a83ae9183020c01580b6917b1d6413c48ab92b217320f0c1e10e121c144fd84ad00ee1c1c3328a1710fe2484211842904ba097c1bd889182021e4a0f0c9830e1227ec38284450d2a28bc0f0864880ef135c4f689dd00ed214e429867890af0c4c39d46b986b61ae23acc0fb0eb120a60e2862280ef01dc1e389c70e230e743f340778e1201dc33242e588720be417240778e2220a413a807713fd20a64c183c7105219220e8c739129209740e8851885cb00fc14882e4909f0d6c4558062903b278435547118d2a0954363ca850d7d176607d893a81a31ce406845b3849223ca2aac5bb0cd914f639d87110e7907860f0867c8a3f147c34a43af8e521d5c0ea8981126d0c6e012814e82bf1114256825504ba097c1d781a312020c6c29e89af034614642a9819b12ea1694313815f083d0c6e042837b063622f21d7c3af0a7b0e0c3b943af810a0ebc080846d84f2160c2fb883a875f097c12e86c7088a12b448084fd0b660c6c4a984231302155431783f90ac20bcc22c431b810a0dec26386330c5a1df42dc862306360db600a85c680ef12b41e383c904ba097c1b6838306f601dc0ce82771202254c27e8593088e17644278085095a076c40e85630ad618d440d850509ba0ebc3b183e9051101de1b6837b04be0974256807708da040448084fd0bb214f4427c13311aa171c4c5830b118114f604284ad078e0f240ed85630ad61df431a881b09ba0ebc183847d0b8e006c48a446d84be097404282790f9a160c2c281330e5214d4498898a80ef0db41c1844709b601da1b6c085095a131c23686330b0603463be8949126901de12f825d04aa021425686c90202254c28c837b061214f426386270c660db43be80d100ee188a364c2790f9a160c09986c88d9b067c12e825f0d9920ee3ab89810d911f5653e86be8f930e64265479f8536103c3cf47a1860e28d23c5c37b098d1e160c687a08eb3040428c43c7878e1bea345c6b103f219aa320c68b0cd50f1e26b827506220f1c320452b90a61a0a1e3c4d704ea0c441e3837f095a04143c283d90a5601743ac452b8e320eac1bf825f04ba096c25684c70c6618b428385b908d214aa3c2c5dd0eae23623acc4c70eb2242a367c5bb0cf919063e4870887d3020c36743c7878e1b143e483e900ea096c321862b83fa07ba1f4c25b0d0e01d432089dd0d360dfc25687850caa1a6c1bf880b0c6618b428385b908d20fa439c894887d31c641d587d4878f1b143e4862b07d2096c4af83c68d17257c35843e980ea1f24345883b07d204140c9884f06fe1e2c405484f832604143e3871290771c2452e8a770d010c76007831c8ba3174442b47c98f92272413447eb800a143a3eac25d04be096c295c9010a3214ac05081b710691f4e0fc81de8f931a54362c6c50d951ebe310877d101d1e864d98a1480bf12b4082898f03b6144c48080811292067400f85810b06161c40986350eae202c4cf83811366105c01c84dd0796017a362c6c50dc91bde09784328dd31d5c4d986c88dc3035c16046d1802e055a367c01b01711b1636286fa8d9b1b1c09986cd0ffe18cc39c877d1292262a366c0850852108c36485831292262c3c9873306f618b440546c98e5211b40eb837b126d1b1e2568085101e1f3439981010c5a202c4a2898112851b161ea86c50f761c22362c0750c911ae620884a68d6b134c160468b8c9a297432745178392145a344c5c703a919ce12c8a111331196e12c89b3142a2662038c0710ee101d603a870a8cb313bc28c810703321f22069c06f01a518e612d86b08c571a6c52e86988a2f01fc28b45ff80ba0f6203ac6cb00ea260a2a6c4990e0d14be03f862a89ab093426a423b847608aa293c5bb0cfd147e04582151395145e185886c87d30fa433444b981fe287a02dc05b021510de2dd867480b3016449443e994ba19aa1f2c5bb0cdd0f1e35786a514ba1ac21bbc9ad0a310cce0cd87c684df09443ea407580ea1c2a060c0c1052a0ff4404861509b617a2060c3fd052a0302134c71b099d0306060849480eb227c03a40c1818218520f9c1c714f503062df8a2b03e501d606080750213082425240f181d60cb2044c19d020e1f1a03ac0750d921bfc3d7866301122874349408987fe02b44db86210e7215445348a6280eb01d432d86cf07fe022403c808b0d1603c446586b481e30ffc345849d0c421df41f4408980ea1b3c32d83ff04de03040f380890d6a20c436383ab02121b140f186b509720ffc345849d01e2185431086170da218d43be87570f8627443ff8911102e0e041bc8a2882130eac25c80ad092a185430b861f0b7e18d42f1826912460dc404884470a3e031c04f80f914c214a2044c07504de1b3c32d83ff10621b1c1d580890d8a127430a861f0b7e18d42f1810900ea1b3c32d83ff04de20c436383ab01121fa4362408990621b1c41d849480eb271c03a808d00ea09bc060808906ee1c4c28b86990cd220c437a80ad066603e41d583110b761a040978a650b02160c2c285bf0c6a1ca42a689d103aa14bc23d889086670c4405680c701220cca044c26f106201d41e380890cc225a433540898a2e20c41f2808912d21a6a044c9b70c2a16fc41883e507560c4405681f5012202221f2c9b70c4215443be83ff062202b42938690878f03043e9807486ef) (ReplayFast.packedGroup 6 0x2c03e810104ba097c02c847f0932185c3ab8073001601f413b810104ba097c12d822500b211fc03583c7079212dc3358759036e154c2c8851108fe126430b87370c4215442ae85070c2a18d425a85cd09ba0004164830b07fe207c2774001810600dc0278001001e02d43b189ee8107020c20b8430810705bc20e816280fb097412f806b00b211fc24c86170eae188439c827914ca0664335807390fe01cc3ff400b8ba2002c03e808304ba13cc2ec400b80b211fc1e3806b044a1744529887f07060dec24c86170eae1ffc25686210e7218e412e825f03a61cdc30a863507921e4c1d284170baa137448b83070ec61dc4156825d0a0e01642ec8593012a16ac05a800b0511025612f825b012a07422e8c05908fe126431087390ba218e64a482ac8ba3148c041807d1265148e02c847f0932185c310873904f2141c05c80550e6e097412f84b70e4e0fa4415891880d7271c2e88058805f00bc03544d9838e230a253c4f30917021c09a81da85cb071c36040c18dca095435f82e5018212dc11f80d7100a134218cc7b50631030602c82e501820dd443f870885cb016423f84d704ea01d41e386468183016412d825508fe030432487090dca1aac35f80d10f3e122c34a86cf0cca016423f849910fe188430b837b07061df43ab88f08183016412d825508fe1b6438486e50d7e0344253869505ca19f423f84990c421df443f838306f6185c3ab86ab0c9223c43328205104e030437844a78d561924245c1fb0e810b9617286e080b31c1c02c8a72869702ac434407786aa1ae202fc24f0d5101663d2805900be10441a5807706aa18e21a5c05900be104425380590f42017c208852304ea1c0c1a5871f09161b1203bc52300b21e8426b86eb127601dc1a580670e2e1e6426c448b80ee122c03388f509b1017e38485230f0219943d086fb020a019c12a86bf047a293c33e805f0f471e8c53247818d2a1e0402c8355109d1e0629184d704ea1e0429187a109ae13644a2879910e21f4c03b86ea8fa71b94245c07709161f4a26cc68f0d261a6c26c8076928b01641a587031277135c3758a2d00ed1c0e29187a10dca135c03b84d90e05129e1aa84a71305213e3cc89828d73104425045238f4a016429186b91305148e02c87a1015a213c382893b0e121e844e386650a4618cc4e68943847a19f249dca810d2924de13286aa926b08e411e866c8d8b1a3c03384d70d8a1a3a02cc3d500b124a614c89a8924b0a640544915867e1e42482c37911b123ce3ff880b13660b3c1c248d9885e109c2d648cb8a0e24523fac37b06121fd202cc0590e0d18e625386388f03019c36245b3890e01da291c7390efa25244808465931e235403d88d680b31c243c0805904b61aac23286650913081c3ca44658a461e8412a86bf091216ec232448984ba1b6401284010b66064c36740598a461e0426b848913da1b643d086f10cca12b4033820711961bec08283ab0f0e097c12e838106f207c44ef8091052a0cc42e485c10b7e1ce43ab85db12161e1402c87269197081c4b04745887211ba244c5230f021b64378874509121bea3a2c6d90f42050412a825d0d7e1d142dd8a4e8e8b0d4401285bb0cfa064c2d983f5094116ce3a281510bb226442a545238d2a1e04291866509ae257c4f645238db21e8401285230df6041412d86ab10d2024443381930b6619f2291c4d713da07f44b042a987ae148c1544839881a1282244c48709111fae1b3830d06550bae17c843905d51f4e26c86a88f03121c3c0479f86ba00c4413879e8f73071c35f47a18e0e192413a8a7913fd02ee05d833c8f0301dc372448984ba100414a85ed0f02111c1c084888dc308f43704781852a17b41d4844712a6008c41c896a8e832a0c324470d87fa1b62366c0670d29174623f85d08d93084c4e244b7890e114c25b4659826a19620b3c4b302cd12262448a74896b12b425a43a986f20ea20f9c06703e5013e02787ea8007050400146c180ce1d02334c48912d9172e03385ca8877093421d464d891a1e8211bc23702e50b7e0338888851f0b7c14745d18e220f1a25bc9c7141603421d7c07f03c307240eb415f80b61172068c7090e0a0784068878101a2097412f83ae81a307840688077078e0f2425b815f0c9912de03b825b113e1aba0f0c0d1096e078425684990c2e1d5c4a2825f04ba21fc1bd84990c2e1d5c4c0879312ea149e08087c6896f034412e825f03c20ebe24c887f06f6185c3ab84ad128a25d436441e184b6095403b86990d7e1abc11c87d281a307841d780d10e1d12d625a84b70a4d034633580770e26101424b862104aa1b0c06883c68a4f11dc2e840d18aa21ce406883c914d2294a1d7c07703c20ebc386866704aa1b0429380d11449149e03b81e1075e199c38683c70792281c24b86210e7215445348526875f01dc1d786690d9a1e0604287410ee6126423d83830c42185c41d877d0e6e1e0440746cd875e01dc334825f0d9a0fdc25684970e5e185c4d7875706f6202a366c3af00ee19a412f825d0d930f1c1e4844507ee125c310861d0e72158413c868180b6116a1d7c6cd033e097c12e83c707920ebc44484050c42187439c856104f2016c49243af833e097c12e8255095a01dc1e383c90d7e0ebc08580510b761a0409787b8875f067c25682790b061d5c4c0880b128a)) (q (ReplayFast.packedGroup 6 0x18c18583070ee60dec04282250346079c148817908a608da112c0ed04490a46000880d05221ccc46942918b0a18b425a428781ce24aa031c70509d60c2c160800300ba01cc3b98375050e1fb414d80ad1326018c36c800300ba01cc3b98375050e1fb414d80ad1326018c27183a706220a441758a4f101e0ab42b1428789c2113427183bd0fda13ac1888275015a0b041e382b10e4a0be401e85f5050e0d92185c7ed0de10b0e07580ed036d0a1e017822303e108de22784e082fb000c34b819b126a08aa039c0030d290176039800302fa0d2c12b8259090a1264310877d10520174349417d80e6000c0be868700ce021443e849906ea0e0c31086170efa1cdc4078319002a0a1c41d86e90d5a19bc17584eb058105f60398003090a1264310877d10521fb4348809b012b1e340db4073800601cc1288253049e1a1c46987330c5a071c042834b0f86003c1c18095130225d44a08792812b1ab411b830702f901ce00180730696096412b8095096212bc18880ad0586192c18b84b1095e1a4c082837f0c260f642f385dd0e721d5c035830a8587138c270844d07ca1eec41485630b7e182437783bf07860b0402582c311710f961d38693020a0dfc38c85f90bba1a443ab88930786132402582cb11710db639c87b70aa907a627e8599105215ac40d85630e960714042806710ca02cc0f482a387e60fb4151829686971a1c3dd86a8812b000c039809485e71a643dd86fe812b02540dac7bb0df502561a5869280e702540da84b1095e11dc23884790792000c0398687010a188c3f684e30ad615a439986a7074e14142b0862d0ec62294035822509820bcc27689750b5e010a039c4b1095e11c4001825704b201cc18bc8290e6618b403582f2861712c4257843085e712c425781a30f2501ce3f6869109c6026c1d387f900e6172403589750e72169445e41b5812a1afc0018001036a1a1c03380850fda138c27086a7074e10fc18387730fea0e0c0d18225101a05fc17985a70616131421583e486170214319862d0efa16e431180830ec50bce4c08423083e189a112c0e701d623da0d1c7730706021408081a308d906d6001825704b21fb427183a700e62604035800f098a06d42bf85c90e7216944d788bc836b1a443c989af1052040427f417d8fda0a6c27183a709d61a1c35782370582188c17c85630ad616fc282864d104a1a8c143835b08160ad2068c0851052026c3bc40af835e10342374095812a095c355409580061fb427183a714a2025412c80e701d61a1c11b8085060e23da04ac0d10006000404a84e3074e1fb434a8829015e1bc2068c0030d2e1ab43f6808509c61bcc39d83a7015f158c2df857e812b203402682b080e718cc3be86270b7e15fc41486908007000c000870a80070c2c54282f30d8e094412980030966025430b8757098e0dfc37d4003815e040407c8073096602b40018095036a185a001c3110902126430b8757098e0dd4001895f0ccd02be068807309661fb423984990c2e1d5c00784c7098a0e0c38281a30bc901ce2598493062202b415887ed09c613ac1d383170932188430b87390e6e1d5c2638375070605f413c80f9000617d41b280f9001e0c0c11281b7012202bc0f8876300e607e4143865305d60b02112c0470582198401e802e82fb003c1888123009a114c00187850e4d01060828001096e05ec1b6804101da08940be88dd0bbd12de082890b0f8e160c3ab88dc86db0dfc0828001101a09cc2be807d0b0617742ff890a8563138c27083bd05610bce17984b70966093c1b644b785e60c2c542869f0d7a095c12c848509320176082837f0c3e178c1ec86170eae188439c890b001e131c44a805d095e2652179c30b0fda1d7c24c86210c2e1ce43ab84f709660944129824f001e131c1c184b70d5a01cc337824909c6138427583bd05e501ce4d9807289ef0c2c3f6875f093218542df8a850d3e182435d44b78c42185c39c8757001e12d64c0806b08631e4c4ba85a886172a1435f824f06160004359862b0e290f1e05680aa86172a1435f8707061618ac383430b849e0c2c259836d8d520d2e082837f0f1a1e1a185c0ad0fda138c1de834b0d550bce22681ab00960b0401d843902ed0ab62df864c805f06bc01740b1815e02c446542a587060742144c16f02da003401b40438086061422c8457054a0bca11bc7ed0d4d089631885e30da605f20e8c42f099106de241889c836b1d5c007898100d61e4a0b9c93110322522068c4810f8d0256240849880fb1d5c00784c70992224c25782cb09ed01ae1c189a0801f12c43c5400b884205cc33e4001938e097c12e80010016016423f849900d6185c39b86210a0e1df439c869b010a203c3118319002a020c4c585d904f2015442d400b84ba097c02c847f0932185c3ab887f06f60e0c00589b31122016443f838306f611fc24c86170eae188439c800e8017016423f84990c2e1d5c3ff887f07060dec256800104ba097c30a86350e6e18843be83c7079201f4080800b0f2617641d284170baa137448b83070ec61dc42aa808386da203a03ec0010a46002e04285548003096c035800102821904005805908fe126412e825f0c2e1d5c310873910fe26cc1bd838300e72244007c78504f1002e02c847f093201ac00080d10c2e1d5c52987ff084219f40da82368003) (q (ReplayFast.packedGroup 6 0x1f407c8001005e1afc12786a50d62255c33786a900e60e5c1a889650856066c1f183f505ce2132017c6ab00be1bec0008275015a138c3f684e1074e10fc3728965005e1bc41fa86010db102ae525873c80af015c054c6bf00c7093c3554057800209d4056870700ae018c03ec65f134e198a031c05f0d56028403187010d2619ec2158067038a066c2c7827906ea16042c185870e921ca43ab85610e7a1cec4c084c5026a01e403d84b10abe1cd437782c70136117422c83e703d5018e13a80ad12ca0d4401783f5110202a403186750cf2138c27083a7087e1802031c19b04f2161c2b088410336276422b405f8472282202bc7070cca000402f807300ae19dc33f80630cf501ce35286a900c61ab202bc00100e6019c0e2807d01561b8c37e898d09421b5c1a186ef0136095c12c84e3074e0a5429c833100f602042e4873900ae09e2055c96501430004372407d881a1c12039c68f0d261a5c031c3511071017e11c82130e9a210c373405783321d0a027c14f02761c8a026c721009500f624d86150e961c72017c35b09421294208821e803312643eb80670d0d000e20584a2800300043858003065202b400c84e30f5607d200cc02f000606ec3554003807a01f40018311015a017c031801901f2041402686ef073a277414e404d820a239200cc02f007a018c35f88d30ad2156c2b585e31036071c129825100be079c03e84e3074e0c4405680730792253c522805706ea0df426784cb0842006412680a10cf2013402786611146064c0b840a1877e028416040578a2e0f4c02b89ee81430e8c041c805099501ce47286f080c701f4020c23f0081017e017807d007a138c270808500c61afc128824f11a61a9c2b587ed077e0f0c40d805f020a01cc00c86ac80e7113430d804b05821a8c17d843510560282031c07d09c601cc04180630d4d0286057865680e7041438880730ddd020e01788290e66161413c8085038a219402a825904ae138421f81e8807b00bc04280670006028418381b5020a00f405586c10932188430b856d0efa1cdc18c82c90106173c1c383670d6e06da055c03d036a041405086ff09c60ef419480ad008702ac0fa403d836a09dc0828101005e02140508067060e089403e8001046e1b0424c81c5038e188430b861d0d521a7c3be87370ac220342688319059200f421080830b62010a11bc1b5020a01f437f86af049e1c4435f403d8d5201f4275803c814301f4017808501421fb437a86c1038e282c35d40a1800206d4082810101f600bc04280670dfe126436086150c42185c23d81c5038e07243a5877d0a0e1cdc412880d101e00540c2818109ea13ec296859901420a8c05a41b5849600bc0da87068033021405c80b3050e019c00c88d3038e241c2b1856b00aa141427e89ef097a246a00cc001101a09cc48680190af608dc2c1424b805e019c41487290c2e15320dac08500ce00040da42378b8e258a0ddc8290c1e158a0dac4990d821f1c31081c702f6141c14389bd10b5017e02f86bc83470bc41ec40d788b622dc1eb404d840e128c252841106c500be017804d0d29022604881b68083133c2db8a46807b06d4356402f8082000c34d81bb0906068c0f3802f0fa2185c16186b7036e0224082803c8113025400180d7000609440444095820224fa044c737115500f649087c70d16066c295402f8006068c24180ad005e1c0408287c7012a1f44310850702f604140f38483000602440f8868b01120fa4391402f8e1e120c249832906220ac402381230606138c27583a705820e6c01e85f506ca00bc33583ff093618542df86b7124506ee001869b0346000c31587128347000c3588003049e035e54286c280830104127807d01ae1a4435381a30de602b44e786f504961f7c377810508e624843e38661033607e442941b5858210d43e441a3849605120bec45f0995035e03e80d70d2905ce21a83a30995051626984cf0b6e0b0206bc4e3077e0b0412582e080fb000c384407389c6018e1df823f148d017611f80d70d69013638d87dc80831afc34a800304761c22001c0010e160104183814500ce02140398063028a1eec02e8041060e000c02682f30d7a27743318067010a08940f3800102e620340bd817f14c61dcc1bd808502e604bc03e88d9101e14542b585690a0a156c166816a828b017400180630d26010427183a70e32176c24685bf05e9010603181b5008101f60428001120601f407d810112cd043617d81bb0e8901f60978a0f0f4e203a026c7bb010a019c360887d0932071c1c186210c2e1af43be8737101e0c6400a86e914c5010600180630d260dfc082869100ba079c18880ad00820134325807d09660944129810d098e18cc31686310e72141c2dc85e31216243423489bb106e27bc28688c1106901f635f8003015a018c188869100820134325869306fe0414000814501da05f413c85830eae01f400789b0828b1c641b685e6809b000c031869306fe041427182c5074e0efc1e182c1009a12cc3c3404d85f6000c02e84e1009a10fc27183a700c61a4c0f387190bba1d5c2f385070e72176c3a5837f020a000c000890b11ba13240c4817b08422034057846f01d619541fa80b7028a0fb2020c0030d32000c03186930082120429f40418006018c349805d03ce0102039c4b309b1018e02e807300ce) (ReplayFast.packedGroup 6 0x1c841bb42eb9112188439c8197080a0004175437b896628cc396838a86ef261c4434149830205221b9c18508950c06033830086db0504015436b84fa045440343658efe26da1b1c83f092d00de01480370a22142a073c73904f204bc07340218042217a150c067054206642934351838e04bc1a4434b8c2e1d5c25984c50f86059c1b588d88543071c03384990c421df40ea86c104a6094415041b5895a06d21a0c47f00b10cb614a85250cd10c1616c830480ab1f2c02a814c854b0b7c39582a485870b7c25982c2860312643608617010e01fc3ab830086371ca439f431986fe1f0a18bc25304a20ddc3e1430b825e211200ac087063200540ed430189e6030a164c18508b5084e119827f0592261a0bac21b0561036e10980db02e90bee12384cc85eb071c11441b580ae06d2137c96b04dd02e6393846509f100260ed8067020a02cc05c87c701d6015400488f885e7019c3d842eb81ae2992173c37f11350b6e10a875285a310ac30342cd8932148430b42c9836209f2163c4850e5d030600080c0858718843be875b038e185c3ab84c70c2a019c44240d7892e18742b086170eae10ac4c0872f0992117425883cf01ad0afe26389050989039e2a8814b02a2039c0c08a66854b1014033812f0549078603d81e0854b10ac0ea84790e5d0a1e03387af092d030e4d982a5001e169a03ac067066e0ed41df80748177030c05d40d986e603620a1c09b010a071403385b50b7a1d242df877d0a0e07ac44781d9016a02cc14381810286002402982950edd0ac620584aa855b086c3a342a3851a0c7a150c01113150a760d0814e85230a542b9428b919e15ba032c40106350126032804906021142139c73308ee21d2125c7370eae237a11ec4750e5d08de0738a66845f04bc0e2813d0a9d08964d984c90702169a017c489005d084e11e822e83f7016437680010ca107d615f843c83d30d0c18f41bb8e961fea0dac9b3133d06960338811093102a6054808f03c502a605880a903fa1c1a058ca3b0fb902a651089bf0cfa24bc0d286cb0e121afc48a83c903f607e426b81b50cca10240c9849d0f06185431086170b7e1d5c12882530c921bc408080b1090602a20dac34f0f2106960fd81f9147624bc04781a506460d044df86650d9619f40c986cb0cca102424e86210e7207a431f890b0cf50696510892f137e07ec0fc86cb08e6199424c86210c2e069439c8757037607d438081b50d0507d64d9867c837706ec0f4c64912aa1bea0ddc63f0cf61a0c338825312920e041bc82510f25069631086170e721d5c31487010d06069433541b7873e0b020dac1e703f61a2c0d2c9550c9d05be07389c282d30b440b74045808a112a078c2c105b60c9202bc057026a263a054c3a509fa175405484c7098a23641868367065902a623b84b107620cb2015c6650e0e277405485bb005502ae2c9828a80fb1f0c3ae875a805f0d0c2508881135100ae000802f0e0e00ac05586650002081c4c984a307ea104403e86770cda19fc33a83a112c21e5403384cb0cf619e421082ed052a210422a407d894610441fa80010dca0e844b084cb08421c140cd86fb0f6e161c2b0816880571c1c017802b13ba194a015c6650e0e00bc103802b0e8e2234384402b805e1c1c05082070e8e1ef40f384d700fa03c4382802b0f6e161c2b0819b040e17bc1fa816988ba0bb436c40f18e0e18ac017407d805e1c1c050820700bf258437d402b81e200ac0cd87b70b0e158402f807d0db900ae38786f302d200aa078c68d0d2e0bb40cd87b707f2247203ec2ed07f21172039c5a70962267a02bc5c700ad00ae082802b00e6242a015c10500ce06640c6807d0056158c39985bf0c5a13144bc880d08ee03c203ec06708f211ec26286270b7e25e4078880c8057019c0eb808100f61c8c4c58873075a1424015807d098900ae31386330c6216fc28385e3066202dc1eb82a1005505a625984c5102618cc0cc818d0efa094c4a3405f8856066c3db88130b0611e425887290eae075c040805e81af0b1c1c2402f8d5600bc057c24f150d02ae3ee83a10d92197a017c02f0d5501f6258805f9366131426484790702017a039c5830b1e204c2fb872907020de423c84af00bf169c02bc1d700f613ca017c67d005e1c1c0398709020a095c12c807d00be05a40da809b01560fd42068057015e223434a85870b12066c2fb85610bc6219c06b8801136905a602f83431072015c0d2858306ea1ca42af80790e761a5202fc05f0ca902ae04d84910156015c05781a50b02160c2c3842b033616fc3ab8561098a11dc19683a7079613a2055c09b0922096412b8105131a138c1d381bb136607a40b4890b10ce160c2c487290bc626e4055416984ae0964248809b037604140c48199036e1ca439e8169098a11dc19685c90a0e1b4405b41b78b8214cc2ee8331016602dc1eb8081036d07a6248868d052a0ea419885c90b7e1ce42ed8a3f0ce506ee08286270c6618c42df87390a0e178c198890b016602dc1eb8199000e06de150876e836b017c34841a580ae02bc4e98582815f017c34b40578f6e242c02b869680fb0004347805f80ae017a039c24f0d8d017e082890b0b061ca43ab873d0e7626cc09a807b09e613ec4cf84b111b21cd41c0858e80af096412b8199034a1d74055402f800209d405680570e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x73621d867c839721bc33e41b3916219f20d5c53b0cf906a6471867c832b06ac33e403b807619f20c5c1a90cf905de0b2843c82df093433e4161836619f20a7c1770cf900fe01f867c826310e433e40ed848619f204bc2490cf9019600f88fe8037121409e83ff092a18543a481cd0c421544283874b0b7e00f40328097029a01540b0801b095607ac34e80ec812f04f40e6813109de061407681eb012e21540ca814e81db06142bc85950002072c1f782970afe136c076827080cb04f4012881500ca04c40ca818b09e605bc27c4225838a019c3eb852d0d82188430b807b0efa1d5c51c88d904490f7e19f83b907a50f7644687fe86df0f7c33e4341848e133c17d433584ca1c2c420803c86631b9437889d70e11063e093828282fb138c2708985031e0dbc0be40f78f321d3c27084e310d2117c19a80f706de132a17ec23504550646486825313d6064427c42ef873a132a15fc38100dd097e02c880904ba185c3ab86210e7212b41a0825f057e12e413c42bd895a01641a0872e84971d5c00788770992224c12584af0596004c2d140db8a8e22cc21080db115d0836120820c855f0bf41f041db88560af20e7c42b13c61cf20e4c5670e7d00a64d981ce800f064c39c827901fe25ac3be881711422032002c0050326242c4b5812f030205fc014862f0ad226cc51181d5000e072401bc7f306f20e0439a4029825e140c2ad814b080200da002c19304f203fc485896b025e146427c85530a1a001401485c703aa1ccc394862d0c2e076c3fb805883b709e407f84b913660c5c40681cf857e12c41f38998800b001c00281db0ad21ccc2ad862d0fc626cc18b403782d605b400282d3006d024e042852f0126073a154c8810bdd0a9e015863c83a312143e8852d0c42185c39c875704ae196c1c081d08463123c4ad418f81ee07c2010c5c312e1007614a859f004212342e2809b027e0072055c025020a063a027c025091a0a54200810500020fac2f985f10aa2167c2f1804f054e0abc05541b9891a02dc4bb8530831f0bbc3c682a8809f026427c818f009d04560dc867c808f08c433e4035808e045407b8034821b043433e41ad842e09fc09381ad04f90916122867c861b0a541ee8331061a02643c9444b8bf6240422544f181fe041c28c4225844a13142798479026a075225dc06709c90bd603388c6857722fc1b8415d8dca247c3c740e98576057425d82f501d213c229cc5fd11b506ee24281bb15150bfe02483d3078e0ef417f452d89620de443b41a3820e068a253c13d136e1d44253452b895e12c42d345278136129a106c11f041900f624283ff007914960a188588a4704f4253452184322792285ca590eed142614184ff9312128a18fc397063d0cbe14a87eb065e0f742d280990ba513de1af87f087d3235439e4337867e0cda096c12d07d20a0a096c12d050513d6092828289db209c37841a786be04220aac1a702a913ae38589d50e090dbe1b783c489d31c2435f867d111a1cc2094c353072e1d9208bc129022e012a272c49909b3188430b877d01871d5c24880c289130dfc24444d384a613cc0c689ea899f133c1c8880489a30c4406042ff85fe012a0c6c199031a13e2106c20d04fd131e1a782fd078d0d761ae87fc898300c41ab80ca897b0d4c19144b7833a15121f6c1ff07d912d61af84a88957026c04b859709f1129e0338862853b007c14e4417882e0e6a24ec33f064512461d784a68913019c24c86170eae003c43b889509921fcc25782cb060210ca1fec25912d6095c27c439b87fa0e6a06bc4970c421ce406b43e791b2150a1a3c34705fa0ee41f388ad07d20f621ccc58b14c90ade1cc84ca823304644b94049823204b4025403385fa0adc024803288ef0edc2714471877a138a236c12b050501be00886f708320bd4074806f09e111a6118827c88bb019c2d388d70b8e01c6038873488af0b3c20b843287930f2426744558506220c40344518482049445a444f825a070c14040d784f210ac30b875713ee035a1e6c4830f821cfa187c35f0f2d075e52c84a0803b0a54176859f0b4225f41978331003a0c3c1d6874281a3071c0eb8263079a03443bd826100a623aa218c2f9078d0dae1b588ba883f1b2c0458411800219221f6c1bf04f90fa608c804a87cf0bfc09683d887970e4c1e3406987a601a41e543e5841e244c25243e386be12921f0c35d02560f1a1efc275146d0dae100836a87bb123451a43db83fe09fa1e4c39509c90f161e483c487b30f8437d43d787be1bea1e9c3dd0df50f2e1ed86fa878f0f8c37d412982521bea096c12d0df5044e08986fa822f045c37d411982321bea1c4c3890df50cfe19f86fa868f0d1c37d435d86ba1bea181c3030df50bfe17f86fa85fb0bf437d43bb87761bea1dec3bd0df50ede1db86fa87730ee437d42f985f21bea1c9c3930df50e661cc86fa872f0e5c37d411f823e1bea091c1230df50e761ce86fa86a70d4c37d4395872a1bea1afc35f0df5049609286fa869f0d3c37d43c3837e0a021adc35b0df50ed64dd838113390ec636583a380b21c2a157c2e907020f6212fc49910fe185c1bc83810eae097c3c242ab855e0aac192439b9046276c30a438b8e521d5c1d7873d001e01ac4c08a30870f235c46a80870d110e0e10e874683f307e40f1414f927a053c00f84f886ef) (ReplayFast.packedGroup 6 0x242c0bd8105004a2524232856b1036032439180b6806b124c02e80590d960ab40098493006a05d41d840378326299412b8029897200a201ac0a9108e00dc054848f105e00d400986e50e161b6433286f1080204f4196404f84261afa01ac01309260ec41af821b006900de01b835f009e02a410d8521006b12a4236812b100e119c01a83d8817305fc50740a98926004c1d8405d80261c2a01bc0370026124c02e86cb00b21acc3aa86ec80bb211c3724037806e01742d986cb105e1bc202ec0130d6620b437c403780261c2c01b85b30d961aac123836a809f004c249817505621b2c10480590d6500de52d870a802703bc3658117038600dc027805d0d2a1d3410a84a307ea1b643328013015203dc35540a9849e1f52009c6950f2e0d343788295060e2934384837f0152189c31685bf0e9616742dc832b0046229418a83ad00da004c1f583ef03061d0a054c37f0a3e18a204ec1c70151017602e80bb0cc9017601b805d038a29e4355405d813a070c36c811701de1b2c05c805d0e1102e636784010155027607786cb0d7e071c05c8709017619940b982c1013a27c41c8816f09961d9c21085690ab6089c507409d817602e4384804f006e02741a686f1060e1afc0b982c113e205bc45181f281770e0c01b40b9809e00dc04e834d0de20c1c35f81c7022e02a603384b306fe1dd204ec6bf01de1b2c01b80758212018a027c6e5006e0d64250818f0eaa1aac09e82db0d2a07140e186d905320fd43a9811701de1b2c12b825909c210fc02786f1052a0a4447e8231013a1df42cd802307d213e2027c359017601d4078855e806f03bc22f80370d7e03bc02786cb13e605141f3404f8152013c32440ab825e064c0ea85690e66140c2c2800502a1013e3c6804e81431ccc05c406f8b061ca4037873e809f028434a811701de1b2c4c98493054e00dc35f81c30156210402740ab820a071c38484b30db200943c38a4110c9013e35f87090db2041434a81c7004a219404086f10802009408282950156013c0dc4037862202840e1811701de1b2c0be899309c2138c21f83a70c9218ac367849300561a5408288a3006e1b740128131109228f44b74037820a124c01589551206160c040807b0e521d5c3b389b3006d05f632489f3028b03bc36581c309260db414582a68143028435f823f0289028607786cb0c920284137811701ee09bc4c980ef0d96124c32482a70d2a295c07786cb03861e6c36c8401004a05f2137c1c301de1b2c249826f13e60a2c01586488517053c36c426f81de1b2c127846884871b3c35f41fd86fe0c6403e863300fe1ce43be826f0e7d070e4c680ef0fc20d8422f4117825a045a0bec12f032620f40a841318802019c14a88fd0efa1d9c23d85e0822f03bc08b813102fa070c27183bd11ca0504021821e822f070c1af86d9080205f410481310d2a019c355813d11ca138427186f1087e11341d383b7052a0fc408b82c10be20be42d083c70c9a0e4c37241c382fa03bc36584930056070c0fe821d06be197c25084e109c6090c22683b7022e0f2c160424388c20be426f83b7058107f6323863d14b220e20e1c31102fa03bc22f821d0cc9063e206866482fb129402f80ef06be117a098c0ef061e1b64098805f08bd04c6187874d03fa04c4077830f08bd04c607786cb09260a9c4f9814e825b0d6c3f040ef825a090c34a898d0dca05d407781c3100e138c1de82c5031e0a2a096c4e101de118c0e18407058a06fc08a81310cba1b54351813d025a083c0be869506ee15c4097831b0d7d0a2e20f86aa8487083c001417d8436083c32285270d29053e378881d0c9104c627081310d2a083c251846301dd04c6077812d0432086c10181150cca228c098412d89fe03ba093c73f0d7d03be0778695041e090413e40ef8ec21994093864901de1c2412188a3025a1aac09e81310db2263430d86e50de2026c2e541318d5610e40e288e90c9104b639082030eee101c0be812c81df03bc09887770d5504c609387610cca03bc0a786e50c92019c25882c1027a0a2c20582f711320b5c237843f089a108409882dd05fe228c15a837f12f60a4c2f583f285171d8433281270c9203bc0a7813d038a281403386d905322784012828b0de1053e324898d0eee1b6435589f3082103be3b08665024e192413a84d7029e26341a186d90de22784077414f824e192437282d90962053c16042d984ea135c077414f824e1b943b086650c920714255814f0816127c36c8283004a03e4435414f826211bc16c814e8963138c1db83bf0a4a1bc2255c665027a071445187670b9615a404d85030de2205429b41278e42049a21cc1e7140a19244f986f113c2263436c4047808e08aa0a7c11501da053a0c7c6f10c761922093c21b031d03be36586ab04061c2c21c84e101de11342038127148510e61018985094903be10181f101de142220fc203000510464f086f0827310e409c41df8482077a09cc4110dca107c09c44698d421a94000864283bb20c437841398272083c0ee413983ca1b2c21e81390d55117e1f086e4887b08e452a443b8d9610e612088e68823025c3b543e7849e190a1f0c4110d950e8e36581f589260e8a06dc0db0cf905960b281f482ab055433e4119823219f214bc16509d10936234867c849323ec33e42438f5219f20f5c4d50cf9)) (q (ReplayFast.packedGroup 6 0x19c24c86210aba1df439c807f0002193c073848b075e033c35880890cd61d9c5328193025e25ac2e380ff0a2613e40bf8927141d039e03f86e50d2a019c24c86170e6e18843be873914a61b0c073873f075e005409b40e7918a1b0a044c20509da02240f840db874e1b9427184d10e15035e184830706260ecc0d185d680ff1b34372837f0932185c43b852d05ce225425782cb0b4a1a54125837f0c3a158424484030f5a0bb413b82c909e1016e24083ff073101560c980e680a710ac2c2860504f2095c02d8458808b064c20280d6807b0ee4385401b8e0a06b434a888d00361c1c07888470f661b9436c837f05da132431885e30f1a0f4200dc88d00ce0b9c372811d042e08cc04686bf098212cc11e4019803209d402986bf02820714033803d027a050c00d849906fe0c0425380450c42185c07581850aa21cdc297807f04e214742bd88d500a901fe0338275095a036a00dc03d087e0064270870b003606ec3828125036500660e2806703a61b2c000801907fe125c41088450c42096412b807f11aa154427c819d0f8a08dc25b405382ba0b0c38280670966186418881c504ea0b8c029801b02e61e740d940538e0a124c0a380530231051e03382f50db20abc1a386490de2051c24a41198c421df40e981e7028209d44508115050204643ce822080a71c14001870707fe01160e28565025e03b201bc18f006e093c35f830b04761a5201bc0370e12006c0c984850a021614316860514ca095c4d98259008a101416882eb00b5011626b8141007a04f40a189b7008a18840298a02806f1c241b285850c5a00da0aec24f0d95006e0c7870b030e188425f815d0e121df445086950dca1c2c12d86cb12a20834324801b0dc90576385825b02ba063c38586cb030e18843be88a103b1057638583110e0e01641d8815d00061c2438281c303021a520ecc695038709043b541b9872e0c9a0b9ca050d8104ae0a286e5025605ca0dac28504161a5425d836e8353052c38481450dca04ac0b9820d0d29063e1ff8707000627e20c1c42b13e9051e0e2813d010a026c2e581470add06060e2817d895a04bc0ed417b80061c1a0bac5750efa1d5c009417383661364404416788ae26aa0a7c4ad08fe0aec24c41238606048c1e3414b82960e243ec813b82761c2c0a286cb02761c2c12a814d8fd21afa0a5c2c1086a0bba0a2c6cb01830304372414387fe199209dc143056e04ea0a1c435027711dc16040c38e52030a09cc13104f211e446640b988560dfc26486330aba02e4003401980ce0064244413380ce1264310861f0e72178c1e887090d560ba4296867282631e8c3b3412d900e11b208bc4190c2103de08e88ee81e303c41a6835f06c2000c36c84eb0de103c63f883a281df000c38240e585522322067c1c503aa096412b86588033079c1bf82e7003210a4211852d0c2e187c2d2824b0bc6095c27888368193071c25981da816b067c48585830e521d5c2328981134601ca01ac757006902a60c9812f0e721df42a88279075e122c0a5818109de13c2049c6170eae18843be873f0f860d2c0b38135070a033c27d406b89020fdc02ec19b01ad013e085805709f100d61d7800f00d626041c385a680670bb44cd4023936613cc1da40138e6212cc3e182bf0e7d000e05480130e16008c0018203016a1aaa011c0350006080c107869500461aac4f980c9009e04bc0ea86490de2158c04d87490a45008e001820f0d2a1b9401980230f7601740498a190e11024e21080930e12017411984350671024e37280330046000c1078695010a01740098203009e1aac064837f01de1a1407284ad004a21441168093026614cc27788e1127103be450827310d9039601986e506fe008c001820f0d2a021402e80130406013c3558685095a2144261822d026618b4299826d0b722384135891880bb1afc00182030d56099402e40c9838a1aaa05dc77d0eae06d205ac6cf00cb099435f404f800608643324033825a000c05482030066244c01a89248067013c3328013004600cc09c8695000602a410180650dca019c04286f10e160c1c35586d9038a026c0a18025114a02d41ba850703521c24256847c80cb013c33286d9006a000c05482031252053a019c01309260ec40278065081600cc30d829a80cb1b6400182030d5602ec032804f0006083c34a88a3004620542a587290de2000c1078695038a0a641018023006a26a4372808503b102ee027866480cb013c33286d90652000c1018035029d013e00180350026124c20682190d96075c0fd4033806a004c1ad80328007000c011c0350c91000e03280c901761b2c00186f10f2a1b943dd81df0d29000e001804f01ca02ec365805d0192019410982490d7e008c497829f0dc9008e20085ed088e112414a83ab090e1a5409781c70ece21ec2b1856b070216fc2cf802281cb264c332404f80ba013c355402380460c32032c06501ed034604280d080cb128c00180bb0d9600d41fa840d0cca009407780650d2a0f94228814e80cb02144518849101e15ac2b4881b0a0602d40a6806501ca04ec47540ef80061034332802501761b2c09c811501e21a5404280ef10c9000e00186d881ef017c37240f181761b2c09c8115049a1ee434a40ef81f20a0a064c70908a602ec1a086ca809f02ec3658265009d02ee00981f4816f) (q (ReplayFast.packedGroup 6 0x19940fb86ab012e0cd435f4097848208aa01fc39f007e0382047c00103be1b2a045c27f022206ac13e404984fa09fc0c5804880c3000421d405b87ea0d5436c82ed0a71000604780970c92035c33280db00c2000402d406181b602c404780d70cca09d40c980970c92117c1f0808b019e12743788483093201143e386150c2e1c1407c85bf0eae26cc0f282390d7e18a43988255059e0e141b484c700c21b62067c193020a033c3e3886108e502c613a80970162117a06dc275012e117c06d80b181621c2206dc2750116036c3b486be81b71c1c13a809708be036c52c879900c5036e25987070006023c44680d70cca064c04b88130c91035e13a808b03f209d404586ab087a079204bc2750116025c10881e2812f023c13a808b0cca025c3838a27006d025e13a808b042a078a047c275012e0794045c08b011e117a003c9430ed9001639c81930aa200140a4800681a7022404e400180021b94082839681a30f5438440cf8812217205bc201110604b201bc6ab006e1b2a01ec03d066d02d601e83d28057019c444802b0c2d02ce1c78322813302341cb83208043026407e83ad0041028621f8094813f0b840bb84cc80d30f4c034811300950276271870a812b1384385409189ce1c2a044c3bd0e15021e1e0870a80ff0efc385406f889a1c2a030c48d065d0156004805480bb000406840578906105a028c27b0455013e0308304809b08741f140439116057a014c73d0e66161412b862d0ad2156c0e28009033605c4484825900a200a4085404183a60102013c30705da071c0048043121a064428684910ad6167c4be81c1004d010e14a800900ce16042c185bf0e521934447875b075a200a01ac37f063218c42f1883701fe0bb41e8807d04a2035c04e402b8e5200d2007c259001e268c4c0897513310026004870700ba09d4021804d0276002402c870b00021b9452b807f02ca00ac1ca812f14b2013c2b4850312ba0a8c36c404f84ea002402c870b0056013402180010dca296409d8a5700fe05941ca8a2300f20c843e782c0809b041400480590e16010c03f802b14ca160c394812f00021b941d087e7024d010e384804300120164385802b0e0e000c05a870480870004372800900b21c2c384804f14b212840158141009a010c23b828d08250136004817a8087013402b8043010e1f0c1c08731134a12cc00480590e1600ac2c085830aea1ca43ad80b500dd010e00086e50086015c04387c306ea0c841c08731134a071c00480590e1600ac0828131096620cc485894904a6094412780a10aee022400181e906aa1bcc36d80b709f1022600480590e1600ac12882531292071c0a080ad03a609d411186af12961e4c1d281f10ad610642a08091103608a406980b2810f002402c870b005625343194057809a015c04086bf0d9e041400480590e1600ac0c98955026204e42c18479084e1d5c2e3899e809b002402180010dca0134383405780860004372805703710176077804e80af041400480590e1600ac48182428087013c00180430e09013e004870680870024383800900b21c2c015819f00f20004372804306aa2964082890b1206241c2c286bf0a6a20ac21b40438012016403c870b0056010c097804f0eb6090a027c0010dca1ccc2c28833063d010e13a80ad03a6002402c870b0056050400086e5094a087c0cf80790f9a03e4082839707be0f4c1de8042809b29641924023876e1c2a004c08700ce022435f804d020a12643e386210c2e187c3be85070eae178c0f080090102008c506404d81121afc000804d0e1208fc1e4404d80ce013424c86170eae18843be86150c6a0004372834f010e015c4d9805d08a6013c385825d095a21fc47985d906ce1f1c26e819908950176382847500b9013e26b8067009a1264310877d010e015c2fd86170eae26cc00086e5067e1bc41a786d908a60dcc1cd404d80021b941cb804f009a021c04a819900ce027c4804095809e021c03382f3012a027e3e08056812b0004372839704f20404480804d8e1611c4091804c809f000437280890d7e021c03387050336126419980950c42185c3be855d0eae013c3f48708809f03ec446804f00ae1314264817f02d214aa044c2a1010f019c24c86210e721df40f086cf0d7e1d6c4a5873f010204da03fc0010dca01fc1c6862480ff073416040418dca1a5403f85830186093c35f801500b21c2c020870880ff000c3728695049e095c12c807f0e521244382890d09f101fe001870503361b9434a827904ae096448684f90c0613f428c851100fe021c09a851709e5021e12b8259121a13e424885690ab615ac282819b04f213f428c851100fe154c3f18089010e0c72044c5190aa61f8c044850f0572058a044c16d02d610b4287407f838a019c1be88ed079e109422c841d08360a242ab85590ee21ccc42b40158d2a005403f86e500ce1264310877d075e033c355407f802a018c121401580fe1b9434a80db0112019c24c86170e6e18843be8739013e07ac1218705075e00542798190813f1c6c03f40898dca000432480670932188439c86150b7e022407f8a6501d6039a044c067093218843be83af0916000432481e70aba18542df8089025e13bc294809f01cf248c2768a6b0cc1022603381d50b8e13bc289818d0f8e041c278817f125901fe06d86e50d2a) (ReplayFast.packedGroup 6 0xc5a008c6cf0d7e018c003400f80021a5400380090c92003c372808d06b202cc0db80010d2a001c00487650c91003e01387090d9e1afc0008695001e03e40018705000e0024324802d006a0c6436c86330e72094c13c81fd0312056c332400f80021a5400380090c92003c046835901661b3c35f80110f12031c06580f3036e0c8406e82b3051d00460008695000e0024324820900c5003e001870500021a5400380090c9200b401387090dca0dfc00786cf0d7e00d403e86d900f20d840658253006207f4332400f80061c1400086950012192401387090412087435586650716160c1fe800f0c661df429e400b81ca1bc2003c00b0d9603b401680010d2a009c3848067000e047432480490d7e071c008870710121b0430a86210c2e21fc296807b010215d4132877d0eae0e04355808b03fe199400989810e69004602486bf0d96002c1248936800f009c384800b095a1b2c07680010d2a001c35f81c70022192400f87071012185430b887f0d8215d43ab837500f201ec04082670ffe037c06681170451007e00386bf00161b2c07686df126d00460008695038e002c02386cb01da00b442387070d82211c383801106d624da008c0270e12000434a84b3038e1c1403381ad0cca234416f872f0c2a188430b842908461df43ab81d5134a004422e400d835a1922005c6cb001a04440d580270e12000434a80490d7e03b4033801f0e0e126430b875700161cc200fc6cb001a0484088804b02f203b40d5827d023a1924013870900021a5402486bf005a000c10182190e0a1aac33280db003e01f43ad838106f215a439985030c5a098c4c08793027a0a7200fc6cb01da00340908111035609f410186ab004e1c24000869500921afc08e802d0432036c33280030e0a011c02581790c9201e400f83750abe1bc404e83c513c202cc1aa86d8803f020403d87c3039218cc31888d50efa144c131898b05e2068428d884b05a600e2006c0270e12000434a80490d7e12cc0e386cb01da019c0268649001a1c1c0d2887709321b0400883750c2a185c03c807b01be15d43ab80cd0e6208a40bf8116801b013432480270e12000434a80490d7e1b2c076802d00061b7c38286ab050206240b081ab0cca036c071803f00f201f43ad838106f215ac2b487330a0618b413089810f2616b400f851b0a2a05440068038807f1b2c07682810356011c01f809d010e0b02026c0270e12000434a80490d7e12cc0e380470d9603b40168067108e06b43838665050209fc08a82010e0a234435582df114e0b1c30a86210c2e108c214877d0eae07544d2801100e1011e37286cb005a009c38480010d2a019c0268707008e14fc35f404d804e1c2401686e500021a5402687bb0c910136076811d019d012602386ca805b000434a804d00121924094802c8077023425e402d804e1c240008695009a1b9402480090c9209d40a286cf0d7e071c259804f0d56014416187050282047c2498095013a01bc044802300960654160803b021a00b420a405180021a54004864900ce199430684ec809f079c031404d8092000434a86cb01da049402686bf038e01443728397050204540b081ab03161c143328405104201e406f80e101ea0f5c034834f009d014636580270e12000434a81b306de1c141618664800f1b2c076800680931c1c36786bf00920144365406d851e036406e405180021a54004864906be01d2024c6bf01da049436f86ab009229641cb83d3050206ac132808880931b9407681250dbe1aac000869500920a0410d81ab0c92017437883bb04ca0272026c6cb12860494003c281000e06aa013c09700a21b2c000804d004e00541888085097e1a54004864900ce0cc41d087e9011a1f4404186bf0c2a188417280b3079a16fc39c8357026a134c36c829500d9025e02886cb0002013401380150622021425f86950012192403384530336025c355833107421fa404687d109961afc30e833308420f342b080f91146035c10284c0812f014405786ca804f0144365804d0e0e000c38284bf01a2021400086950012192404b86ab021208243aa834d06c2128c37286f10db20fd41768a0b0d7e009c0cd80a90c16028422d409780a21b2c383808514aa000c11f809e809b052c382804d07ee12fc02886cb01a2000434a80970d7e0134042814b0e0a066c00480670f8a125c30e856104a2094c04a843f0d01025e1ce87e680ab0154310404d80021a5402886cb0012192438381a70d56021402688a3029619944f48704810b05bc134405180a21f6c372405180a2000434a80970c92021417e82e50d7d035e38286d908ea222a028c24705f61c1c001805102ca291a028c0510e0e08640e5409780a2091c0d6405180021a5404b88a300a2192406b8143050e1b942b281c70299035e38380d714021aaa06bc0970e0e014406d824701ad036e00189fa81af19940018705032e000434a88a301ae1e3c37240d780021a540e286650c92021445440b180021a540e280030cca28144fd88a880a3000434a80970cca019c058814300a208d41b186be80a31994058814300021a5404b806701ae1aac10088bb092e09f4310877d102e014435f40d780020c2c34a40cf843609fa058c707043603da04bc24504d1023e1a981a880c30494227828103621f92000c0610e0e0004365808f0416)))) (q (q (ReplayFast.packedGroup 6 0x1a5445186650006080c3828019032e1afc40b85690a0613dc32488db0db20d6c3bb400d8cca002c00380270e12000434a80670d960024324811f001a1b941cb83530eaa1c1c02280110e0900360008695000e009c38480670026000434a80090c92069c005c01d004e1c2400784ad0d56001c000869513fa005400680210c920894383800301de086401486270c6a11144888371074e002a006c0070d56003c00e801513fa000434a80270e121b9400f87bb0019005600080150d29007600786ab00021a5400380210c920024365801d024a00bc011802d00c9008e000869500121b2c03380290c5a1dfc011854c805f000434a80210c9200243658125000e003c355801d038a009c38486e5003e188c399862d0052000c0df81b50e0d00a601383dd0e11008600786ab000e00744fe81ad003f1aac00789fd04661afc3558265001d007600086950d5600560e280270e121994450817d0e521c1430b80030e0e0ffc0c3400f8d56000434a80270e12001c033800f0c92005411287bb0e0e1b940018705003e00bc03b86f10db20fe404d801d0b8a0a542f88631027e0ea401084410206268c3c9401f804e1c2400086950c92089438380030e0a199406d8197045d005600086950c92002436581c5000e019c0928015072e007c01187070052114c26386d900621afc386849b108a185431081350aea1df40f084f301d217ec14c8035007a1bc201ac29506e617a2008c3d308620042019c06709321efc2178427012500c6092802d84660f0a014c0010d2a002436580230e0e0e5c0928007004e1c240338705111a00a41a783d3011206f414082330f7e1afa014c0270e12000434a80090d96001c03386d906f61b0435f80790466037c14080d50379008e10c805e803f000434a81c500ce199445188a10e52185c00f870711120d2438284c70db1007e00086950cca000c38281d7032e0fd4117401580021a5432481c500ce1b9431187290c2e153432480010d2a009c3848007038a1b9431187330c5a15ac2828a0500121b2c0928003111a005410c89c106ea006435f805d0de2244c05a4019824a005e119827e802b001c001870500021a5433288a3032e02c2007c6ab004e1c24003800f011a0054365801700321c1c01b81d10cca1bc41a2801f0e0a008c20780310052043c0d7802d017e0562016c007002a1b2c00c8707004e1c240e886f1003e1c140468345081e00c4014810f0236012c03781af06760cf403f8033005a1084155846a806702341468320805b000434a80270e12019c1664029818a02940d7815680471aac013870903a21bc4000869500ce1b6424c852d0c42185c39c87570532095c32d89b314360e041d38132803f0c44013806b0e11006600a86cb00021a540138709000e000c382888d033600a4451821d0f661e2436c83f50065005e094800e802b001c08e88470e0e005400b8705112e000434a88a10e52185c4db401780021a54013870908a60a9400d8664802b04741a9839701320f1c1e982d50023008c160400f815a1aac0008695004e1c2400380670dca003c00a801100f21cec3998013004e1c2400187050336096404a843f00a5005637280010d2a1aac0e280270e120c0402087068023003c37280010d2a1aac0138709000e019c008801389ca1c1a008c11f015a000434a80270e12001c001835f0e0a22340cd80290186228c2c18603043a0d7413c825709521b6412c83f50085003e37280010d2a1aac0e280270e12001c00780790e761ccc316801106020dfc38384c900062232008c0010d2a009c38486cb00221c1400187070032199410b81bf09e900460008695004e1c2400380790e761ccc31686cb08a6004438380190cca0a5c11981ac802313dc365400f8dca000434a86ab038a009c3848007001e0c04383400f8d96000434a80270e12001c0018705001e0dfc00d88a3039d003e00187050d96086c08e800706be12d406583f5002e003c0a984f4801f000434a8665114622840cb890e800f000434a80070012192401680270e12019c00780590182004412d86ab00261bc42768345014e0cec33283ff074e125c15e86150c2e18d43ab89d11016269422b4013895a016403387d1029e185c43b852d02cd00460138709095a0164000869500121924033825b0d56004433284ed0fa2053c310844310ee14b439c8381121a254a008c45300b2000434a80270e12019c444819f11a2185c15e87c50eae10a42118107134a254a007c0010d2a001c00486490d9e1afc031801303ba004c0008695000e002432480150236043c025800f0e0e00b436786bf0022018c0138709003e19940f680bd02a9005636786bf00021a5400380090c92004c03181dd000e003c3838001005a005436786bf0022004c013870909661a540048649011a019c3e8801f0c2e21dc29686650eae0e0426087310db2015c219401180261b3c35f80010d2a001c0048649005a003c38380270e1200440ee84b300ce1f44310861710ee14b439c87570702094c48682511491004e36786bf00021a5400380090c9200b40078707004e1c240098063040a1994546801f838e019c3e886150c42185c360852d02e9004e01387090d9e1afc259800f0e0e000434a800700121924016806708a6004410286651112067c46886170e5e1f143ab8423020e) (ReplayFast.packedGroup 4 0x1a5433282a50e0a0494005812b011e0dac1cb84c7011a02641e9823300d9003e09280050016001c0008695004e1c2400187050a16060c0648a050d7e08cc45d400d8cca00140008695000e1b2c02c814300ce015424b40058016001431b80010d2a1b2c00280110015001600680010d2a009c384800700ce1994451800f0e0e0014324887909320e0431086170efa1d5c4c789b300e5001600286cb000e009c38480010d2a19940078707054a1c14005811d04021152007c0050d96003c372800700021a544518665001a002c01387090006211c1018705111a192425184a5032e016a002c00700021a544518665001a009c38480130e0e001431089b68027003c37280010d2a0024324808d0cca001c0c9800d0016009c384800306b208243c48705111a02cc1fa80ab08f220b40f88549014610fc1e28090801f001c000869511461994006800b004e1c24033837f0f7613640e4864909321afc383800304121c1405c86cb023a005a006c00b00021a54006800f0d960046004889f0c91003e09281ff0506034c0de400d8016001c013870900021a54332800d024a003c1cb850b0e0e0a9438284c70db20d4435f823300c1003e005800d000e000434a88a30cca009c38486e5001e1c1c01583ff0e0a0a1c05b8648801f002c00680070002)) (q (ReplayFast.packedGroup 3 0x1a540138709001e002425d801107da08cc01986be8023003c0138709000a001c4468a128013001400086950d960514004839700761922007c00d000a002c0008695000e1c1c02c80030d9600a4092889f0c66192428583db0efa1b9411988d30d7d0036002800700021a540138709001a0044383800f0027192440486210176185a007c00f001608040f74011800e19940138709000a000c1fd8704801f003400280270e12001c12f86ca801b001c00086951146199400280270e120034092800f0e0e0a9438280110c9212ec3728397098e0ffc36c818706a2009431086bf0aa208cc2c681508023001c01387090002) (q (ReplayFast.packedGroup 1 0xe004800d000a002c0008695004e1c24003870700b2000c07782070d96223400d80290c9218bc3dd85610dca1ef43f786d88013003400580070002) (ReplayFast.packedGroup 0 0x2c00380010d2a009c3848005001a0024001889f0025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2072113 : (runProg 6 (evenMask 217) (s2072113,get4 s2072113 0) p2072113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h44 h50 h58 h64 h66 h73 h113 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u78 := (R (R (R Z3974 u14 14) u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have good : Claims4 f s2072113 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1426,(R u51 Z2657 51),Z3826⟩,⟨Z454,(R (R Z1656 u95 95) u128 128),(R u57 (R u51 Z3001 51) 57),Z4014⟩,⟨Z775,Z2056,Z3333,Z4151⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2343,Z3614,(R u31 (R u7 Z1146 7) 31)⟩⟩,⟨⟨Z159,Z1444,Z2753,Z3864⟩,⟨(R Z519 u3 3),Z1825,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4035⟩,⟨(R u78 Z798 78),(R Z2165 u105 105),Z3390,(R u78 Z798 78)⟩,⟨Z1201,(R u78 Z2374 78),Z3658,Z1201⟩⟩,⟨⟨(R u7 Z304 7),(R u78 Z1538 78),(R u51 Z2807 51),Z3942⟩,⟨Z582,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3166,Z4061⟩,⟨Z970,Z2251,Z3446,Z970⟩,⟨Z1227,Z2424,Z3718,Z1227⟩⟩,⟨⟨(R u71 Z364 71),(R u31 Z1564 31),Z2891,Z3991⟩,⟨(R u78 Z704 78),(R u101 Z1939 101),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z4132⟩,⟨(R (R Z1046 u5 5) u17 17),Z2269,Z3555,(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z2486 u128 128),Z3761,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1430,Z2667,Z3830⟩,⟨(R Z462 u14 14),(R (R Z1735 u33 33) u50 50),(R u57 Z3011 57),Z4018⟩,⟨(R Z779 u14 14),(R u57 Z2070 57),Z3351,(R (R Z4156 u50 50) u114 114)⟩,⟨Z1182,Z2358,Z3618,Z1182⟩⟩,⟨⟨(R Z163 u3 3),(R Z1472 u30 30),Z2767,Z3874⟩,⟨(R (R Z540 u67 67) u73 73),(R Z1843 u44 44),(R (R Z3103 u123 123) u128 128),Z4043⟩,⟨Z802,Z2170,Z3424,Z802⟩,⟨Z1210,Z2383,Z3666,Z1210⟩⟩,⟨⟨(R u71 Z321 71),(R u78 Z1543 78),(R u51 Z2824 51),(R (R Z3954 u50 50) u114 114)⟩,⟨Z597,(R u37 Z1910 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4072⟩,⟨(R Z991 u28 28),Z2255,Z3495,(R Z991 u28 28)⟩,⟨(R u57 Z1245 57),Z2435,Z3724,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z369 71),(R u31 Z1569 31),(R Z2907 u128 128),Z3996⟩,⟨(R u31 (R u7 Z719 7) 31),Z2022,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4137⟩,⟨Z1089,(R u37 Z2281 37),Z3568,Z1089⟩,⟨(R u31 Z1358 31),(R u51 Z2613 51),Z3784,(R u31 Z1358 31)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1434,Z2693,Z3841⟩,⟨Z493,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u57 Z3015 57),Z4026⟩,⟨(R u78 Z787 78),Z2117,Z3373,Z4164⟩,⟨Z1191,(R u78 Z2365 78),Z3633,Z1191⟩⟩,⟨⟨Z187,Z1528,(R Z2774 u50 50),Z3878⟩,⟨Z551,Z1850,(R u57 Z3111 57),Z4048⟩,⟨Z876,(R Z2195 u44 44),Z3432,Z876⟩,⟨Z1217,(R Z2406 u39 39),Z3691,Z1217⟩⟩,⟨⟨(R u7 Z336 7),(R u31 Z1555 31),(R (R (R Z2858 u103 103) u115 115) u117 117),Z3959⟩,⟨(R (R Z620 u5 5) u14 14),(R u37 Z1914 37),(R (R Z3208 u125 125) u128 128),Z4077⟩,⟨(R Z996 u28 28),Z2261,Z3515,(R Z996 u28 28)⟩,⟨(R Z1256 u17 17),(R (R Z2456 u44 44) u64 64),Z3746,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z396 1),(R u31 Z1577 31),(R u57 Z2919 57),Z4001⟩,⟨(R u71 Z740 71),Z2031,Z3321,(R (R Z4141 u50 50) u114 114)⟩,⟨(R Z1102 u30 30),(R u101 Z2311 101),Z3574,(R Z1102 u30 30)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),(R u51 Z2619 51),Z3791,(R (R (R Z1390 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z152,Z1438,(R u37 Z2710 37),Z3860⟩,⟨Z500,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4031⟩,⟨Z794,(R (R Z2141 u44 44) u58 58),Z3384,Z794⟩,⟨Z1196,Z2369,Z3651,Z1196⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u78 Z1532 78),Z2795,Z3882⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1876 37),(R u57 Z3118 57),Z4056⟩,⟨(R (R Z889 u17 17) u50 50),(R Z2218 u105 105),Z3437,(R (R Z889 u17 17) u50 50)⟩,⟨Z1223,Z2414,Z3710,Z1223⟩⟩,⟨⟨(R u7 Z342 7),(R u31 Z1559 31),(R Z2883 u64 64),Z3983⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1935 101),(R u31 Z3230 31),(R (R Z4108 u50 50) u114 114)⟩,⟨(R Z1021 u83 83),Z2265,Z3530,(R Z1021 u83 83)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3757,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z440,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2925 57),Z4009⟩,⟨Z758,Z2051,Z3325,Z4146⟩,⟨Z1129,Z2332,Z3608,Z1129⟩,⟨Z1422,(R u51 Z2653 51),Z3816,Z1422⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1427,Z2664,Z3827⟩,⟨Z455,(R (R Z1657 u95 95) u128 128),(R u57 Z3002 57),Z4015⟩,⟨Z776,Z2057,Z3335,Z4152⟩,⟨(R u7 Z1148 7),Z2346,Z3615,(R u7 Z1148 7)⟩⟩,⟨⟨Z160,Z1446,Z2755,Z3866⟩,⟨Z525,Z1828,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4038⟩,⟨(R u78 Z799 78),(R (R Z2166 u105 105) u122 122),Z3395,(R u78 Z799 78)⟩,⟨Z1202,(R u78 Z2375 78),Z3661,Z1202⟩⟩,⟨⟨(R u7 Z305 7),(R u78 Z1540 78),Z2808,Z3943⟩,⟨Z588,Z1905,(R (R Z3179 u58 58) u64 64),Z4063⟩,⟨Z973,Z2252,Z3469,Z973⟩,⟨Z1228,Z2427,Z3719,Z1228⟩⟩,⟨⟨(R u71 Z365 71),(R u31 Z1565 31),Z2892,Z3992⟩,⟨Z705,(R u101 Z1940 101),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z4133⟩,⟨(R (R Z1049 u5 5) u17 17),Z2271,Z3563,(R (R Z1049 u5 5) u17 17)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R Z2487 u128 128),Z3762,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1431,Z2690,Z3832⟩,⟨(R u78 Z478 78),(R (R Z1737 u33 33) u50 50),(R u57 Z3012 57),Z4019⟩,⟨(R Z780 u14 14),(R u57 Z2074 57),Z3352,(R (R Z4157 u50 50) u114 114)⟩,⟨Z1183,(R u78 Z2359 78),Z3619,Z1183⟩⟩,⟨⟨(R Z164 u3 3),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z2768,Z3875⟩,⟨(R (R Z541 u67 67) u73 73),Z1845,(R (R Z3104 u122 122) u128 128),(R (R Z4044 u50 50) u114 114)⟩,⟨Z803,(R Z2191 u44 44),Z3425,Z803⟩,⟨Z1212,Z2388,Z3668,Z1212⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u78 Z1545 78),(R Z2830 u39 39),Z3956⟩,⟨Z598,(R u37 Z1911 37),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4073 u50 50) u114 114)⟩,⟨(R Z992 u28 28),Z2257,Z3509,(R Z992 u28 28)⟩,⟨(R u57 Z1248 57),Z2437,Z3733,(R u57 Z1248 57)⟩⟩,⟨⟨Z386,(R u31 Z1571 31),Z2908,Z3997⟩,⟨(R u31 (R u7 Z722 7) 31),Z2025,Z3317,Z4138⟩,⟨(R Z1097 u30 30),(R u37 Z2285 37),Z3569,(R Z1097 u30 30)⟩,⟨(R Z1365 u28 28),(R u51 (R Z2615 u49 49) 51),Z3786,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1435,(R (R Z2696 u114 114) u115 115),Z3854⟩,⟨Z496,Z1765,Z3052,Z4027⟩,⟨(R u78 Z788 78),Z2124,Z3375,Z4165⟩,⟨Z1193,Z2366,Z3635,Z1193⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u78 Z1529 78),(R Z2776 u50 50),Z3879⟩,⟨(R (R Z569 u28 28) u44 44),Z1860,(R u57 Z3112 57),Z4049⟩,⟨Z878,Z2196,Z3433,Z878⟩,⟨Z1219,(R Z2408 u39 39),Z3696,Z1219⟩⟩,⟨⟨(R u7 Z339 7),(R u31 Z1556 31),Z2859,Z3980⟩,⟨(R (R Z621 u5 5) u14 14),(R u37 Z1915 37),(R (R Z3209 u122 122) u125 125),Z4105⟩,⟨Z1015,Z2262,Z3519,Z1015⟩,⟨Z1288,(R Z2457 u44 44),Z3752,Z1288⟩⟩,⟨⟨(R u1 Z398 1),(R u31 Z1579 31),(R u57 Z2921 57),Z4002⟩,⟨(R u71 Z742 71),(R Z2033 u39 39),Z3322,Z4143⟩,⟨(R (R Z1124 u82 82) u85 85),(R u101 Z2317 101),Z3577,(R (R Z1124 u82 82) u85 85)⟩,⟨(R (R (R Z1391 u83 83) u89 89) u123 123),(R u51 (R Z2620 u49 49) 51),Z3792,(R (R (R Z1391 u83 83) u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z155,Z1439,(R u37 Z2714 37),Z3861⟩,⟨Z503,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R Z3076 u28 28) u44 44) u58 58),Z4032⟩,⟨(R u78 Z795 78),(R Z2142 u58 58),Z3385,(R u78 Z795 78)⟩,⟨Z1197,(R u78 Z2370 78),Z3652,Z1197⟩⟩,⟨⟨(R u78 Z287 78),Z1533,Z2799,Z3883⟩,⟨Z575,(R u37 Z1885 37),(R u57 Z3123 57),Z4057⟩,⟨(R u51 Z924 51),(R (R Z2219 u105 105) u123 123),Z3439,(R u51 Z924 51)⟩,⟨Z1224,Z2415,Z3713,Z1224⟩⟩,⟨⟨(R u7 Z343 7),(R u31 Z1560 31),(R Z2884 u64 64),Z3984⟩,⟨(R u78 Z680 78),(R u101 Z1936 101),(R u31 Z3231 31),Z4110⟩,⟨(R Z1022 u82 82),Z2266,Z3531,(R Z1022 u82 82)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2482 u128 128),Z3758,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z443,Z1646,(R u57 Z2928 57),Z4010⟩,⟨Z764,Z2053,Z3327,(R (R Z4147 u50 50) u114 114)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2335,Z3609,(R u31 (R u7 Z1137 7) 31)⟩,⟨Z1423,(R u51 Z2654 51),Z3821,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1428,Z2665,Z3828⟩,⟨Z456,(R Z1658 u128 128),(R u57 Z3003 57),Z4016⟩,⟨Z777,(R Z2060 u103 103),Z3337,(R (R Z4154 u50 50) u114 114)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z2351 u14 14),Z3616,(R u31 (R u7 Z1149 7) 31)⟩⟩,⟨⟨Z161,Z1447,Z2757,Z3868⟩,⟨Z526,Z1830,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4041⟩,⟨(R u78 Z800 78),(R (R Z2167 u105 105) u122 122),Z3397,(R u78 Z800 78)⟩,⟨Z1205,Z2376,Z3663,Z1205⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1541,(R u51 Z2811 51),Z3948⟩,⟨Z594,(R u37 Z1906 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4070⟩,⟨Z976,Z2253,Z3470,Z976⟩,⟨(R u57 Z1239 57),(R Z2430 u103 103),Z3721,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z366 71),(R u31 Z1566 31),Z2897,(R (R Z3993 u50 50) u114 114)⟩,⟨(R u7 Z710 7),Z1957,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z4134 u50 50) u114 114)⟩,⟨Z1076,Z2273,Z3564,Z1076⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u51 Z2600 51),Z3763,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1432,Z2691,Z3833⟩,⟨(R u78 Z479 78),Z1749,(R u57 (R u51 Z3013 51) 57),Z4022⟩,⟨(R Z782 u14 14),(R u57 Z2076 57),Z3353,Z4162⟩,⟨Z1184,Z2361,Z3620,Z1184⟩⟩,⟨⟨Z185,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2769,Z3876⟩,⟨Z546,Z1848,(R u57 Z3106 57),Z4046⟩,⟨Z804,(R Z2193 u44 44),Z3427,Z804⟩,⟨Z1213,Z2389,Z3670,Z1213⟩⟩,⟨⟨Z334,(R u78 Z1546 78),Z2841,Z3957⟩,⟨Z599,(R u37 Z1912 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4075⟩,⟨(R Z994 u28 28),Z2259,Z3510,(R Z994 u28 28)⟩,⟨(R u57 Z1251 57),Z2439,Z3742,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z389 1),(R u31 Z1572 31),(R Z2910 u128 128),Z3999⟩,⟨(R u31 (R u7 Z725 7) 31),Z2028,Z3318,Z4139⟩,⟨(R Z1098 u30 30),Z2299,Z3570,(R Z1098 u30 30)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u95 95),(R u51 (R Z2616 u49 49) 51),Z3787,(R (R (R Z1388 u83 83) u89 89) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1436,(R (R Z2697 u114 114) u115 115),Z3858⟩,⟨Z497,(R u51 Z1773 51),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R Z4028 u50 50) u114 114)⟩,⟨Z790,(R (R Z2138 u44 44) u58 58),Z3380,Z4166⟩,⟨Z1194,Z2367,Z3644,Z1194⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1530,Z2793,Z3880⟩,⟨(R (R Z570 u28 28) u44 44),Z1865,(R u57 Z3116 57),Z4050⟩,⟨Z881,Z2203,Z3434,Z881⟩,⟨Z1221,Z2409,Z3707,Z1221⟩⟩,⟨⟨(R u7 Z340 7),(R u31 Z1557 31),(R Z2880 u64 64),Z3981⟩,⟨(R u78 Z628 78),(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128),Z4106⟩,⟨(R (R Z1017 u82 82) u83 83),Z2263,Z3524,(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3754,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z401 1),Z1606,(R u57 Z2922 57),Z4005⟩,⟨(R u71 Z746 71),(R Z2034 u39 39),Z3323,Z4144⟩,⟨(R Z1126 u85 85),Z2329,Z3589,(R Z1126 u85 85)⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z2647,Z3801,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z156,Z1440,(R u37 Z2716 37),Z3862⟩,⟨Z509,Z1818,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4033⟩,⟨(R u78 Z796 78),(R (R Z2143 u44 44) u58 58),Z3386,(R u78 Z796 78)⟩,⟨Z1199,(R u78 Z2371 78),Z3654,Z1199⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1534 78),(R (R Z2802 u114 114) u117 117),Z3940⟩,⟨Z577,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3124 57),Z4058⟩,⟨(R u51 Z926 51),(R (R Z2220 u105 105) u123 123),Z3443,(R u51 Z926 51)⟩,⟨Z1225,Z2418,Z3715,Z1225⟩⟩,⟨⟨(R u7 Z344 7),(R u31 Z1562 31),(R Z2885 u64 64),Z3987⟩,⟨(R u78 Z700 78),(R u101 Z1937 101),(R Z3232 u64 64),Z4112⟩,⟨Z1032,Z2267,Z3534,Z1032⟩,⟨(R (R Z1335 u82 82) u89 89),(R Z2484 u128 128),Z3759,(R (R Z1335 u82 82) u89 89)⟩⟩,⟨⟨Z444,(R (R Z1654 u95 95) u128 128),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R Z4011 u50 50) u114 114)⟩,⟨Z765,Z2054,Z3328,Z4149⟩,⟨(R u7 Z1139 7),Z2340,Z3610,(R u7 Z1139 7)⟩,⟨Z1424,(R u51 Z2655 51),Z3823,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1429,Z2666,Z3829⟩,⟨Z460,Z1712,(R u57 (R u51 Z3010 51) 57),Z4017⟩,⟨Z778,(R u57 Z2067 57),Z3339,(R (R Z4155 u50 50) u114 114)⟩,⟨(R u71 Z1165 71),(R Z2353 u14 14),Z3617,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z162 u3 3),(R u31 Z1462 31),Z2762,Z3873⟩,⟨Z529,(R Z1842 u44 44),(R (R Z3102 u122 122) u123 123),Z4042⟩,⟨Z801,(R (R Z2168 u105 105) u122 122),Z3412,Z801⟩,⟨Z1209,Z2382,Z3665,Z1209⟩⟩,⟨⟨(R u71 Z320 71),(R u78 Z1542 78),(R u51 Z2817 51),Z3951⟩,⟨Z595,(R u37 Z1907 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4071⟩,⟨Z986,Z2254,Z3488,Z986⟩,⟨(R u57 Z1242 57),(R Z2432 u103 103),Z3722,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z368 71),(R u31 Z1568 31),Z2904,Z3995⟩,⟨(R u31 (R u7 Z713 7) 31),Z2011,(R (R (R Z3262 u95 95) u123 123) u128 128),Z4136⟩,⟨Z1083,(R u37 Z2278 37),Z3566,Z1083⟩,⟨Z1341,(R u51 Z2601 51),Z3764,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1433,Z2692,Z3835⟩,⟨(R u78 Z485 78),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 (R u51 Z3014 51) 57),Z4025⟩,⟨(R u78 Z785 78),(R u57 Z2080 57),Z3372,Z4163⟩,⟨Z1187,(R u78 Z2362 78),Z3632,Z1187⟩⟩,⟨⟨Z186,(R (R (R Z1497 u85 85) u95 95) u125 125),Z2773,Z3877⟩,⟨Z547,Z1849,(R u57 Z3110 57),Z4047⟩,⟨Z875,(R Z2194 u44 44),Z3430,Z875⟩,⟨Z1215,(R Z2404 u39 39),Z3689,Z1215⟩⟩,⟨⟨(R u7 Z335 7),(R u31 Z1554 31),(R (R (R Z2855 u103 103) u115 115) u117 117),Z3958⟩,⟨Z618,(R u37 Z1913 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4076⟩,⟨(R Z995 u28 28),Z2260,Z3512,(R Z995 u28 28)⟩,⟨(R u57 Z1254 57),Z2450,Z3745,(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z392 1),(R u31 Z1574 31),(R Z2911 u128 128),Z4000⟩,⟨(R u71 Z736 71),Z2029,Z3319,Z4140⟩,⟨(R Z1100 u30 30),(R u101 Z2304 101),Z3572,(R Z1100 u30 30)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R u51 (R Z2618 u49 49) 51),Z3789,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z1437,(R u37 Z2703 37),Z3859⟩,⟨Z499,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4030⟩,⟨Z791,(R (R Z2140 u44 44) u58 58),Z3382,Z4167⟩,⟨Z1195,(R u78 Z2368 78),Z3645,Z1195⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1531,Z2794,Z3881⟩,⟨(R (R Z571 u28 28) u44 44),Z1869,(R u57 Z3117 57),Z4053⟩,⟨(R (R Z887 u17 17) u50 50),(R (R Z2217 u105 105) u123 123),Z3436,(R (R Z887 u17 17) u50 50)⟩,⟨Z1222,Z2411,Z3708,Z1222⟩⟩,⟨⟨(R u7 Z341 7),(R u31 Z1558 31),(R Z2881 u64 64),Z3982⟩,⟨(R u78 Z635 78),(R u101 Z1934 101),Z3211,Z4107⟩,⟨(R (R Z1019 u82 82) u83 83),Z2264,Z3527,(R (R Z1019 u82 82) u83 83)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3756,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z404 1),(R u31 Z1614 31),(R u57 Z2924 57),Z4008⟩,⟨(R u71 Z749 71),Z2049,Z3324,Z4145⟩,⟨(R Z1128 u82 82),Z2330,Z3593,(R Z1128 u82 82)⟩,⟨Z1421,(R u51 Z2652 51),Z3811,Z1421⟩⟩⟩,⟨⟨⟨Z158,Z1441,(R Z2722 u49 49),Z3863⟩,⟨(R Z514 u3 3),Z1819,Z3098,Z4034⟩,⟨(R u78 Z797 78),(R (R Z2164 u105 105) u122 122),Z3388,(R u78 Z797 78)⟩,⟨Z1200,(R u78 Z2373 78),Z3656,Z1200⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1536 78),Z2806,Z3941⟩,⟨Z578,(R u101 Z1891 101),Z3158,(R (R Z4059 u50 50) u114 114)⟩,⟨(R u51 Z935 51),Z2250,Z3445,(R u51 Z935 51)⟩,⟨Z1226,Z2420,Z3716,Z1226⟩⟩,⟨⟨Z360,(R u31 Z1563 31),Z2886,Z3990⟩,⟨(R u78 Z701 78),(R u101 Z1938 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4113⟩,⟨(R (R Z1044 u5 5) u17 17),Z2268,Z3545,(R (R Z1044 u5 5) u17 17)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R Z2485 u128 128),Z3760,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z450,(R (R Z1655 u95 95) u128 128),(R u57 Z3000 57),Z4013⟩,⟨Z768,Z2055,Z3331,Z4150⟩,⟨(R u31 (R u7 Z1143 7) 31),Z2341,Z3613,(R u31 (R u7 Z1143 7) 31)⟩,⟨Z1425,(R u51 Z2656 51),Z3824,Z1425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2072113 ok2072113)
