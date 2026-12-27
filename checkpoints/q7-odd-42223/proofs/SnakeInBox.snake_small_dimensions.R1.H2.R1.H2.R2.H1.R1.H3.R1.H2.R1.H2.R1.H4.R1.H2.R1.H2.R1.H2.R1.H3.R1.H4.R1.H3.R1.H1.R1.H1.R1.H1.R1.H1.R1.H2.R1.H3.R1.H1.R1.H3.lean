import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2475727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (lf 3422871587) (lf 14027432133) (lf 9372026984762365821102)) (node (node (lf 647199) (lf 17047617662) (lf 647199) (lf 647199)) (lf 59926672416811) (lf 123709622395033) (lf 1157564759124345024)) (node (lf 30238247673875) (lf 3691397158) (lf 122610245099679) (lf 3342667)) (node (lf 121506572230797) (lf 11953868503918762827780) (lf 132506789404873) (lf 13087506460))) (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 1695943) (lf 9445818463007429755056)) (node (lf 5435957261) (lf 3154468903) (lf 122060556427418) (lf 3211529)) (node (lf 118209782210711) (lf 549471593488007194) (lf 123709890961617) (lf 3178861)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 4501501009324950700074) (lf 109962706092076))) (node (node (node (lf 1368199) (lf 1966159) (lf 1368199) (lf 1368199)) (lf 15503581351) (lf 132506252353681) (lf 8523833403)) (node (lf 14027202705) (lf 106114751783085) (lf 105180088500219139439820828) (lf 3244315)) (node (lf 119309428072601) (lf 17114292399) (lf 1876069) (lf 13422878792)) (node (lf 53328528777241) (lf 114912455598217) (lf 139104396091627) (lf 13893025846))) (node (node (node (lf 42334217805837) (lf 16107880534) (lf 42334217805837) (lf 42334217805837)) (lf 1400875) (lf 46734747664404) (lf 8523825246)) (node (lf 46730922074131) (lf 483379) (lf 69825498701915) (lf 3326251)) (node (lf 102814874558611) (lf 12953526449) (lf 495453140528414758) (lf 13087473688)) (node (lf 106113677893785) (lf 1695949) (lf 9298240007368015970476) (lf 123157785346106)))) (node (node (node (node (lf 1204357) (lf 1597524) (lf 1204357) (lf 1204357)) (lf 93469629776035) (lf 15906480325) (lf 132507192107185)) (node (lf 1302673) (lf 97318390292621) (lf 123159866572952) (lf 3162371)) (node (lf 47832446984211) (lf 12282290327) (lf 9371950412022486253726) (lf 3227987)) (node (lf 990879889489084564) (lf 125907571875973) (lf 16175145189) (lf 10469670940))) (node (node (node (lf 10000343173) (lf 138551887888456) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 53331750395977) (lf 811091)) (node (lf 3288604689) (lf 16040468655) (lf 68725718605909) (lf 3211535)) (node (lf 18143619768329) (lf 12953542839) (lf 9445746397716005191888) (lf 3309935)) (node (lf 1302683) (lf 44535120437257) (lf 130857723322538) (lf 117659287601196))) (node (node (node (lf 1188963496839159812) (lf 17046683727) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11879637157) (lf 8855446076609906966672) (lf 68727732019293)) (node (lf 1812111379) (lf 132504104607919) (lf 123709890977949) (lf 3277089)) (node (lf 7969822190145161576596) (lf 864793395251757214) (lf 486445941139456068) (lf 14362402902)) (node (lf 53328528744465) (lf 119311039013001) (lf 139104127639725) (lf 125356540198966))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 51682885648454) (lf 140754603065566)) (node (lf 46731190542357) (lf 3691405347) (lf 69825364451415) (lf 3326257)) (node (lf 120409073901723) (lf 17248559265) (lf 130857454854310) (lf 10201235480)) (node (lf 123708011454621) (lf 1794255) (lf 69826438324271) (lf 138550948364346)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 6778298403) (lf 15906480269) (lf 141303419347153)) (node (lf 1433735) (lf 8707655931444491223180) (lf 8255152219) (lf 3227907)) (node (lf 10256777044239291965458) (lf 12416639129) (lf 53332622934096) (lf 3244381)) (node (lf 1302559) (lf 1026932878448541828) (lf 1925227) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 14362001487) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 12396644407632502292496) (lf 2072805)) (node (lf 9731940489) (lf 1433767) (lf 68725987057749) (lf 3326223)) (node (lf 17593863929864) (lf 12953510063) (lf 9445746397715736690848) (lf 3219847)) (node (lf 1826975) (lf 468418346611163144) (lf 68726792478765) (lf 16107536428))) (node (node (node (lf 10268778629) (lf 15301640276) (lf 10268778629) (lf 10268778629)) (lf 15637815461) (lf 6107619411) (lf 68727664902236)) (node (lf 3422740499) (lf 106114751766673) (lf 139103322218653) (lf 3211559)) (node (lf 1269787) (lf 1144019870683611294) (lf 15638241445) (lf 1966215)) (node (lf 87046200935750735069642768) (lf 8560262138234951729288) (lf 139104396091597) (lf 139650191573046))) (node (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 129204227498147) (lf 122060287959238) (lf 141304358904033)) (node (lf 5704491029) (lf 3422855189) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 981886983952621714) (lf 1613893) (lf 1908841) (lf 126454038577176)) (node (lf 123708011454609) (lf 1925339) (lf 132507192090855) (lf 12885549120)))) (node (node (node (node (lf 873787397950718084) (lf 13422420040) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778298373) (lf 647239) (lf 9445818464107210014896)) (node (lf 927837191354318982) (lf 1433647) (lf 6376087579) (lf 3293443)) (node (lf 118209782161559) (lf 32438948806682) (lf 53332488618016) (lf 3244383)) (node (lf 2080595991) (lf 1468229558850879559) (lf 7315742763) (lf 100067101294636))) (node (node (node (lf 13221798021) (lf 15301640271) (lf 13221798021) (lf 13221798021)) (lf 11745419427) (lf 132505178579089) (lf 8389615707)) (node (lf 11879456905) (lf 35737416622125) (lf 68725987057693) (lf 3227927)) (node (lf 119307280507017) (lf 17114341535) (lf 6778806307) (lf 12214919222)) (node (lf 35736342749209) (lf 128107132035271) (lf 68726792233005) (lf 105565330604086))) (node (node (node (lf 110511187435657) (lf 17046683732) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881714614408) (lf 46734814781461) (lf 2089087)) (node (lf 10403111059) (lf 16174817457) (lf 1135028616763637916) (lf 3326247)) (node (lf 10404369013426501148690) (lf 532512) (lf 1892455) (lf 94568200896536)) (node (lf 106113677910169) (lf 745551) (lf 139104127590573) (lf 12482895930))) (node (node (node (lf 918828892453707908) (lf 16108011622) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 122060220711062) (lf 141304224686273)) (node (lf 86321931657349) (lf 3355738132) (lf 140202833862871) (lf 3195211)) (node (lf 51129505521685) (lf 46734143692805) (lf 7047258185) (lf 94568469331996)) (node (lf 2617548835) (lf 6241755205) (lf 132507192058031) (lf 123158187999296))))) (node (node (node (node (node (lf 286725) (lf 139650862661696) (lf 286725) (lf 286725)) (lf 11208532131) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 647215) (lf 139654889193596) (lf 647215) (lf 647215)) (lf 59926403964965) (lf 123159866687688) (lf 1157564759124213952)) (node (lf 30238650343447) (lf 3691397142) (lf 140202699612319) (lf 3178833)) (node (lf 121506840682637) (lf 11953940561512800755716) (lf 16175145191) (lf 109961632350236))) (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 1827023) (lf 1007715)) (node (lf 2214731785) (lf 7449468971) (lf 1810525) (lf 3326217)) (node (lf 6715326495144419672198) (lf 549471593488007194) (lf 141302345474265) (lf 3211631)) (node (lf 1319071) (lf 8486466157489704943750) (lf 16040960235) (lf 11543371820))) (node (node (node (lf 1630343) (lf 1966287) (lf 1630343) (lf 1630343)) (lf 15503646887) (lf 8855446076609906966728) (lf 8255266875)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 105181121531399715726917660) (lf 3277083)) (node (lf 119309428007049) (lf 17114292383) (lf 59930162520101) (lf 1105999)) (node (lf 35736342732817) (lf 128107668906181) (lf 132507057873069) (lf 12214501430))) (node (node (node (lf 9887797112474236461060) (lf 138552827412566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 50583239688212) (lf 8523726942)) (node (lf 1946329107) (lf 417827) (lf 69825498701911) (lf 3178801)) (node (lf 120407060603027) (lf 12953526433) (lf 468430992672604198) (lf 109961363914776)) (node (lf 123705863938201) (lf 1679555) (lf 9298226494919463764140) (lf 125356808634426)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 13758931085) (lf 132507192074417)) (node (lf 1433745) (lf 130303739076749) (lf 1794139) (lf 3187075)) (node (lf 47832447049751) (lf 101167352037526) (lf 1843297) (lf 3293523)) (node (lf 990879889489084556) (lf 1026932878649893058) (lf 15638241481) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 1026915284114751620) (lf 53331750395921) (lf 811059)) (node (lf 5436088337) (lf 11745452199) (lf 51133398294557) (lf 3244303)) (node (lf 18143619751945) (lf 12953542831) (lf 8302034753247350751392) (lf 3342703)) (node (lf 14966579355) (lf 468418346611163204) (lf 1941613) (lf 123156845821996))) (node (node (node (lf 1188989885118226436) (lf 17047347326) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11208532105) (lf 5839167571) (lf 68727664902236)) (node (lf 3422724115) (lf 12953460909) (lf 139103053766813) (lf 3178789)) (node (lf 7969822186296669536392) (lf 1144019870952112302) (lf 486445941139456036) (lf 15033491552)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 139104396091621) (lf 126456051843126))) (node (node (node (lf 112710479126669) (lf 16107962464) (lf 112710479126669) (lf 112710479126669)) (lf 102816082665643) (lf 51682885648406) (lf 141304359002353)) (node (lf 1677893637) (lf 3691405331) (lf 69825364418591) (lf 3350935)) (node (lf 120409073868947) (lf 1153027619828400288) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 106113677861009) (lf 1925327) (lf 69826438291503) (lf 139650460008506)))) (node (node (node (node (lf 1335443) (lf 1966275) (lf 1335443) (lf 1335443)) (lf 3020201989) (lf 8707854109071898083468) (lf 132507057660081)) (node (lf 1433759) (lf 1062946280693907596) (lf 6241869851) (lf 3252619)) (node (lf 100615582834835) (lf 12953526425) (lf 436900847076114464) (lf 3277149)) (node (lf 2214846491) (lf 1630279) (lf 7449976939) (lf 16107405340))) (node (node (node (lf 13221601413) (lf 14362992726) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 132505178579145) (lf 2064612)) (node (lf 10805715085) (lf 16040452263) (lf 53332555767837) (lf 3178773)) (node (lf 119307280507029) (lf 12953510047) (lf 9445746396616225063072) (lf 10201653272)) (node (lf 1318945) (lf 468418346611146760) (lf 68726792429645) (lf 138550008840236))) (node (node (node (lf 110511187370117) (lf 15435874388) (lf 110511187370117) (lf 110511187370117)) (lf 15637880997) (lf 5839151123) (lf 8389492828)) (node (lf 5570224147) (lf 132504104607917) (lf 139103053652125) (lf 3227943)) (node (lf 32437673631771) (lf 1144016572148727966) (lf 130307497435301) (lf 16912539772)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 139104396091565) (lf 105565599039546))) (node (node (node (lf 112711552966797) (lf 16107995236) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 999917878962077846) (lf 141304358904001)) (node (lf 5704425477) (lf 409636) (lf 123710025195735) (lf 3227975)) (node (lf 1286173) (lf 46734412161093) (lf 7047274597) (lf 16107372568)) (node (lf 7084274890716363292816) (lf 1053962173398220994) (lf 140203907735787) (lf 13893107776)))) (node (node (node (node (lf 1089541) (lf 13893173320) (lf 1089541) (lf 1089541)) (lf 10773348923200854310916) (lf 778319) (lf 8892402629997261095088)) (node (lf 1187857) (lf 3288719403) (lf 14967087323) (lf 3326211)) (node (lf 100615985488019) (lf 67074169126954) (lf 123710025212121) (lf 3277151)) (node (lf 6375596059) (lf 1468229559387799623) (lf 7449960547) (lf 102266124582956))) (node (node (node (lf 7231862348606289805445) (lf 15302516836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282290339) (lf 132506252353737) (lf 8389615675)) (node (lf 14026940553) (lf 35737416605713) (lf 68725718556749) (lf 3277079)) (node (lf 119307817394325) (lf 12550856879) (lf 7181492323) (lf 12483354682)) (node (lf 53328528793625) (lf 114912455614601) (lf 13429720636300764741676) (lf 13087719478))) (node (node (node (lf 13490069641) (lf 123159664394326) (lf 13490069641) (lf 13490069641)) (lf 1044936279761125512) (lf 51132995510293) (lf 69827243663455)) (node (lf 84672462880915) (lf 16174686353) (lf 1135030266232406172) (lf 3244331)) (node (lf 87421711769747) (lf 4362469408) (lf 61029808365607) (lf 100065759117336)) (node (lf 123705863954585) (lf 876623) (lf 130307497500845) (lf 13893058618))) (node (node (node (lf 253969) (lf 138553901154406) (lf 253969) (lf 253969)) (lf 1053944579064422562) (lf 123709622509769) (lf 141304224555201)) (node (lf 83572884127876) (lf 294932) (lf 123710025162911) (lf 3244363)) (node (lf 144131132739452940) (lf 55530236715013) (lf 132506789404901) (lf 100066027552796)) (node (lf 2885984291) (lf 7315497029) (lf 140203907735727) (lf 125357211287616))))) (node (node (node (node (node (lf 141839281831940) (lf 13423370312) (lf 141839281831940) (lf 141839281831940)) (lf 11476967587) (lf 15906513101) (lf 132507192107241)) (node (lf 1216014783430770704) (lf 59926672416805) (lf 123159866687640) (lf 1157564758318907584)) (node (lf 47830836387863) (lf 30239925518358) (lf 8265145767599913156766) (lf 3211601)) (node (lf 121506572181645) (lf 125907840344261) (lf 15638257865) (lf 10469629980))) (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 15369347237) (lf 1958095) (lf 1007699)) (node (lf 3288473609) (lf 7449468967) (lf 53332555817045) (lf 3178765)) (node (lf 1253401) (lf 12550758555) (lf 141302345441489) (lf 3244399)) (node (lf 14966595743) (lf 1646665) (lf 15906726059) (lf 13892943916))) (node (node (node (lf 1122313) (lf 16912449615) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 8265082710607389065360) (lf 8255135803)) (node (lf 1204243) (lf 12953460911) (lf 105181121517887267174711324) (lf 3326235)) (node (lf 6789122479188201341064) (lf 17114259631) (lf 55531981545509) (lf 1695879)) (node (lf 53330676293661) (lf 119310502109321) (lf 139104127639781) (lf 117659958689846))) (node (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 32438613270563) (lf 1761367) (lf 17249067247)) (node (lf 5704425491) (lf 417811) (lf 53332690001951) (lf 3244337)) (node (lf 120409073885339) (lf 17248559289) (lf 131407143297191) (lf 10201194520)) (node (lf 106113677893777) (lf 1794253) (lf 1957999) (lf 126456320278586)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 3020202019) (lf 15906611405) (lf 132507057856721)) (node (lf 1695889) (lf 792728653582860428) (lf 6376104027) (lf 3195139)) (node (lf 10256632915856673923090) (lf 12953526455) (lf 53332690051153) (lf 3178845)) (node (lf 990878240020267148) (lf 918844288368394372) (lf 16175145161) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 688207) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 53331750363153) (lf 679987)) (node (lf 5436219409) (lf 1433771) (lf 68725718605853) (lf 3260687)) (node (lf 17593863946260) (lf 12953542815) (lf 9445746397716005191840) (lf 3252619)) (node (lf 1302679) (lf 360328107062231048) (lf 68726792478821) (lf 125355869110316))) (node (node (node (lf 84122371432581) (lf 14362001492) (lf 84122371432581) (lf 84122371432581)) (lf 15637733541) (lf 6107603027) (lf 8389607532)) (node (lf 5570207763) (lf 11879686289) (lf 139103322218701) (lf 3227941)) (node (lf 7969822190145161576584) (lf 1144019870952112286) (lf 468429893160960036) (lf 15301927012)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 132507057823949) (lf 16107618358))) (node (node (node (lf 112711552868493) (lf 138553498501216) (lf 112711552868493) (lf 112711552868493)) (lf 129204361732267) (lf 47834259308566) (lf 141304359002337)) (node (lf 5704458261) (lf 3959840803) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 981871590655615122) (lf 1614019) (lf 127558852591782) (lf 123155503644696)) (node (lf 123705863905425) (lf 1794243) (lf 13503516619794991923246) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 6778363941) (lf 1695823) (lf 141303419314353)) (node (lf 1695903) (lf 1062944631225090188) (lf 6376087635) (lf 3260675)) (node (lf 118207768879251) (lf 105565532897432) (lf 53332622934048) (lf 3162463)) (node (lf 2214846487) (lf 56630687899719) (lf 7315742819) (lf 138548935098396))) (node (node (node (lf 11074183301) (lf 15033172047) (lf 11074183301) (lf 11074183301)) (lf 1324087980348203042) (lf 132506252353741) (lf 8523849851)) (node (lf 14026940557) (lf 1958063) (lf 68725987057741) (lf 3227925)) (node (lf 119307817394327) (lf 17114341559) (lf 6913040483) (lf 10470088732)) (node (lf 18144022470681) (lf 110514274869385) (lf 68726792429613) (lf 139649520484396))) (node (node (node (lf 13490004101) (lf 1966164) (lf 13490004101) (lf 13490004101)) (lf 828759099600830600) (lf 12470404365078758055954) (lf 16980484317)) (node (lf 10134659219) (lf 132503030833297) (lf 1135030266232520908) (lf 3260711)) (node (lf 32437539397651) (lf 1581121) (lf 15369543845) (lf 17046757502)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 132507057627309) (lf 13087752250))) (node (node (node (lf 918820095555379332) (lf 138553766936676) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167022243) (lf 122060287959190) (lf 141304358772929)) (node (lf 83418980732527781374738436) (lf 409620) (lf 140202833862875) (lf 3260743)) (node (lf 18143888236565) (lf 55530505183301) (lf 57731273498697) (lf 138548666662936)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 132507192090799) (lf 12885590080)))) (node (node (node (node (lf 1409359877) (lf 13422461000) (lf 1409359877) (lf 1409359877)) (lf 11611185315) (lf 909391) (lf 9445818464107209818288)) (node (lf 2214731789) (lf 3288719399) (lf 14832853147) (lf 3350935)) (node (lf 118208171532435) (lf 67074169126938) (lf 123710025212113) (lf 3318163)) (node (lf 6375596055) (lf 127008023060679) (lf 8255299691) (lf 105564659515436))) (node (node (node (lf 1122439) (lf 15435874383) (lf 1122439) (lf 1122439)) (lf 15503515811) (lf 123709085524113) (lf 8523833451)) (node (lf 11879587985) (lf 1369121227842879504) (lf 68725718556701) (lf 3326231)) (node (lf 101715094446217) (lf 12550856863) (lf 6913024035) (lf 12886007872)) (node (lf 53330676293663) (lf 128107668906183) (lf 13429788191944845393964) (lf 109963377180726))) (node (node (node (lf 13490135177) (lf 125358687682646) (lf 13490135177) (lf 13490135177)) (lf 1044936280432230536) (lf 50583239802948) (lf 69827176546398)) (node (lf 1220629) (lf 132504104607889) (lf 1826911) (lf 3260715)) (node (lf 102815008792731) (lf 4362469408) (lf 61029808136231) (lf 102264782405656)) (node (lf 123708011454623) (lf 876635) (lf 139104127393965) (lf 12482936890))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 1417261) (lf 123709622509721) (lf 141303419248833)) (node (lf 85771907383428) (lf 1499191) (lf 140202833862815) (lf 3260747)) (node (lf 86322065875085) (lf 55531042086981) (lf 128108608659657) (lf 102265050841116)) (node (lf 6644080675) (lf 7315628109) (lf 140203773485231) (lf 126456722931776))))) (node (node (node (node (node (lf 1106053) (lf 1695939) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 14832738501) (lf 132507192107217)) (node (lf 1187975) (lf 486415151055323148) (lf 119311374549144) (lf 1157563658807279808)) (node (lf 47832447000599) (lf 3691298838) (lf 9371954918371161129118) (lf 3342673)) (node (lf 720662262378037388) (lf 112713432342661) (lf 132506789388489) (lf 13892812828))) (node (node (node (lf 4630814725) (lf 16107765832) (lf 4630814725) (lf 4630814725)) (lf 15369281669) (lf 1712209) (lf 1007667)) (node (lf 5435957257) (lf 1450159) (lf 68725987057755) (lf 3162383)) (node (lf 18143619768341) (lf 12550750362) (lf 123709622460577) (lf 3285391)) (node (lf 10671579287) (lf 44535120453701) (lf 16040943787) (lf 11543412780))) (node (node (node (lf 40133852209157) (lf 16913129596) (lf 40133852209157) (lf 40133852209157)) (lf 8486322024707295297670) (lf 8855378520966094717072) (lf 2072701)) (node (lf 1543675923) (lf 16174686383) (lf 139103322218715) (lf 3178785)) (node (lf 7969714099905612644488) (lf 17114259615) (lf 59930162274341) (lf 1106004)) (node (lf 35736342700049) (lf 128107668971721) (lf 130307900350637) (lf 123157516910646))) (node (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 52232641372183) (lf 17114718431)) (node (lf 1946361877) (lf 3959873587) (lf 69825498701855) (lf 3260721)) (node (lf 102815008776339) (lf 17248559281) (lf 130857454854342) (lf 13892780056)) (node (lf 123705863938193) (lf 1925325) (lf 69826438324327) (lf 16107651130)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 14832738445) (lf 132507057856689)) (node (lf 1302663) (lf 1062946280693907620) (lf 6241869907) (lf 3219847)) (node (lf 10256777031044749778962) (lf 106115288719513) (lf 53332690051105) (lf 3195229)) (node (lf 990879889489035404) (lf 1026930679425286276) (lf 1080992019110461640) (lf 125354795368476))) (node (node (node (lf 10000375941) (lf 1695828) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 12396576851988690042896) (lf 67076786634802)) (node (lf 2951695242168969035784) (lf 16040452267) (lf 53332555767885) (lf 3293455)) (node (lf 13745371906056) (lf 17114341563) (lf 9445746397716005126304) (lf 3187075)) (node (lf 14966579351) (lf 468414498119122952) (lf 59930565189677) (lf 126455380754476))) (node (node (node (lf 9731907717) (lf 15033172052) (lf 9731907717) (lf 9731907717)) (lf 12416508041) (lf 5704933395) (lf 8389607516)) (node (lf 1812127763) (lf 16174686381) (lf 123709890863261) (lf 3309861)) (node (lf 7969822190145161560200) (lf 1144019870952046750) (lf 486445941139210276) (lf 15436144742)) (node (lf 87045020344130017658339344) (lf 8560226109437932765320) (lf 132507057823917) (lf 138550679928886))) (node (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 51682885550102) (lf 141304359002305)) (node (lf 1946329093) (lf 3959840787) (lf 105785658228184424664121374) (lf 3342661)) (node (lf 981886983952629915) (lf 1630403) (lf 130857387475110) (lf 125354526933016)) (node (lf 123708011454617) (lf 1925315) (lf 13503584176538449985582) (lf 109964048269376)))) (node (node (node (node (lf 1597603) (lf 17047249022) (lf 1597603) (lf 1597603)) (lf 55528357404677) (lf 663631) (lf 9445818464107210014928)) (node (lf 1695919) (lf 1062946280693858444) (lf 8255168603) (lf 3285391)) (node (lf 100615985504407) (lf 1531963) (lf 53332622835744) (lf 3211615)) (node (lf 6375612447) (lf 1468220762757857351) (lf 8255283307) (lf 139648446742556))) (node (node (node (lf 13221666949) (lf 15034081376) (lf 13221666949) (lf 13221666949)) (lf 1324114368627269666) (lf 123709085556881) (lf 8389615723)) (node (lf 10805715081) (lf 1450033) (lf 53332555702301) (lf 3211543)) (node (lf 101715094462601) (lf 17114341551) (lf 7181475939) (lf 11543830572)) (node (lf 35736342749213) (lf 119311039013063) (lf 59930162339885) (lf 102266795671606))) (node (node (node (lf 10268844169) (lf 16912449620) (lf 10268844169) (lf 10268844169)) (lf 1044936280432230564) (lf 51132995624981) (lf 140754468831452)) (node (lf 10403094675) (lf 12953460881) (lf 1135030266232520860) (lf 3309863)) (node (lf 10404368998033204142098) (lf 532528) (lf 1062977070777794724) (lf 85772107743256)) (node (lf 123705863954589) (lf 647245) (lf 139104127590605) (lf 109963645616186))) (node (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (lf 837765199746654370) (lf 118761685827734) (lf 141304224686305)) (node (lf 86321931657363) (lf 3355738132) (lf 123710025195679) (lf 3162443)) (node (lf 51129505521691) (lf 55531042054213) (lf 7047274569) (lf 139648178307096)) (node (lf 1335331) (lf 6241787981) (lf 140203907735783) (lf 117660629778496)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 15369281699) (lf 1712335) (lf 9445818464106941382832)) (node (lf 3288473613) (lf 7449485359) (lf 14967070875) (lf 3178761)) (node (lf 118209782145171) (lf 67074169061402) (lf 123710025179297) (lf 3342687)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 7449960491) (lf 13087637548))) (node (node (node (lf 1237127) (lf 15436734566) (lf 1237127) (lf 1237127)) (lf 12282355879) (lf 132505178546321) (lf 8523833435)) (node (lf 14027071633) (lf 11879702701) (lf 68725718491165) (lf 3195163)) (node (lf 119309428007061) (lf 17114292407) (lf 7181459491) (lf 1597575)) (node (lf 35736342732825) (lf 119311039013061) (lf 132507057873125) (lf 12214460470))) (node (node (node (lf 7379382255801213173892) (lf 126458199326806) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044936280432214152) (lf 50583239802900) (lf 8523825262)) (node (lf 1677893651) (lf 450611) (lf 53332690034775) (lf 3309867)) (node (lf 120407194837147) (lf 4362469408) (lf 495453140528414790) (lf 105563317338136)) (node (lf 88521223381137) (lf 1486246157188972620) (lf 9298240007368016167116) (lf 117660227125306))) (node (node (node (lf 385055) (lf 16913399932) (lf 385055) (lf 385055)) (lf 26941055131685) (lf 119311441666201) (lf 1157564759124345056)) (node (lf 1237015) (lf 30239992635415) (lf 140202699612375) (lf 3293515)) (node (lf 121506572230805) (lf 55531042021381) (lf 15638257893) (lf 105563585773596)) (node (lf 2886000675) (lf 3984911095072614285324) (lf 140203773452463) (lf 16107700288))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2216235862d0605 0xfca443c10b09ca 0x62444c4cb09a6 0x81413c888b87de) (w 0x1f741bb845c911b 0x972447c7d70fc6 0x262448c5830486 0xa4a449c1e703ae)) (q (w 0x1cbc3714895864a 0x225e04282bd0d4e 0xd6411988998152 0x186244dc30106ae) (w 0x18ec326489d859e 0x1434e869a913f 0x228615b83568d37 0x97412f8203048d))) (q (q (w 0x22962d5864c9147 0x1bea453c1eb06d5 0x141ef86910e5a 0xd22455c37d1153) (w 0xbda456c0890116 0x3fc18148af85be 0x22ce16f82f49163 0xbca45ac2b704b1)) (q (w 0x85441148b785c2 0x22e62e985cb0f42 0x1445dc6930d21 0x1f5c19f87bc917b) (w 0x1aa245fc2e105be 0x14042868d0e62 0x230e0e283589183 0x1f5c321864507bd)))) (q (q (q (w 0x21404d80990686 0x1a3c34986a90df6 0xdf4002868d0d22 0x20642a585490432) (w 0x16f2348c7411036 0x1a241fe868b0e42 0x8642a3800508ba 0x22243c145bd842a)) (q (w 0x16f417b80f10cae 0x8c434885ab0b2e 0x18bc084810b0466 0x201422583030602) (w 0x15cc29a86471036 0x22c423c459785be 0x17ec16f8597103e 0x206c40283a10be6))) (q (q (w 0x17dc412881d0e82 0x165e31888230cd2 0xb6c2dec069052d 0x3c43d087830d23) (w 0xbd410588b9042a 0x1f5c04c82e105e6 0x165c3de833f068e 0x206c318881d1046)) (q (w 0x165e33485fb0e82 0x1e843c180690521 0x14ba349c5ab056e 0x82c34948898882) (w 0xd5c0bb826104fe 0xbcc326864f06b2 0x264170831d0636 0x18ec40d8741068e))))) (q (q (q (q (w 0xcd43f7833f0fae 0x9fe0e5835882ef 0xa5c149820504f5 0x22e617082f48d27) (w 0x20a433485fb02ed 0x15c12e41778b2e 0xdc423048c585b6 0x26402b88a2918f)) (q (w 0xd5a451c33905b2 0x226c18d864d0502 0x20643f783490322 0x18ec18b87bd05be) (w 0x228e18988a28323 0x3fc0838479103d 0xe8445187630606 0x1d043de82df100a))) (q (q (w 0x20942fd81911036 0x20a40bb86690bee 0x16ac32848c98b2e 0x233610382469197) (w 0x49c12c80570ec5 0xd6411682db0416 0xc0418182f305ea 0xd0c19780990fde)) (q (w 0x1f5c16f87411036 0x1ef433485fb1192 0x85417948c982ee 0x234603480c2919f) (w 0x2142af810b072d 0x208c35486f10a6a 0x1434685890d1e 0xc0406382330462)))) (q (q (q (w 0x26c1cbc8190606 0xbd419c80230132 0xb7c3a0881b0322 0x8c1cb41918f7a) (w 0xd0c04c809b05ea 0x1d0440d81910fae 0xb7c17987bd05be 0x17ec2f288c90f7a)) (q (w 0x19a42fb882502ee 0x226a0bbc5971052 0x6461818359032a 0xe5e042869d0d61) (w 0x165e2d584a30ca5 0x1a3e22584bd08bd 0x1d0440d83351145 0xaec46046b18ae2))) (q (q (w 0x65411982310046 0xbd41ab8359018e 0x644181830105e6 0x7b404c419185be) (w 0x209440c81909137 0x1ac43f783110f7a 0x19a42fd85f702ee 0xbcc105825e9147)) (q (w 0x26417080571193 0xadc19f83470fae 0x20640c883570f7a 0x193a0c8c7411036) (w 0x15c40c848d3897a 0x17ec35887ef1146 0x5dc33485f7104a 0x133c26483f282ef)))))) (q (q (q (q (q (w 0xa5c05a86208323 0x1282358c5cf05aa 0x90c2b648a38352 0x235e271851491ab) (w 0x23660d380d90245 0x209a46dc57f0ad1 0x54418e48dd8b12 0x12cc0e2851491bf)) (q (w 0x1aa439886f891c3 0x1b52471c08507be 0xb6430f46d58e4e 0x237646e882291cb) (w 0x239e24081ef0299 0x1b0e36187270db9 0x1b763ea873b0031 0x23a63a3882f0131))) (q (q (w 0x23ae29a85730a99 0x62476c43b07a5 0x12cc23148099012 0x8942c5825891df) (w 0x23ce16c87b091e3 0xb3c3ff48f58f3a 0x1afa47ac8f50596 0x23de35b86bf8e62)) (q (w 0x23e621d867d0c41 0x118247dc5cf05a6 0x10041c848fd8896 0x215247fc3d307a2) (w 0x80c115490185b2 0x262481c25f04ba 0x8fc12e4905858a 0x68c04c4907858a)))) (q (q (q (w 0x262485c2a71213 0xe441e7490d865a 0xf84403841f0842 0x244616f8300921f) (w 0xf42489c8fd10b5 0x6448ac36d06de 0x246647a825e922f 0xc2a48dc58d0ffd)) (q (w 0x8e412c491d8476 0x247e47587fa8473 0xdaa490c1a306d5 0x189432749238cf6) (w 0x249e31d864e924b 0x24a631a85b50c99 0x1bd2495c39d08ed 0x244c42746f58e4e))) (q (q (w 0xfca489c48108fe 0x90c12d492d8942 0xb3c2e98620925f 0x24ce10f825a9263) (w 0x53249ac2ad0131 0x97a49bc48103c6 0x97249cc2cf044a 0x80c12f493b858e)) (q (w 0xce404c420384ba 0x1204299493d866e 0x13440f1893f8876 0xc9c0d189349283) (w 0x250e2718660926b 0x24324a2c8ef10ad 0x1a74380490d8656 0x251e0b283f28d3b))))) (q (q (q (q (w 0xc9a4a4c1e3028d 0x87412a494b84de 0x7600e82fa929b 0x253e1a083430131) (w 0x1ff24a8c58d10a9 0x1be41ef49538b0a 0x255e0b080da92ab 0x9724acc26b0131)) (q (w 0x2576162895b8562 0x257e19d833d0131 0x25224b0c6270c9d 0xafc12a49498902) (w 0x248e0f7892292c7 0x1fe24a6c2cb1299 0x187a4b2c1e103c6 0x213a4b3c5fb058e))) (q (q (w 0x257a4b4c8550cee 0x189c330496b80d2 0x25be320831a92db 0x25c617a862d08c1) (w 0x25ce1d780a70755 0x141a4bac44b08d5 0x15220d5c1ab093e 0xd724bbc5930b36)) (q (w 0x18024bcc0a50146 0xbe24bdc5a3056a 0x18d4326497d85c2 0xe8c2c2839e92ff) (w 0x260e398868c9303 0x42411982311181 0x152a084c3030602 0x1bdc1ef49858a6a)))) (q (q (q (w 0x10fc04c468b8d16 0xb741648098930f 0x262e2c686209313 0x26362fb82430ad1) (w 0xbca4c7c2c70131 0x6cc1ac49918416 0x265627984709327 0x185a4cbc5f10acd)) (q (w 0x266e2f989998b82 0x8a611482210031 0x3d4344872f0d65 0x2f404c46b3800a) (w 0xbea4cfc1a5133b 0x188c32649a181da 0x15fc12b49a38a96 0xe742be856c934b))) (q (q (w 0x269e08c830a8afb 0xa5244dc1db1135 0x81c13d49a984e6 0x1cc14b49ab8556) (w 0xf7c34b86fc935b 0x220237ec7130d2f 0x18824d7c86f0cee 0x3b417b49b185b2)) (q (w 0x26d607888b89367 0x118a4dbc0ed08c1 0xddc47e49b986ee 0x153431484609377) (w 0x26fe25989b8937b 0x72c09649c181e2 0x271608c84769387 0xd624e3c44b08b9))))))) (q (q (q (q (q (q (w 0x1bec1ef49c9837e 0x272e08f830a8df7 0x117a4e6c6791101 0x163444049cf8896) (w 0x274e0e2835e93a3 0xc024eac22d0601 0x17744d649d785ce 0x276e10a88ea93b3)) (q (w 0x233a4eec5350abd 0x1aa404249df85c2 0x27862f2861c8d53 0xec24f1c1c10a31) (w 0xb0404c446788ce 0xe542b142c185a2 0x279e083830293cb 0x117a4f4c4dd08f1))) (q (q (w 0x27b617b89eb8c5a 0x27be08181011181 0x117a4f8c2df05e5 0xe742b349f38c4a) (w 0x27de258845e93eb 0x27e629d853d1151 0x9524fdc6270ca1 0x4c417b80450416)) (q (w 0x27fe076813093fb 0x280631c86371151 0x2426484823f0615 0xbd2501c42d0761) (w 0xb7c1824a0581ce 0x28262d58652940f 0x193a380c70107bd 0x283631d8a0b8972)))) (q (q (q (w 0x3c44f5c9eb05e9 0x28462078074941f 0x972509c5f70acd 0xa741804a1580ba) (w 0x1cbc3448004942f 0x1a40ef818e9433 0x287631a86609437 0x287e22884df08d1)) (q (w 0x972510c30904b9 0x15a2511c2db00b6 0x622512c2410bf2 0x22bc00c80dd02c2) (w 0x289e105821d0446 0xa32514c26f0411 0xfca515c21d04de 0x30c146843704e6))) (q (q (w 0x28ac00c804f0446 0x169c13c443780d2 0x3fc26e8474945b 0x200c19f87b8945f) (w 0x258417a4a318fa6 0x28d607689ea9467 0x1cec04c4a378946 0x28ee31a864e9473)) (q (w 0x135e26d83e509ad 0x135226dc96105e5 0x11b251ec3e307da 0x128c26d4a3f8896) (w 0x193c312845c9483 0x3944208a009487 0x193c3298a330b72 0x128c520820d0426))))) (q (q (q (q (w 0x1fec10a84da9403 0x16d419787e29483 0x290425189270ca6 0x107c30f4a418946) (w 0xf40a24a45884a 0xdc45048556948f 0x162426d8a430416 0x136e2518a011482)) (q (w 0xdaa500c0f105e9 0x3c44e74a098626 0x292602b80c29483 0x11b2525c81307e5) (w 0xdaa526c44b072a 0x4640a64a4f85ae 0xd141a3809894a3 0x2956184825494a7))) (q (q (w 0xf2a482c2d71209 0x26252bc36d06de 0xf2a52cc3330662 0x11aa52dc4070806) (w 0x126c2384a5d81fe 0x29862f2865e94bf 0x136c2518a3b1101 0x7840f784d694c7)) (q (w 0x10342d183f294cb 0x2322533c61f0c42 0x161c189805d05b2 0x18d42da877710ee) (w 0x128c4b0864f0ca6 0x29a608c81489193 0x82c535c5890aad 0x21dc32982f30b56)))) (q (q (q (w 0xb7c521837106ee 0x249c19487ea94db 0x20ac53687d10946 0x28ea464c8c90946) (w 0x23264648a6d8946 0x298c4648a3b1005 0x136e2518a3709b6 0x11d2464c2250aad)) (q (w 0x9bc23f8019022a 0x117422583270fee 0x8942ab83710712 0x153251bc73d0fda) (w 0x28da22cc62908b2 0x101c26a849d0936 0x28de25182250aae 0x194c521854705e5))) (q (q (w 0x3b42314a6385be 0x155c51b83710ebe 0x191c53187fb044a 0x1f4c2cb84db0f3a) (w 0x252251bc4a3124e 0x374078877f1162 0x60419348b185be 0x1bc111829494df)) (q (w 0x1d7c02e88b094e3 0x22c651b88b301da 0x1ee251bc1ad01b5 0x11c2458c91b1162) (w 0x7c449e491b873a 0x29d607888b294e7 0x29de2f985c30c39 0x30a53cc58d14cd)))))) (q (q (q (q (q (w 0x16345224a7b80b6 0x5cc26c4a7d85a6 0x1e943cf8a7894ff 0x2a0616e893c94f3) (w 0x1e9439b84c914f2 0x283c3bd4a798876 0x128c3dd81911507 0x10ec1698a7714fa)) (q (w 0x17dc30f4a858cfa 0x25243994a878b02 0x252601f803d0e6a 0x2a263ea81910ef9) (w 0xb4c53b80f1065e 0x249c17a867d0876 0x29f454282df0946 0x283c3bc4a7d8cfa))) (q (q (w 0x19f42518a7d14f2 0x29e453687b494f3 0xe461b6839094f3 0x18ca53ec0ed0ead) (w 0x23ee323858d11f6 0x30c207806909b1 0x295e52b8a66950b 0x28743aa890d0fd5)) (q (w 0x1cd4486877c94cf 0x23ee47d8a789517 0x26453cc069030d 0x3dc0a281ad01b2) (w 0x24e4111890f0032 0x24443cc40d98b1a 0x8b4020895d01b2 0xc4c12e825f0406)))) (q (q (q (w 0x28f426b82d90b1a 0x234206cc64714ca 0x138c3ef48d1887e 0x1352487c7e10fd6) (w 0x3624aec3e107d2 0x96206cc05d11f6 0x22bc546c22d0416 0x1edc07682df0602)) (q (w 0x2a3e48689270eba 0x2a4616981e511a1 0x3b4549c20b115d 0x10439c873304b2) (w 0x2a3e169858d151e 0x189454ac8cb052d 0x6144f6845f0416 0x27b254bc4a301ba))) (q (q (w 0x16ac14b4a998416 0x128c5488a8e9537 0x364323895d09ae 0x161c2ab4a8f91f6) (w 0x192c2d585470f5a 0x117c231862506e2 0x1d6407688af0416 0x16c5474a918f32)) (q (w 0x2a7625180d91522 0xa940fc802713dd 0x197c45784630392 0xc0c07689ff0c6a) (w 0x1f643f582df0602 0x249c3db875d0fc2 0x257454e890d127a 0x2a3c01e80450c8e))))) (q (q (q (q (w 0x128c47d80d91522 0xa342c288cc81b3 0xc4c10e8203129a 0x1ab639386ac8393) (w 0xf9c20688950d25 0x2a5c0c3849d09aa 0x22c0f282d100d2 0x1f9a47dc64709ae)) (q (w 0x1d444864a8f924e 0x257425188fb151e 0x22c406c87b10c8e 0x35407e4a9189b6) (w 0x14c41b288e7029e 0x2a1403480670936 0x299421e80590186 0x3fc0a448e78902))) (q (q (w 0xb7c1818365153b 0x108c20f87c10a62 0x2a7c48687e6953f 0x239c2408a65152e) (w 0x2a7e25189270c8e 0x13661f083e909b1 0x49454f8a971291 0x2a2a4a4c4a3141e)) (q (w 0x249c507894909b2 0x36432388e70946 0x249c51d87ea89b3 0x249c3be48e78946) (w 0xb2c26c4949941e 0x2a1226cc0d90f62 0x7a4486843d00b6 0x191c4218a8f0992)))) (q (q (q (w 0x3b43bb4a858946 0x22c04483529517 0xa3c31288ca953f 0x27b4139845f0416) (w 0x2a860768a329197 0x2a162518a850e66 0x2a12168c2d11219 0x283c3c94a858596)) (q (w 0x1ec42518a851547 0x22c406c8a9109b2 0x298c3fd40d989b6 0x179430c44d98b12) (w 0x1a0c542c65f1163 0x22540c34a919006 0x264553c069154b 0x1cf454883430682))) (q (q (w 0xa4a548c4d712ba 0x60c0ef81d312b2 0x128c32585ab1522 0x191c26b873d12ba) (w 0x2a462e788c892b3 0x11741b883770ff6 0x2a5c26c89590c4a 0x135c25189270fa6)) (q (w 0x256626d88f50c8e 0x2aa6353872f0d8d 0x1ffa0e7c085039e 0x47406d495992b2) (w 0x9bc08ec0190132 0x1a40c0806f04d6 0x28f454b8297051e 0x23d432384d712ba)))))))) (q (q (q (q (q (q (q (w 0x112c32587f70b56 0x22bc4fb820b0c4a 0x1f4c4ac875f01da 0x1ee43f787f9124e) (w 0x36426d84a30e7a 0x26407f8a4692b3 0xcb419588fb0606 0x2a5c16f8a6512ba)) (q (w 0x243251ec64709ae 0x291e323895d11f6 0x291c39c83131479 0x11dc3a44a3d92b2) (w 0x1ccc07689f70896 0x291c01f80430e96 0x3644ac8a3d0912 0x95a51ec9590596))) (q (q (w 0xc0433f822d0b12 0x8941b588fb127a 0x299416f895d0626 0x2aa40424a478c8e) (w 0x1f8c39d8a469553 0x128c49387b714c6 0x2a3a523c959147a 0x192c2d585570b12)) (q (w 0x27b4105845f0c4a 0x1d74076846306e2 0x298c3f18a47124e 0x28f425189270f6e) (w 0x18624acc9590596 0x97251ec6730bee 0x16241808057045a 0xc4c1b5867f121a)))) (q (q (q (w 0xb7c39b895d148f 0x249c3cd8a630f5a 0x128c323879d14ca 0x136c3ce88f309b6) (w 0x1e6c197879c91e7 0x23cc26d84a3124e 0x155c2c487b091e7 0x27dc312864b0b56)) (q (w 0x22bc1058a630f5a 0x1d64076846306e2 0x1e6447987ab0f32 0x23ce26d84a312b2) (w 0xddc4acc45908b9 0x58411487fb0af2 0x82c4f680dd030e 0x1ffa555c73d0fda))) (q (q (w 0x29bc55582950b86 0x78c49387d304e6 0x1fbc507877f0322 0x36425187ed0fe6) (w 0x19f45044aab91e6 0x107c30e4aad85a6 0x2a94034890d084a 0x29945564aaf85a6)) (q (w 0x171c43b4aad8c8e 0x117440b83770322 0x16ac32586250c6a 0x2a9c4864ab18946) (w 0x9cc5378292954f 0x2ac45534ab38322 0x210c54b864714ca 0x2a9e165832f155a))))) (q (q (q (q (w 0x2ad627584e911c5 0x128c5078aa70f25 0x2a9e5568751155a 0xdac2918a9d0605) (w 0x191c5328a970626 0x128c553894905be 0x148e55588f30596 0x3642918aad104d)) (q (w 0x1f32291caab11e6 0x1eec0c88ab30b86 0x1f0439c82d10f82 0x1eda4a4c4a31506) (w 0x148c4a48a65924e 0x148e47984a31556 0x148c2518aa10ebd 0x2a0e1978ab09293))) (q (q (w 0x2a760f4867d155e 0x2a744098a831565 0x3b44654a83952e 0x2a0c39f87330322) (w 0x210a39fc2cb0946 0x155c1bb883b0b12 0xddc325883b0b56 0x118c105862506e2)) (q (w 0x1d9c07689ed08be 0xa3239fc4a30e7e 0x6441398a6f1532 0x1d0440280ed05a2) (w 0x128c39f881b0ec6 0x604037811c8e7f 0xa5c136827100d2 0x16ac1658a97051e)))) (q (q (q (w 0x1894225864b0fbe 0x3b44f6845f0416 0x1cec3ea875d1512 0x5cc25189270fb6) (w 0x16243c9411d8e7e 0x192c3c785ab0aae 0x82c312837106ee 0x3b44f6845f08c6)) (q (w 0x47450787570f06 0x148c06c88f31292 0x1624310411d8946 0x189431d888e8a47) (w 0x15c0a2473f8ca2 0x197c22089e0911f 0x16ac47a867d121a 0xcbc3da86350c96))) (q (q (w 0x1ec43d287370946 0x136c08e879d11e6 0x16ac2df873e9197 0xb74220861c8e7f) (w 0x1ed42f9873f127a 0x1ec433e88cb1476 0x36439b879d0946 0x4743d2879f0322)) (q (w 0x1de206cc8f309b6 0x1e6416f80d91402 0x155a06cc4db023a 0x249c3e9411d8b9e) (w 0x364251833f0e7f 0x187405f8aa49197 0x197c04c85e500d2 0x257454b833b067a)))))) (q (q (q (q (q (w 0x191c34187ff0e7a 0x18d432585ab01b2 0x23d425188cb1006 0x232e251873f09b6) (w 0x27b2479c26f0031 0x23ec52c494981da 0x187247dc64712ba 0x232a4aec403081a)) (q (w 0x1cea47dc0d911f6 0x128c19488fb124e 0x1cfa465c8cb01b2 0x1fcc3f684a31566) (w 0x1fcc3f681910b86 0x53a0c8c8cb0ffe 0x136c47a48fb80ba 0x19f454741918322))) (q (q (w 0xca4251830d06d6 0x1f6c51c49e183d2 0x11ce08c84729473 0x232c0c882cb13c1) (w 0x283c3bf419181b2 0x18720c8c1910946 0xcd447348cb8bf6 0x3f40a248e78652)) (q (w 0x3c01f8007007a 0x29be08980fc93c3 0x2a0e206840f0525 0x64606c88e70321) (w 0x128c19489270f35 0x3c425189ea91cf 0x644473879c952f 0x1fda06cc4db01b2)))) (q (q (q (w 0x14bc23e842708ce 0x200a0c8c4dd0a5a 0x1fbc0c88a1d129e 0x11402b805d0ae2) (w 0x289c116825504ae 0x1fcc3f683010606 0x25943fc82df0e7a 0x170c223419181b2)) (q (w 0xc94039828f07e6 0x286c0c4818f02ca 0x14b42978481027e 0x10dc07b8a1a88cf) (w 0x200c1a084f50132 0x119c26e81b1143a 0x1cf43f987ed144e 0x1b8221bc9650ff2))) (q (q (w 0x166413383df0d3a 0xbcc32681fb0542 0x642233c63b0636 0xc0423387d3086e) (w 0x36425884a90976 0x64616f87f104fa 0x119e37387270d91 0x8b412b84d90ffd)) (q (w 0x6406e895689b7 0x82c10e8223115e 0xc0418180ff09b6 0x1cf43f689270fa6) (w 0xa3226dc19105be 0x26234ec18b064a 0x11140ae861f056a 0x96409e805d0312))))) (q (q (q (q (w 0x1cf43f980d909b2 0x1ffc16f8301045a 0x289c34e807300d2 0x136c39e87ed01b2) (w 0x13660c889270fa6 0x192c2d5861d0ffd 0x109c40182b50c6a 0x68c28c894f0132)) (q (w 0x1f4c26c81b303be 0x1cf43f987f9124e 0x10dc39f44d98322 0x64426d84d90a16) (w 0x374549419181b2 0x10de0348a1b0d3a 0x156c3fe85830ad5 0x1fdc1cf844b0c5e))) (q (q (w 0x8b439e87f30fda 0x11f423a44d98bca 0x10ec29544d989b2 0x1cc439144db8902) (w 0x14ae1ef85ed0df2 0x136626e84db09b1 0x1a0431a8a1d0cbe 0x10dc07f894f1006)) (q (w 0x36432383010606 0x64416f873d0fe6 0x1ee425889650ff2 0xd34049834a89b7) (w 0xd3633887fe8697 0x12c43fc84db0696 0x253a1a5c7b90322 0x3643238683086e)))) (q (q (q (w 0x136221bc73d0fe6 0xc0c50e865f01fe 0x18d416f80d90602 0x1ee432386811006) (w 0x1ee40c88437069a 0x77c4a78682869b 0x1fcc323834d03c6 0x1cfc3dc81910e7a)) (q (w 0x22ec36041918696 0x3cc1a5c157000a 0xbcc0fd80cf0332 0xc0c18d831d1172) (w 0xc9a1a6c63b05be 0x68c0d4818b0512 0x10de16680988513 0x12c449342898512))) (q (q (w 0x249c254834c89b3 0x9f447a8190869b 0x136e02c88d08323 0xa4c07b80f911e5) (w 0x2622adc0691436 0x8da161c2d50586 0x1b4c37c83df0bce 0x1c6438b872d0e62)) (q (w 0x7e425484bb09da 0x9cc4964681854a 0x192c2d5828f064a 0x1a0c25886808d07) (w 0x18d432f8a1d09ba 0x1cc034894f1006 0x22bc081820b0d3a 0x3644f383010606))))))) (q (q (q (q (q (q (w 0x1cf43f987f10fda 0x1a0e3af80ed05be 0xb7c180822d13f9 0x1d7c34181b301da) (w 0x1a0c15382888d07 0xa2639e87f301b2 0xc54144834d0fa5 0x6463dc81730322)) (q (w 0x1ee40c88a750efd 0xa2625e8a0e8323 0x170c4a346838efe 0x1a42ad818b0baa) (w 0x1a0c19d833d0132 0x1cf43f987ed01b2 0x257a2adc7ff0322 0x1a0c39e87f303be))) (q (q (w 0x22a22adc55b0322 0x193417981fd0b2a 0x115c31d82e10c5e 0xb8417a80f301ca) (w 0x16ea0fec4bb0952 0xf7c37b872f0e42 0x249c3f881fc8b77 0x1b2a2adc55b0fa6)) (q (w 0x1410d86890e5e 0xd40b080fa8d07 0x1a434e818f0316 0xcec19e80990d13) (w 0x1b8645c87d28d93 0x1cf43f980d90d92 0x156c3af80ed0322 0x3b425e8a328d93)))) (q (q (q (w 0x1b9c364877e8dcf 0x2a52364c55b0ebe 0x1fe425889490416 0x26444986350166) (w 0x1fcc19f833b1006 0x1b9c3bf81910e7a 0x1b240d1855b0ebe 0x156c3af80ed0dc2)) (q (w 0x156e31a864a8323 0x28ea364c62b0a95 0x2f448546e183fa 0x9f447a8190817b) (w 0x641f785de8323 0x8941b58611080a 0xfbe1898a491456 0x2252373c4b113d9))) (q (q (w 0x62c07b80f907de 0x24340348a1b0d3a 0x19d422143ef8c8e 0x15c0e4836b0c22) (w 0x6404583131492 0xf941f883ed0d26 0x62c07b80f902e2 0x2240348a1b06a6)) (q (w 0xd4a0e4c3ef0116 0x62c14981a9055a 0x1a762c487e28887 0x118c105854704ae) (w 0x186a37bc4b10dce 0x11fc2228a630d3a 0x1cc37b80dd0292 0x3fc48785e50886))))) (q (q (q (q (w 0xc0c533865f045a 0x18d42ad85ab0602 0x249c3db87eb05be 0x191c28584b10cfe) (w 0x1f8237bc31306d6 0x1be641a886f0dc2 0xfb414682290bbd 0x5c415683e507e2)) (q (w 0x110c0d480d706a6 0x1f9a221c18b031e 0x18ec18e47219172 0x6240a887e705c2) (w 0x19f4390473f81ba 0xc4c1b586f70df2 0x1cfc1f781c9127a 0xdac37b86f90cfa))) (q (q (w 0x72449e83ef0626 0xfbe1bb83aa8393 0x7260c880d90391 0x158237bc4b10c95) (w 0x58c00c46f98bca 0x1cfe136826907e6 0x8a4138c271051d 0x57c0ad83f30032)) (q (w 0xc0c0ce8a1c9177 0x239e1a687ea91a3 0x1cfe45d873f0131 0x191c33f86111491) (w 0xfc4349833506d6 0xccc50d80f702e2 0xcc419480d90316 0x7241878a5900d2)))) (q (q (q (w 0x15c4a646118322 0x177c114828d040e 0x1a4c00c86110cfa 0x5c41f283f107da) (w 0x286c0c580f701f2 0xcc41998a5900d2 0x724187836b0652 0x7260c880d90c8e)) (q (w 0x95c2c48a631075 0xc4c5138301045a 0x8a625882df100e 0xc4c1b5832f0cfd) (w 0x8a632388370452 0x177e297867d1085 0x8a620f84230452 0x5cc114834d0fb5))) (q (q (w 0x212c37087da8453 0x8a43e083350652 0x64406c81c9082a 0x8a62d5828e8393) (w 0x1bda308c6891219 0x13c12a46898b56 0x1a7634e86189177 0x7f2479c27b0519)) (q (w 0x7f626c8927106a 0x12241d080d508ed 0x6242bf858b01f6 0x1a4037873f0aae) (w 0x26b414b828f0fc6 0x1bdc3ef85ab0a8e 0x82c312844b06e2 0x12c437389f708c6)))))) (q (q (q (q (q (w 0x1f543ae87e101da 0x64406c861103fa 0x36430841fd8392 0x2a3a308c1c90322) (w 0x3b44f388af0d02 0x234450e83010eba 0x18d432f841d05be 0xdac33e88e7069a)) (q (w 0x1a72373c50b02e6 0x118c2ad83770b56 0x1f5c07688af0d02 0xb7c468850b0eba) (w 0x11941a6841d0bca 0x14b4297843b090e 0x18d432f8a1d09ba 0x1a7616f830111ce))) (q (q (w 0xf1c1e4899104b1 0x1374296852f088e 0xc04473822d143a 0x110c039806905be) (w 0x191c37383650d3a 0x88c47943c982e6 0x5c407d83f10016 0x1a40c5818f01ae)) (q (w 0x24f419c83370887 0x1a3400243c98792 0x64406c83c8888f 0x7f630881fd0392) (w 0x1edc1e4c0ed1171 0x72430881fd0eb6 0x62406a847883fb 0x9bc037801902c2)))) (q (q (q (w 0x20cc2d5828f052e 0x27dc312844b0dee 0x82c21088070846 0x108c20f85de8c23) (w 0x1f6c4578611106e 0x3640768173069a 0x1f040e487670322 0x1a0432f41fd83fa)) (q (w 0x177e4f38301143a 0x18460fe83290321 0xcc4199844314b1 0x7240c880d90c22) (w 0x22e43ed41fd83fa 0x7f43b380ed0c22 0xa243cb41c98392 0x7f60e48191065e))) (q (q (w 0x291c2588a630f1d 0xc4c1b5867d0f1a 0x1ada221c2df0c8e 0x212308c0051306) (w 0x1a3635d86818d5a 0x1e4c14486590885 0x6440fe82890ef6 0x7f60c883290392)) (q (w 0xb7c3c284b10bbd 0x29ac3c744438c6a 0x118c2d583710a8e 0x1e5c46884430ab6) (w 0x82c16f8289065e 0x1d5c3c980ed115e 0x112c083846a8887 0x6440fe84428bbf))))) (q (q (q (q (w 0xa243bd82890392 0x7f60c883290392 0x7240fe82890f0d 0x1dec19a879683fb) (w 0x1e143be834d0dc2 0x6440e481fd0512 0x72601f88d88323 0x28b20d5c4230355)) (q (w 0xdbc1d041fd855e 0xe862128602869b 0xe8a1cfc36f073d 0x108c28243a386de) (w 0x141621185088887 0xe3a284c4250c01 0xdb41c5438f86da 0x141e21185068717))) (q (q (w 0x2332123c041048d 0xfc09146018556 0x112620f84488247 0x17a222c41f0889) (w 0xdb41c6405f807a 0x180e211899e871b 0x10c234ec5831449 0x106c2774431882e)) (q (w 0x13b620d84ec89df 0x17b2278c41b09e1 0x105c21745ed883a 0x17be20e85ee885f) (w 0x24e2356c30d120d 0xb9c18146e18b12 0x1cfe1b789808dcf 0x266a3eac5731309)))) (q (q (q (w 0x17244d448cd8cd6 0x23663ed8a8891a3 0x288a464c57f1191 0x245447f48e78b1a) (w 0x23fe212897a91e7 0x295a295c41d0a55 0x1a540024907948a 0x1634c80048d2b)) (q (w 0x21234cc6ab0109 0x1abc04246a78d4e 0xf7e37f83de810b 0x1152355c70908a9) (w 0x1cbc38a44558e16 0x1a9e39786a68d5f 0x111a37fc7310e1d 0x1cc44aa44478e62))) (q (q (w 0x1bce39686f28e13 0x1ae235ac72d0d69 0x1cb436646b98e5a 0x1b4e39686d28d9b) (w 0x1a52355c72d0d55 0x1c7400246958e4e 0x21638e8084800b 0x11521efc71d07bd)) (q (w 0x1bac35144558e3a 0x1af637586bc8d47 0x1b62362c6eb0d89 0x1bac37446d98dd6) (w 0xdb61b680188dd3 0x621f1c3e30031 0xfb400c436f86de 0x1bae403801887db))))))))) (q (q (q (q (q (q (q (q (w 0x62385c8050031 0x205c00c470f8f3e 0x1c7640780188e2b 0x62393c7810031) (w 0x202c00c472d9022 0x1cc63f680188e5f 0x623c0c7bb0031 0x205400c47618ec2)) (q (w 0x1eee40680188f3f 0xfca00cc8130031 0x341f94015802a 0x5e00b83f2801b) (w 0xe6a1ccc4190731 0x1d14375439b8832 0xd36210834c87e7 0xe8a1cfc421073d))) (q (q (w 0x10430043a38842 0xdbe021836e8c03 0x1c2a375c4210e7d 0x1cdc387470b8e82) (w 0x1c563aa87148e1f 0x1c9a38ec74d0e39 0x1d3c39647278e6a 0x1cbe3a4872e8e5b)) (q (w 0x1cc239ac7471011 0x1ce43c047318e7a 0x1cfe39987608e6f 0x1eea3a3c7530f3d) (w 0x1d4400c47618e96 0x9cc00a87308033 0x9cc00687f304de 0x16cc10d47818fe6)))) (q (q (q (w 0x286445e86cb0df6 0x1eee01980748f3f 0x9ac13783f30131 0x201600a87348fdb) (w 0x1bea403c2df0605 0x193425684bf0c6e 0x13c06148098ca6 0xb8c17288bc9017)) (q (w 0x16421f80c2901b 0x87411d8208901f 0xe5c38f481184de 0x123427680a91027) (w 0xd641ab864f032e 0x188240ac635143a 0x14ca40bc4410ce2 0x2302485c4410ce2))) (q (q (w 0x4f412b490f906a 0x1a4146413d84b2 0x98e13188c0922b 0x2012496c6c102ad) (w 0x543934805802e 0x5436e4939802e 0x237c0c44947802e 0x55c47b810e91bf)) (q (w 0x5c38748f7819e 0x1b7c133494d802a 0x25ee2cf8955800a 0x260604287290bd9) (w 0x1b0c13349838b3e 0x3b417a46c382ae 0x5400687309337 0x113c22f499f802e))))) (q (q (q (q (w 0x27f600a871c9353 0x17444a6c00d1299 0x238a511c7a50f62 0x195a512c4e109ce) (w 0x344a34a278ba6 0x28b61bb89bc928f 0xe62523c5350ac5 0x289252bc6990de6)) (q (w 0x1c02512c42d0852 0x1a6c531c4a5095e 0x29ae320894294cf 0x5c00680150e6d) (w 0x6fc3c64a898f82 0x3fc0974a8f8396 0x10bc34587029527 0x24e60068938952b))) (q (q (w 0xb024cfc7f3133d 0x201254cc36b0666 0x1af43834805801a 0x1134252845e8d7b) (w 0x1af635e842e953b 0x15a2552c00b01f5 0x139c3304aa78bca 0x1972556c6411557)) (q (w 0xd2a557c41d0836 0x65c3304ab1819e 0x2ac624c8ab09567 0x44255bc6110221) (w 0x123422f411189c6 0x6740964ab9889a 0x19bc4e64abb8372 0x200c33587fe939b)))) (q (q (q (w 0x6e41ac4abd939a 0x19ec33c886a957f 0x117c1fc84c29583 0x1c6c276844b11fa) (w 0x2ae435386810e1a 0x1a5c38984c289db 0x117c1fc84608e1b 0x105c20d85168e37)) (q (w 0x2b162ec88729587 0x2b1e1fb83f508c5 0x2b26336866b10d5 0x1c6c38649af935e) (w 0x2b2e55c845f0e1b 0x1bea566c2e10639 0x72c1af4acf901a 0x1ec42e587ac95a3))) (q (q (w 0x2b5621d852e95a7 0x27f2562c5d31589 0x20ec2e88017001a 0x210c52549fd90e6) (w 0x175e2e585d71497 0x2b5e2e985dd1495 0x1ffa56cc4350a5d 0x27f256dc99f0ba2)) (q (w 0x20bc40249fd8bae 0x2b7626e8660900b 0x5c00680150e8d 0x1cc2094adf908e) (w 0x2b86037803a8827 0x190c322871b0e01 0x71c34c4ae38c4a 0x231e06e88c695cb)))))) (q (q (q (q (q (w 0x2b9e20b841b0a21 0x197a260c6fd0981 0xb9c19145e98bd2 0x1bec29c88bc8dfb) (w 0x2bae2f9866895d3 0x2bb617381030605 0xc72577c29f0a55 0x18ec46941938326)) (q (w 0xbbc227862e91a7 0x2bc62468a1c85df 0x14520c9c19306b1 0x1182579c195033a) (w 0x179432e4af5889e 0x2be606e88fc95ef 0x18ba57dc4bd1475 0x12a4327459b8b36))) (q (q (w 0x55c362870095fb 0x166618d831d0b32 0x1b162a4862908b9 0x111a57fc5e50abd) (w 0x22a2174c2e905d6 0xf52175c45108a6 0x1bcc37d4b018876 0x2c1632087e89607)) (q (w 0x9e24c7c2db131d 0x86417b4b07840e 0x2c1e1558b069613 0x2c2e06e81b3029d) (w 0x5340a581df01f9 0x2c3e0de8358961b 0x2c463db863b0f9d 0x4b257fcaff0cd1)))) (q (q (q (w 0x7945274b138382 0x2c562718510949f 0x2c5e1c1869b0ddd 0x266a58cc3950abd) (w 0xaa41d04b1b85be 0x11aa154c6210c2e 0x2c7608389e70c5a 0x203258fc63f11c5)) (q (w 0x25b41804b2186f6 0x2c9622584689647 0x18a58fc63d163d 0x15ba031c6a70d4a) (w 0x188c32546a58bee 0x2ca6063810c964f 0xa5c14685a504f5 0x96a595c22300de))) (q (q (w 0x22a2596c029006a 0x20343174b2f8b22 0x2cce2d686fa9663 0xbca59acb270a91) (w 0x37c17a4b378d92 0x1aa434c8447101a 0xbcc075880c9673 0x137457f4b3b85f6)) (q (w 0x139426f88e295ff 0x2cf60e6835e89bf 0x19341fe84a70df5 0x18e43274b3f8c9e) (w 0x24425a1c4a71683 0x2d1e2b68b45845a 0xe325a4c62d08d9 0x1c5c2774b4b8802))))) (q (q (q (q (w 0x2d3e25a88e2969b 0x2496258892513ed 0x27de31b85b10c99 0xf3a5a8c1f905e5) (w 0x163430f4b5380b6 0x2d5e0af84a096ab 0x28e05380a30a2d 0x2d662fb81b10cd1)) (q (w 0x2d6e27c86710cd1 0x251a5aec57b1425 0x7845044b5f89a6 0x16842c688b096c3) (w 0x19ec51387e68b43 0x2a1c5ac89869163 0x2d8e31887e2930f 0x2d96019840b0719))) (q (q (w 0x173c11288c9052e 0x61c207807696cf 0x75404c4b698312 0x26b616789ac96d7) (w 0x2d7e3ed84cb16bd 0x27d25b6c5f10ad1 0x7945b54b6f8be2 0x2dc607889ba96d7)) (q (w 0x22f25b9c2150579 0x18ac2a64b758422 0x38c17a4b7785e6 0x864406844716f3) (w 0x19dc4984b7b8422 0x1f743158a0096fb 0x2e062c18a1296ff 0x3c45c1c37712e1)))) (q (q (q (w 0x2e1e4e4875c970b 0x2e2614f829d0ac1 0x1a6445e880d16f1 0xd640db81c31712) (w 0x2e365c287dc9717 0x1f5a5c7c6d30d31 0x3c43ee4b8d971a 0x2f40a74b9185f6)) (q (w 0x1edc188824304ba 0x1cee3ed873b05be 0x53c0a581a1131d 0x2e4e188824304ba) (w 0x6860a781a10295 0x5325cac3111121 0xd5a5cbc311022e 0xc444974b8b9716))) (q (q (w 0x2e662598a0e925f 0x90c1858b2d14dd 0xb7c39d87b70622 0x2e643f0848105ea) (w 0x16143ee80f102e6 0x1cee5c38b8d00ba 0xbec10882191715 0x15cc0788b7f0fb2)) (q (w 0x1cee3ee873b0fca 0xe0650c86ed0701 0x26244c3c337130d 0x128c32b4a6f96b2) (w 0x117c5c3c5ab16ff 0x18ac31687dd0a96 0x22c43e94b8b85ee 0xdf459748b18e76))))))) (q (q (q (q (q (q (w 0x118c4a3844f089a 0x128c26684c708be 0x1f7445887db0fb2 0x85410882190f36) (w 0x1f4c33d80e71716 0xb2c49148b18e76 0x8545c849238626 0x1f4c4918b2f8f36)) (q (w 0x22c43ae473b8e76 0x2df4597473b8e76 0x15e43eb87e70876 0x193239dc73b0ae2) (w 0x16d417988b18c4e 0x12fc5994b2f842a 0x22f4599c64d095a 0x3bc31382e312c2))) (q (q (w 0x2e2e17d82f301c6 0x189c4b0880d1665 0x2d062568b409667 0x20242d985ad0df6) (w 0x2ccc17a80e3117a 0x1fa45c582110432 0x261a39dc7d90e76 0x39c51948098ce6)) (q (w 0x38c3cf49878972 0x2cce51982110432 0x29625c6ca0f0fb9 0x12cc3ee4b9185ae) (w 0x1cee39d87e1171a 0xc2a574c53715d1 0x128c28c4b8d8486 0x2e7616f88ce9737)))) (q (q (q (w 0x2e7e23086290a91 0x16d45d0c215166d 0x18dc2d6864c9747 0x2e9e4f9864a974b) (w 0x48a5d4c5c304e1 0x13e423c847108fa 0x5400b836f0e5e 0xab415882089757)) (q (w 0x189456e84a0975b 0x26760cf899c975f 0x24e25d8c67911c9 0xdbc2b647878f0e) (w 0x282a49cc227043e 0xa9c21b4bb38c6a 0x3c40738768886f 0x95c05c825a976b))) (q (q (w 0xb601683908173 0x2ede0a480290299 0xc6c0fd829b1181 0x16c12f4bb9839a) (w 0x2ef602e825e9777 0x19a25dfc5a30741 0x1aa25e0c4250846 0xab413c4bc39556)) (q (w 0x2f1e2f2856a978b 0x14525e4c4090721 0x10142244bcb8966 0x2f36113825e8893) (w 0x17ac32f4bcf80aa 0x2f4e10688bc97a3 0xf3a5eac2e11365 0xf3a5ebc0550712))))) (q (q (q (q (w 0x88c12f4bd9887e 0x2f76166804f17b7 0x2f7e01f80410615 0x2f8633481b10885) (w 0x12825f1c065030d 0xcdc5b54be58992 0x18d432e4be786d6 0x2fae0d8847897d3)) (q (w 0x11a25f6c1ad0615 0x2fbe27189430c4a 0x2fc61ba837b1151 0x27925f9cba5167d) (w 0x14624f2c5750a6a 0x11e25fac42d039a 0x15d45234bf7823e 0x22c02f86ac948f))) (q (q (w 0xe7e021839e80bf 0xb1402f802b04ad 0x26e202fc6ad047e 0x15fc2b642c58946) (w 0x2fe65278a588d5b 0xef623c83bd08e9 0x2eea45dc2231175 0x90c3564bfb85ae)) (q (w 0x2f5c224855697fb 0xc9a224c58b0712 0x5ac00983f1178a 0xc9c102827882d7) (w 0x172432b4bc58656 0x14d42ba854a97ff 0x300e2588aa09803 0x212c00b80150e29)))) (q (q (q (w 0xdec10c854c980b 0x30261ca882a980f 0x1532605c273064d 0x15d629a857506ee) (w 0xd42606c49b0a09 0x12045804c0f855a 0x212c0068c049823 0x1bc0b08714980b)) (q (w 0x9c2609c18f0312 0x10c1a642218442 0xd3602183a284e3 0x1eea1d1c0430dd5) (w 0x1f6c4a346eb8816 0x1f6e3d2894c8f77 0x2b4a4a3c679144d 0x17142eb494d958a))) (q (q (w 0x175e2e48ad68b8b 0x288a562c58116dd 0x162c5e74a238bae 0x2b5e2c58bd695a7) (w 0x88245dc2cd1175 0xb8450242218b8e 0x2bf631c8afc940b 0x17a4d6c5d51359)) (q (w 0x15fc49c405f861a 0x24265ef89089273 0x29ba5b7c84111c5 0x2c5954a6f8cd6) (w 0x2f3e1868bf89657 0x11225ebc00f14b1 0x106c55a4449844e 0x137e20d84de956b)))))) (q (q (q (q (q (w 0x2e4a512c41b1449 0x106c5654b938b06 0x13b620d84ec9597 0x15aa5fcc4b11475) (w 0x2d9a60ac421084a 0xc4c4474b67859e 0x305e0b284a0911f 0x9cc2e185f10b51)) (q (w 0x17542e18ade9833 0x2a9e1168aa69837 0x303e19381b1181d 0x742514c21d1451) (w 0x16fc56f4aa99552 0x12d43294c1d8b9a 0x17045444c1f8b66 0xa32611c4cb1843))) (q (q (w 0x3643e7428d84d6 0xd43e182970ba6 0x3096169818506aa 0x174c3e780d90f85) (w 0x1d6c4a487c2984f 0x9bc105873701ee 0xd546138293052e 0x309416981850946)) (q (w 0x94e1298618984f 0x30a610584a31291 0x1cdc07b87c30eb6 0x6141498297040a) (w 0x362612cc2505a6 0x1a243e74c2b86aa 0x13243e387c30ba6 0x2c4420685c31512)))) (q (q (q (w 0x1a266138c250ba6 0xdaa611c40d1845 0x8544f64c2585b2 0x30ac3e786310f92) (w 0x1e6406e84a30f86 0x54418c46898d12 0x187417080b5030e 0xcbc49e89890f6e)) (q (w 0x16a45b582610362 0x1f042f983370cd2 0xc4c3ad4c278e72 0x19e41b589eb01da) (w 0xa4a615c2d30f9e 0x30ac5b5818304da 0x128c39c87c105a6 0x308c2698a890f86))) (q (q (w 0x25b20c1c7cf0996 0x1a6c1be870109c2 0xbcc31682e308ba 0x8544f580f301ca) (w 0x309c3e881830f32 0x19e434484a30f7e 0x134c54485911846 0x1f0c31887c90996)) (q (w 0x60e3e784d10f8e 0x1a260c18a6d0fa1 0x128c344832f14c9 0x2a041b541838306) (w 0x1ca604287288d13 0x2622532c06f052d 0x19cc5f3868903aa 0x2a062e0865694db))))) (q (q (q (q (w 0x2b325f3c9df0f91 0x24343e887b70c82 0x54439c87c1127a 0x22e2566c1830312) (w 0x85417d4c2381ba 0x62a615c0dd184f 0x1f044864c2d82ca 0x308c5664c2f8e72)) (q (w 0x2e7a566cc2f0f6e 0x1f225cfc57906ee 0x19e432b85cb184e 0x30be06e87990306) (w 0x37419788b90f6d 0x81c2c482589863 0x5ac39b8bc5064e 0x1f2429185bf1512))) (q (q (w 0x5f405880b5184e 0x1e6406e806b00ca 0x30c456682dd153e 0x87c12782088163) (w 0x309c01487c90e6e 0xa606e82dd0186 0x2cfc104c2131019 0x16ac53085a89867)) (q (w 0x298654486350c9a 0x59419280290872 0x2a7c058818b01ae 0x1f443cc8acd0306) (w 0xa661787cf1862 0xbd417d89f71865 0xa433e87c70163 0x1efc61887d10c6a)))) (q (q (q (w 0x30bc3e780dd0f32 0x3743df80b08053 0x1f4433e87c70c6a 0x1f3c0148a6d06d6) (w 0x1e6439c87c1185e 0x2982014cacd05ba 0x196454f8165064a 0xbcc141864c8163)) (q (w 0x2c206bc2e10642 0xa40c4818f00d6 0x2a7a058cacd0306 0x19e45408a8902ca) (w 0x62432c80b10f9e 0x60c014818f00d6 0x18c45f3406b959a 0x1e62058c7b70f32))) (q (q (w 0x1f3c588815101ae 0x62419787b70162 0x1ac3e881830052 0x1ae61187b68053) (w 0x1934130820b0451 0x2c44169832105e6 0x1edc4a387cf05c2 0x1ac0c481510052)) (q (w 0x170c544406b8306 0x62c44a81650baa 0x1ce43e0890d00d2 0x1ac01482d30306) (w 0x187c20286188053 0x95c2c487c880d7 0x55c36088bd0422 0xb8413082ab0642)))))))) (q (q (q (q (q (q (q (w 0x22f459f40b18416 0xa3c3cc89f7041a 0x25fc10585ab0162 0x37c2538aad05e6) (w 0xb8417a8a3b01d6 0x2c6320875b0f7e 0x172c3cc88cf0f91 0x2c43e789470cae)) (q (w 0x2dac0c1817305c2 0x1f1c0f081d51312 0x1edc1b1836903d2 0x1ce449e87d1121a) (w 0xa63e0802903ca 0x3844d440b18f9a 0x546076845e81c3 0x20320c1c1651295))) (q (q (w 0x44385422981de 0x2cc03b4283800e 0x5a530c189031a 0x16a2536c5dd0b92) (w 0xd445d682b50516 0x253c19381a912be 0x1cc0348017121a 0xa2e13780110306)) (q (w 0xd32566c2df13cd 0x28aa1dcc3b90ad2 0x444a581a9086e 0x8f451444378516) (w 0x3943088b289297 0x87414a4a2981e6 0x21fa145c26f0516 0x60c1458a6d1836)))) (q (q (q (w 0xa2e07284468307 0xc0214aca2f0cc1 0x3643fa4a2b8c56 0x1dcc601886a945f) (w 0x3b43b74a6d90aa 0x5745b44b1190a2 0x10dc008800b0132 0x2fb419d80988017)) (q (w 0x2eb6527890c96d3 0x2f9e26984cb002d 0x3052617c97f1095 0x30c641f8c158b06) (w 0x30ce2d58673185d 0x30d62c482d91489 0x2c3c5a74c339866 0x212c31c8671106e))) (q (q (w 0x25fc329864d13ee 0xadc15c82bb0c3e 0x105420f842506ae 0x8543ea4b4f8b12) (w 0x30c461cc5ab186f 0x30ee32c83509863 0x20fa61ec66b1781 0x30c44fe4c399872)) (q (w 0x30c642183e907d6 0x1c2415c82bb0d51 0x1fcc2d58b4e987f 0x29125a7c8471866) (w 0x2d3c2f14a459142 0x30c43d283eb07c2 0x29122f1c7a51086 0x8543ea883f0b06))))) (q (q (q (q (w 0x29125a7c7a50b56 0x210c5a7883b0b12 0x20ec2c18c38948b 0x1fcc16c8c350c3e) (w 0x210c20f8425148a 0x16ac4bf4a458f4a 0x19cc4258679108e 0x30c615d88e2969f)) (q (w 0x1eec19f83010f81 0x193442586270c76 0xfa41f583e112fe 0x2541a84c338b56) (w 0x1f5441f4c35812e 0x19ac61a8243042a 0xfac619884713fa 0x8b43d285ab07d2))) (q (q (w 0x210c2f18a45169e 0x1f0406383048bc7 0x84410c833f0d36 0xbcc17a87bb0e02) (w 0x189c31d8639096a 0x20dc3268653174a 0xfa41f583e10ce2 0x306c2d58c2f082a)) (q (w 0x173c41d83e90bae 0xc1611688430bc6 0x193431a8bc11095 0x175c60d85ab060a) (w 0xc1642185e307d2 0x18d43dd833f1095 0xfa41f583e10c76 0x2d3e2d5864d148b)))) (q (q (q (w 0x22cc45e80c7100d 0xfe437d80270422 0x18e431b85490ca6 0x16ac20a87d50c9a) (w 0x305441f85730a6a 0x2d3c3e085cf1076 0xfa42eb8c1b060a 0x153a182c8430bc6)) (q (w 0x108c23c45e386ee 0x3343cf4b4f8842 0x2034179862f0422 0x301c5f98ba50c9a) (w 0x129c29a84151746 0x305631a8a3b1783 0x10545f9880d05e9 0x29961118a64985f))) (q (q (w 0x14d460a8c07185d 0x212c41b88470c6a 0x1874339867d0cf2 0xb6441d883f1036) (w 0x1fcc2c485830b1a 0xc14421841f084a 0x162441d4c158ae2 0x30d60e683969867)) (q (w 0x109433888a10c39 0x30e61828843083e 0x123455980a911c5 0xd642c9829f07fa) (w 0x198432f897f1476 0x30e4425863506ae 0xb3c30e4c39882a 0x7e4063879e9883)))))) (q (q (q (q (q (w 0x8c20a8911100e 0x18dc52282f30f82 0x194c32789610c72 0x2f046174a459466) (w 0x20fc40d8535180e 0x16242c1858d1076 0x15c44218837148a 0x31413f80f49037)) (q (w 0xa3c14b806f0fda 0x8c35a8357056e 0xbd43dd86fb0416 0x189c31d863705e6) (w 0x12e425887871036 0xf8441b84a7096a 0xfa404a808d07d6 0x29141828745082a))) (q (q (w 0x198207acc1504fa 0x30e407a46b5891a 0x2cbc61940f5982a 0x3d642180f50f4a) (w 0x206e4f882151865 0x198241fc2bb1679 0x203437d84e189c2 0x16bc19f80251096)) (q (w 0x1b243dd854d0b6e 0xbec45b86270c56 0x162441d821505e6 0xfac1f0881b0f82) (w 0x20dc2b8841507d2 0x2ee2364c8430f4a 0x8c1ab83590192 0x22dc45c8641063a)))) (q (q (q (w 0x10543d2c2e1155a 0x1e1c03787ec8f83 0xadc0e2828f052e 0xfac1f0835706b2) (w 0x1d141f48095011a 0x10845fb83050e8b 0x2b447144218846 0x145428b829f07ee)) (q (w 0x10540e5810506ba 0x1d9c07b80da820b 0x18fc23580ff020a 0x250c33186250c7a) (w 0x138c03783f302c2 0xc14147826f052e 0x1d40048744820b 0x2341f08297020a))) (q (q (w 0x1af4594408d860a 0x6f4082c37706fa 0x112c4ba8151039a 0x145428889c7139e) (w 0x18c4251883b105e 0x138c04686150cae 0xbf418284211066 0x30f442587c10f76)) (q (w 0xfa41f08843106e 0x4144e3408d87d6 0x154441d882f13da 0x416288846b0416) (w 0x6f4082862d05e5 0x138c1058515039a 0x1532082c8371066 0x25b431182f708b6))))) (q (q (q (q (w 0x20bc1f9c4e31286 0x82c2b885511076 0x10564218c3d1096 0x105428a81cb0209) (w 0x212c17e883309c6 0x2344218837187a 0x1d9c07689c2811b 0x2d3c07f8119105e)) (q (w 0x236423808d106e 0x25c04a866b06a1 0x211c364808d06aa 0x310460a884301ea) (w 0x210c182841f084a 0x134432b408d8d92 0x210c33b8656812b 0x2543c38a97060a))) (q (q (w 0xfa41f583e1105e 0x23418288430cee 0xc2a046c0f5108e 0xb643f940978226) (w 0x210c046861b1142 0x236212841f060a 0x25d207ac22905f5 0x1bc0c6410589c6)) (q (w 0xc160fc88c08453 0x6421f0c39508d1 0x3ac34d43e98596 0x3c422f43eb81be) (w 0x107e1bb89b6882b 0xfde28a83f70a2d 0x195a210c043122d 0x173c43f44238d0a)))) (q (q (q (w 0xeba212c94d0f66 0x132460b45518726 0x2ec060825c8c2b 0x1af649c89a48d0b) (w 0x61c0c7849d02e1 0x1b26046889282e3 0x243204cc08d0131 0x2344af4745811a)) (q (w 0x1f0604689348ecf 0x25aa3f6c08d1135 0x2344c447f3811a 0x20be04689089037) (w 0x29ca161c08d0585 0x23449e4833811a 0x20ee046894e906f 0x2f2421c08d14a5))) (q (q (w 0x23452c40bd811a 0x5e0468016908f 0xb02168c08d05a1 0x23400a42c1811a) (w 0x36046800c802b 0x263a425c08d1531 0x2345374893811a 0x23060468b6a9137)) (q (w 0x2f3a484c08d1725 0x2345eb490d811a 0x20260468808926b 0x2e4249ec08d1755) (w 0x2344ce494d811a 0x10de0468436929f 0x1a220c1c08d0305 0x2344824689811a))))))) (q (q (q (q (q (q (w 0x2e046800a920b 0x2eb24afc08d16d1 0x2345f3496b811a 0x146424684f0811b) (w 0x263e38f84f09313 0x15a24cec63110ad 0x13443cb49a58bee 0x13443c449c390de)) (q (w 0x17ec04c4a45909e 0xfc021847694a7 0x1744219861694b3 0x1ffc2e08ada94df) (w 0x2a6600b870a94e7 0x2b6e2fb85810c2d 0x2b6a48dc47b1235 0x17dc5ad4adb8876))) (q (q (w 0x5c006872c967b 0x5c3b04b4f802a 0x1cba5b4c015001a 0x2dae0068015002e) (w 0x209a5c8c47b0a61 0x2a225c9c8730af2 0x1dea5d5c4cb09a6 0xe8c2b440b18162)) (q (w 0x19b433443a38ade 0x2f0607b8730975b 0x2f1e1168393178d 0x952577c59315dd) (w 0x2edc0a580bd006a 0xc445c64bb780a2 0x2f3e2658c04971b 0x2ee25ebc0590131)))) (q (q (q (w 0x1340a74bb9837a 0x19401d4be781f2 0x8ec4994c15844e 0x30be5ef88429267) (w 0x185c619c0c10c31 0x136e0ef84da9873 0x17fc1d14c3d85aa 0x310e44988909883)) (q (w 0x1c7249ec00d1279 0x31160068015002e 0x1a62623c1df0131 0x312640c882316ea) (w 0x2b82625c0150e7d 0x19a2570c05101f2 0x160c44e4c4d89fe 0x7ac0ec8098913b))) (q (q (w 0x101e20384d4989f 0x5c2628c2dd0c41 0x10fc543417180d2 0x315621383aa98a7) (w 0x3e402681df028d 0x3400b8c4a98af 0x31660648bb89897 0x1ffa62dc2150f55)) (q (w 0x25cc0244c5d9886 0xe41e74c5f875e 0x6ac5fb402b8056 0x20ba08fc11f01b6) (w 0x318e0a08c6183be 0x63c01d84d30715 0x3dc07c873498cb 0x3dc07c872e98cf))))) (q (q (q (q (w 0x3dc07c874698d3 0x31b609a8c6098d7 0x2ee607280f31771 0x31be12185830ad9) (w 0x1452638c8e10f29 0x25644dc4c73837a 0x1c40c7495986ee 0x22e436e407189a6)) (q (w 0x31de283847898eb 0x31e63c58a6b0ef9 0x1e5207ac0f505e5 0x31f65cc8c7b97f2) (w 0x2c0a63fc2e50219 0x18f431f839907ea 0x250c5f789c70a22 0x106452b4b0389c6))) (q (q (w 0x32062718b2494af 0x2ca408680d105e9 0xd5c0548aa89907 0x2de61728b78990b) (w 0x321e0db81c30d31 0x32261888243134d 0x1742c288a104b9 0x120a645c3110486)) (q (w 0xc2a644cc8b1912 0x29764a1862514ba 0x3172646c73b0fc5 0xc2c5ef8bed0272) (w 0x317664483110486 0x138c52ec24314b9 0x12cc5204c898fee 0x71463d8788991f)))) (q (q (q (w 0x41442b4c9186b2 0xad41d14c9390c6 0x325e2658188992b 0x32663938b990e69) (w 0x1c638780710fb5 0x3c0b08a790131 0x29e601e8bd68fb7 0xd642f581cd0d01)) (q (w 0xd7a2f5cb0f0cc6 0x17ac35d4bd78576 0x21322f5cb0f1906 0x1e0a64dc78b1732) (w 0x327e3c88c9d872a 0x61a650c4d31809 0x2ee41ab4ca383a6 0x2ee645c8359116e))) (q (q (w 0x32963c48bb310ad 0x73a653c1ab0311 0x12cc3ca41cf8156 0x32ae28783589953) (w 0x51402b8beb0131 0x2f7c1858c6d0562 0x1982656c1190622 0x32c63f28caf8c82)) (q (w 0x144659c9930289 0x1b7265bc311196b 0x32b265bccb7195e 0x141a65cc48304e2) (w 0xfb463a8479067a 0x3e45ef830b0476 0x32f606e8cbb81ee 0x46413883111972)))))) (q (q (q (q (q (w 0x2e643c84cb98906 0x33065cc8782997f 0x47c65c8cb51931 0xc2c11d8c5d04e2) (w 0x326618884830232 0x330e311865b0ac1 0x2b763128add08f1 0xbd41ac850f12d9)) (q (w 0x331e318878e998b 0x117c23084b306ee 0x4641388cc115ba 0x32e464c80dd0906) (w 0x30f43874c9998ba 0x15cc1f982150032 0x264318871d08be 0x1cb463a844b067a))) (q (q (w 0x37407b80f90e5e 0x2f7c23f8c6d028a 0x11aa1f9c30b0562 0x12cc27187850bd6) (w 0x112c17e81b30a2a 0x16345ec45eb89c6 0x26447e879306e2 0x3744708c79067a)) (q (w 0x32fc27185eb028a 0x8ec15883f31936 0xc440928bdf0616 0x317423f834d00ba) (w 0xc439743f39932 0x224c407820304be 0x17ae430805d0b1a 0x32bc3ef478592ea)))) (q (q (q (w 0x1e1404c89750676 0x17ac04c47858622 0x17ae27183110676 0x1f7c32082e11771) (w 0x1e1420d84e30bd6 0x1e16082885e8bd7 0x11fc07f81350bd5 0xfcc01f8113022e)) (q (w 0x287463843f39932 0x5146358c7c901f 0x26411d8057143a 0xcec185833d17be) (w 0x203a470c1190622 0x46418880dd1976 0x28746548514901f 0x46447081b318c6))) (q (q (w 0x203c08f8cb691c3 0xfcc62e827111c2 0xc442418119123a 0x238607c8cac901f) (w 0x120c08c89e9101d 0x31aa407cc5d04e2 0x31b40a289e997f2 0x311a5dcc311123a)) (q (w 0x311e0a28bd983a6 0x218a5dcc05d1771 0x3fc4ba4c6397f2 0x31f463184e31772) (w 0xfce1f9880f08fe 0xc4448e8c671959 0x15c0ef8144901f 0x31b61ca83ae9773))))) (q (q (q (q (w 0x9c41f9880f0905 0x230c3c4480f98ba 0x203e1f9880f18e3 0xc741ac8c5906ad) (w 0x316601182e10c82 0x215263ac8c30f15 0x2ee4633823b11ce 0xc4419d833d11d2)) (q (w 0x213453587dd18e2 0x203e1f9880f08fe 0x11ac638c6250cc1 0x3266461879098f3) (w 0x46442684e318f1 0xfce1f9880f01fe 0x2f02407c2131179 0x26448e8bb911c2))) (q (q (w 0xc445ef833b067a 0x1dfc25984149783 0x2b7432087d31782 0x317423f82710cc2) (w 0x2f060e98098882b 0x311e02880f9188d 0x240c21f85cb0c35 0xcf4449809909b6)) (q (w 0x200419d858d188e 0x28743e985e50ffe 0x1cf41888a6b0cc6 0x10543fb848300ba) (w 0x29ac3e944db87e6 0xfcc26d87f498f3 0x105620a87f489b7 0x11a2654cc8f0fed)))) (w 0x32b61ca8c7198e2 0x1dfc20a8ca90fe9 0x20ac3f309b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(5,56523702268096275570393232),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,2415992837),(20,1085473625283469366),(21,8560226109437932511365),(22,125358017388681),(47,8560190076241860485272),(49,193141617416327579002919297028),(53,9445818464106941358256),(56,42041581990339065887597072992567443500),(66,1824000733125787664),(70,1139539363417579677),(74,1153060608667295901),(75,828762947891437715),(76,95668115996806),(81,53332622319625),(88,106115086336028),(92,1044936279761125521),(94,11879587974),(107,563017027590397978),(108,121504424173632),(112,50583239335955),(122,26642513949),(130,572010484829167638),(132,255041945107304755781768970244),(136,688333048816540419273290604562),(142,8892375604548789969060),(143,76775054655256758290907283),(145,819742003801809042),(158,8560081975006121369749),(168,50583239802905),(181,120409074008211),(184,460565986559529553624057397393),(187,77380661380303428462518344),(193,842268249014116476),(200,53199119357142803239575616),(201,549474892626935839),(208,7969822189595405746312),(213,139653010940059),(228,100065961246871),(231,200569862779104514964201898008),(254,131403183644834),(257,1044936280432205960),(260,218256481034277),(272,1058471818326024355),(276,8117346601489736564869),(284,8560081979953923776648),(291,1035927981531652258),(297,77380144857966261287911589),(305,1582174039611468011734122146955268),(312,15436677319),(319,6510092313),(321,109960961777736),(324,8389304349),(325,1769961385082658820),(326,6899875013320668119180),(330,972895725535838231),(340,633902075796053851399440351440),(352,869292046472691846),(353,1085464828586475654),(354,995351048690933780),(360,869297544299389062),(372,216057726263300),(373,32039744327098153717481476),(375,549493036313698323),(386,193132550214457578549212741636),(421,27202085455049552476389380),(422,15436792007),(438,887298196832829572),(439,109412279795844),(448,25390246441303525124358148),(453,125358017413317),(454,112163609419908),(455,125357748953220),(456,125358017388676),(459,1842015131635269648),(460,179227241021511),(461,179227241136199),(463,14362935495),(464,1144045712696983726),(465,130857387606182),(476,8781614064318459469990),(478,1049460773398061206),(484,5704736793),(495,1824016129241759820),(496,463922444504809545),(497,923326993851793540),(500,58337054090504977232076864),(501,224852409786389),(502,986377388634980484),(503,3837377677628564643910),(505,5152286702056434226106546801877057),(507,53332622811168),(515,1135030266232520901),(521,71334740861516989100040349),(522,42207532663246309180264844047374098526),(527,454910297112125465),(528,574469467639163060555955110020),(529,76776124679023917602144448),(530,1067479014090506284),(535,1513254010118275088),(536,1513262256791060496),(539,102815948365981),(545,1008928926708973726),(546,1008921229187940496),(547,216056316706820),(548,72543998794580340195328133),(554,14942268070955837972498),(556,3837377677628765667349),(563,2498849),(569,8191327264457341984921),(608,262472305979671137239970709532),(619,138553499295900),(620,68725986992187),(623,32040113316027771239383056),(624,69827176439899),(630,2515256504055474295104290727034896),(631,12913288357932669026334),(632,12913288357382577635358),(642,1144036915530088606),(643,1144037465621479582),(644,1144046262788374702),(657,9445818463007228428464),(661,4095654622005155168302),(680,896273505350877192),(685,69827377856604),(698,463926292661215268),(702,1040457422434017446),(715,15906611325),(716,20272937941219549022881041742085455890),(717,549500184615862322),(720,42540184510200241544432534566057295914),(733,32947139744651717431099436),(734,8707655931444088512657),(738,139104127590618),(747,139104127500461),(751,423386199433338905),(753,3984965149813551734820),(756,69827176521775),(757,19549825873306559209642233709636944033477953069078),(758,1648378493627318318),(759,1648386740300103726),(768,126456052408487),(769,1004400035360940166),(776,153384153923588),(778,1013431976647418013),(832,1805986334616305680),(833,3689546993468761587716),(834,1044950024864448657),(836,77380661380287484470231174),(837,1751958535203831884),(838,1256547180077105168),(839,562997787881611284),(840,8892393588158826258577),(841,71335257271255916770336908),(842,220454363217924),(843,1806001730732277836),(844,1783468336479453200),(845,224852409729028),(846,16175128751),(849,3350793),(850,1148550411634393254),(851,1751943139087859728),(852,1765453937969971216),(853,14647120165776485146642),(854,127008962560166),(855,3187039),(856,77380144830940814427586705),(857,25388696716618210033680388),(858,69827176407131),(860,3252503),(862,8523427187535362965650),(863,3219739),(865,17614096474918247351157474233877225490),(866,3984965149814021595204),(868,1013405584475791494),(870,3252517),(873,3252519),(874,3285287),(876,3350823),(878,837758600931737658),(880,1085493416627118216),(883,3959873558),(884,3350833),(885,108312365498509),(889,3252551),(890,3285319),(891,563017030879158357),(892,1076417492459208742),(893,1783483732595425356),(894,549471593823551514),(895,3219805),(896,1837526928123871308),(900,1769972933713313868),(901,900808995714924616),(902,20605184107796781495969785073182670868),(903,774708206148550700),(906,1144003375592931454),(909,46734747738132),(910,1026909785281298532),(912,16107651092),(915,729668911339962396),(916,1652863947285708816),(918,1035916984536039526),(919,963859390498111574),(920,864780198695960640),(922,89070240825428),(923,819744202422255670),(925,102261359853597),(927,729666712316706840),(930,106115422617734),(931,1134996176338190460),(944,1008895386771816544),(947,102816619298950),(960,65893984305373307922112576),(962,69521130406317959513022486),(963,1053962173263609884),(975,20771398479256600583530397227857100804),(978,572010484225024059),(989,1053962173263855674),(992,842261651340263558),(1002,59380540940324),(1005,463042169349179571497212215443),(1014,1013405584475758726),(1017,6899906537417474154630),(1026,128657491853396),(1027,450582),(1028,77077913371518165686026374),(1029,7674638256168252833925),(1030,26642636804),(1031,1787953793561018386),(1032,102816619536547),(1033,1580806353247780880),(1034,38388006891175752147410990),(1035,77077913394053208400593041),(1037,1085473624947933318),(1047,828762947555868816),(1049,1148541612990931078),(1051,140200685731974),(1053,140200283078790),(1055,53330676391953),(1057,140200014643334),(1059,106115154182278),(1061,77378373727311667429376134),(1090,51682885427222),(1091,53332152868895),(1092,77380144799411771899379857),(1093,1058434982672908420),(1094,52594619603403980974112900),(1095,7121163872514973270161),(1096,8892371076209278582920),(1097,132503030710406),(1098,8707705472689860993164),(1099,2877912777172151681040),(1100,2877912777172151705630),(1101,77078356138428424200396934),(1102,9445818464107210006701),(1103,8389492795),(1104,1450049),(1105,122060556427423),(1106,15905824890),(1107,9445602261634255102097),(1108,32039854985043495507607556),(1109,2150185509078979950894331681980420),(1110,105565600006289),(1111,3691282452),(1112,8389492787),(1113,450580),(1114,1044926384022028337),(1115,483364),(1116,483348),(1117,828757450333233285),(1118,218255339962372),(1119,140201154904115),(1120,869290396399935622),(1121,6510092317),(1122,8892375579807764914321),(1123,108311895253074),(1124,1062976521021980845),(1125,77380661380311125580972207),(1126,9408979020804519690448),(1127,6778404909),(1128,9335110950025413558412),(1129,68725181472797),(1130,127558852591799),(1131,572010485164728352),(1132,8634089657920746111004),(1133,130857387729062),(1134,128106527227976),(1135,66496823744054705210744882),(1136,65592158705858669905649797),(1137,32039854985043496313012240),(1138,9445818464106941382849),(1139,1085478023464272017),(1140,95668115996756),(1141,56631627382820),(1142,72846340934460285912662152),(1143,436895897662758932),(1144,8449514106052710547592),(1145,70126110225834137407783044),(1146,11878793260),(1147,27204003916433218269806615),(1148,72846488539943020782952624),(1149,7969898764533436194964),(1150,47834460618772),(1151,139654084813037),(1152,12953460820),(1153,70126110081705203691749508),(1154,106114751643782),(1155,5192893615759615162255549444726960),(1156,596756922371453720033125007494),(1157,77077913344507014825640081),(1158,1153027619761135750),(1159,554626153516774707917492453380),(1160,450598),(1161,8006792235634129403924),(1162,6494033130150792765585),(1163,574469467638996418572978274436),(1164,8560118002701748928556),(1165,1040455223880638665),(1166,101167352012950),(1167,8412580045369423429668),(1168,1153027619828400287),(1169,1139534413736288409),(1170,68725986992148),(1171,8389361723),(1172,69827377799213),(1173,1040450275608436886),(1174,14610226646838981910546),(1175,8560329682331475583112),(1176,9445872508951737270445),(1177,8560320675683251806344),(1178,106115154206864),(1179,68009493773189175684808840),(1180,1040457419145388178),(1181,8892375579808369000584),(1182,631420150498008126055739801686),(1183,77380144799410671112683673),(1184,77380587593328782958895257),(1185,69827176439895),(1186,9297717512834285543444),(1187,1139543211641413805),(1188,50583239426073),(1189,127006143783075),(1190,106115154452614),(1191,797232802361991302),(1192,15638011988),(1193,1049449226981654592),(1194,32038231518424479794610180),(1195,842259452048605331),(1196,3837377681477190885412),(1197,1044936280432304264),(1198,9445818464106203160752),(1199,6899911046515263668358),(1200,8389361715),(1201,6789190044178802049160),(1202,725165861937872960),(1203,9445881516150992011439),(1204,141304223498324),(1205,9445602263284059447430),(1206,8523595827),(1207,69822948196394),(1208,5704810516),(1209,468414498119122961),(1210,51682885672982),(1211,499958389490360388),(1212,4362215433),(1213,33549388792942766262992900),(1214,3959717908),(1215,8523849836),(1216,33551602663459632055566352),(1217,33551454981403058934890512),(1218,486445941273698340),(1219,68725986533401),(1220,866596112242180292797012377630),(1221,9445818463005819084976),(1222,1148550411701772471),(1223,15053110669932885622814),(1224,1351730),(1225,1318977),(1226,1013430327178879174),(1227,1085496718383702214),(1228,77380587593335932066791632),(1229,5704663065),(1230,15368945748),(1231,1053962173263904832),(1232,5704548377),(1233,563009334029361188),(1234,1148550411701772454),(1235,968375087236694169),(1236,50583239294995),(1237,128655344099495),(1238,1085480221749313693),(1239,141304223744096),(1240,9445818463007429755073),(1241,46732599918617),(1242,5704736797),(1243,46734747664409),(1244,454914145604149268),(1245,454911396825079828),(1246,3837377677627759034388),(1247,3726679198787327729684),(1248,454916894383218717),(1249,9372085521654668328988),(1250,972895730301067417),(1251,50583374045252),(1252,4362313753),(1253,968375087236694163),(1254,141304224292990),(1255,50583374045204),(1256,139653614739582),(1257,53330676416541),(1258,11207630898),(1259,3959873574),(1260,9334975835989278490781),(1261,56631627382829),(1262,495453140528439366),(1263,6778478637),(1264,828750302836629639),(1265,436899746758762521),(1266,463926292795432998),(1267,47832447205401),(1268,623970747088492822840660992085),(1269,6174711828),(1270,50583239426068),(1271,193135270555792614949463916548),(1272,450596),(1273,67626139820052),(1274,1071984270166909129),(1275,8389484589),(1276,31133492715770148257153028),(1277,68726725247027),(1278,1139541013557887076),(1279,46731391868936),(1280,5704663069),(1281,3837359656632313847816),(1282,3959660569),(1283,3691298838),(1284,1153027619291398297),(1285,68727664812061),(1286,68725986779165),(1287,6174711837),(1288,995381289220677764),(1289,1148550411701772486),(1290,8560194574893215695001),(1291,30239925608495),(1292,213857293451268),(1293,8117346601489669456017),(1294,8523849822),(1295,53332421566534),(1296,8560118013149794459784),(1297,1139541013557887020),(1298,38387305919409498815537198),(1299,1153060609002799277),(1300,25691666068309712209895445),(1301,6644228134),(1302,3837377677628094578708),(1303,121508920795200),(1304,864760401983127606),(1305,8389361684),(1306,6174711833),(1307,87421510385811),(1308,837765198806908986),(1309,8523849820),(1310,77077913394053208803385520),(1311,47834460635158),(1312,50583374045213),(1313,68725651447876),(1314,1139532208202743836),(1315,463926291855884326),(1316,7674638256168789745804),(1317,131957100593356),(1318,463918596079820822),(1319,1153027619828244625),(1320,65289927187904618030112904),(1321,9408924976504311513222),(1322,6789226074624954130568),(1323,3763460089245669244944),(1324,14497276039),(1325,8560284664479895593158),(1326,69822255308792517261770839),(1327,995415928669397190),(1328,66498447125092136012382340),(1329,15053020599040051159118),(1330,1062946280693801093),(1331,262472608211103519597639385092),(1332,65289927187904618030112916),(1333,69825498636347),(1334,131956428963965),(1335,77380587593335931865243849),(1336,1062944631225032837),(1337,1139541012483932224),(1338,5704704029),(1339,77380661380310575825158317),(1340,905319193217540233),(1341,7674750854956036792460),(1342,702645110457991189),(1343,1135028616763637789),(1344,1153060609002922204),(1345,995408229403304106),(1346,77380144848956862405533818),(1347,77380661380308376802107568),(1348,1053962173263822902),(1349,1143997876692230165),(1350,1044931879700324389),(1351,1008892082800304153),(1352,1085495068914647213),(1353,83014805782536),(1354,32039854998555396720361488),(1355,14831755293),(1356,70730204146716229030150216),(1357,792728653180010605),(1358,53332421550100),(1359,139650460467345),(1360,68725651447833),(1361,131951865069653),(1362,89620399431826),(1363,127558851878951),(1364,237708063293524588113074257936),(1365,69827176439839),(1366,69825498406943),(1367,8523825231),(1368,28713242729567838944813060),(1369,69827175915551),(1370,38387305910397901178519568),(1371,25993897523213369436422148),(1372,52232909922324),(1373,427877700808679444),(1374,141304223744064),(1375,4362330137),(1376,141304224292960),(1377,6510207008),(1378,1085496718316462281),(1379,46734680629268),(1380,141304359002208),(1381,307041169819196846699693965332),(1382,5838921753),(1383,3911115110478942461956),(1384,53330676416537),(1385,1031434827935907973),(1386,77380144799411771899715744),(1387,1031438677367636101),(1388,77380144799411771899748512),(1389,77380661380311127124877513),(1390,968382781603176531),(1391,1135035763589218428),(1392,7231902889800170152069),(1393,15053097153635639844884),(1394,119686534126683053747322905),(1395,6510313551),(1396,30529029805962833669799940),(1397,1153061708514549982),(1398,32439284260889),(1399,4095668132804037279793),(1400,69827377733723),(1401,53332488216599),(1402,46733807747091),(1403,131400163344478),(1404,81919455436868),(1405,69827377668125),(1406,8389353557),(1407,77380660763244851725328454),(1408,72846340934460285912645768),(1409,314467601165969492168164360264),(1410,1135009369202589819),(1411,128654404575399),(1412,55528692809733),(1413,7969822186295729070101),(1414,534845713204365858471767244932),(1415,6510092319),(1416,125354526933013),(1417,436865108451442708),(1418,572010485164728400),(1419,30225949719762041823182852),(1420,4058752127208774099017),(1421,5704704025),(1422,51682885427225),(1423,38387933023129164310626320),(1424,1787984582302801971),(1425,69825297047590),(1426,51682885673030),(1427,68726725304412),(1428,10256632915856673923093),(1429,6862981524623493144709),(1430,1044936279761002629),(1431,8389435437),(1432,1787996128852721668),(1433,20771398479259925646250359645473644573),(1434,4612172464368527310916),(1435,59380608049188),(1436,23575750736078931868385284),(1437,26642513945),(1438,1148550411634614487),(1439,14610384323408709820494),(1440,8389353501),(1441,8389402715),(1442,1368119),(1443,127558852591671),(1444,47833453846550),(1445,114912388489348),(1446,14462814860124271362078),(1447,1053968771273293926),(1448,3355762723),(1449,8560226109437932765329),(1450,9445818464105330712752),(1451,999920078253449373),(1452,1153061708514517151),(1453,1148550412104376535),(1454,1148550411634647238),(1455,9335106465118356217914),(1456,1153027619291373721),(1457,139100703981626),(1458,13423386765),(1459,1085494519158866093),(1460,1053965472738410592),(1461,1053962173935091798),(1462,1085496718383702182),(1463,72539460291987127899766800),(1464,454911396825079837),(1465,11216075287318893994000),(1466,1787984579886465028),(1467,57181383196708),(1468,237587),(1469,1788145112879243293),(1470,9335137996365679427757),(1471,140754468831325),(1472,140203907670214),(1473,55531042054164),(1474,55531042054173),(1475,140754467790941),(1476,468430992672432175),(1477,563005483993301021),(1478,127005875183766),(1479,1328604774115033104),(1480,77379554490086765215948960),(1481,131956697792617),(1482,8892371075659052818568),(1483,7969817686545936883848),(1484,6510256157),(1485,121502545084448),(1486,6778445869),(1487,486444290798067732),(1488,59380608049197),(1489,68726456885293),(1490,8389484645),(1491,563009333223923732),(1492,8892389086209070366883),(1493,9335106465118087782454),(1494,1148557009174143198),(1495,990912324880556115),(1496,9335137999664684073153),(1497,69827377766429),(1498,10200784917),(1499,65288783408690761399582853),(1500,6789108968389319229585),(1501,8560194574893215678609),(1502,8560194574893215678617),(1503,1144045712898310318),(1504,6420192103512862228614),(1505,118479416344720867435331600),(1506,8633945524040033935514),(1507,1044962114592628775),(1508,130307430326404),(1509,436900846605959197),(1510,8560320675682781823109),(1511,76776124651994072158019710),(1512,69827176489007),(1513,1787953793560887300),(1514,46733203898393),(1515,35737148063761),(1516,783714856385847430),(1517,8560118009301302313093),(1518,1044936280230731909),(1519,12349530247),(1520,9445881514501187780822),(1521,5903665253400882323589),(1522,1013431976647172250),(1523,65288783381671362860032133),(1524,69827377872990),(1525,118210788843670),(1526,101167352037535),(1527,69825498636358),(1528,262473817026211141840735059986),(1529,14610384323408374276174),(1530,436899746289295377),(1531,999917328065290387),(1532,69827377766485),(1533,8560194579841554874513),(1534,127008962560183),(1535,1153060608600146093),(1536,486445391383437348),(1537,68725986992153),(1538,1144042962843959422),(1539,468429893161000965),(1540,9371846778646071795783),(1541,129205167038618),(1542,1144036915731415198),(1543,9371950397727022956698),(1544,72846340934452039239540872),(1545,5152276789468475225108085965226110),(1546,69218235003760929485684869),(1547,999920078253678749),(1548,1085496718316232877),(1549,9298244510966569345148),(1550,9298244510967307911292),(1551,68726255525965),(1552,76473450488741795449978934),(1553,1220667),(1554,1153054008711512224),(1555,6778363924),(1556,121507108528153),(1557,10000048173),(1558,8117553783565672751244),(1559,140200082071696),(1560,2150158270771006113733280138633246),(1561,77380144857966264442298513),(1562,123616244075262640916799518),(1563,59380540940333),(1564,9445818464107210014865),(1565,864791195691499647),(1566,8892235962171398496401),(1567,262470492037476332242832039966),(1568,1148544912935215270),(1569,72846303856306408943321222),(1570,1053967671761666148),(1571,55617007876359857164566661),(1572,4624884587410657028937719461576708),(1573,1053962173263577112),(1574,1153061708313092311),(1575,869290396399902854),(1576,77380144848956864553558161),(1577,77380661380308376332140689),(1578,941309501624598596),(1579,7969700589106730508421),(1580,38386973792431284972462101),(1581,1008900881309761573),(1582,8523404687680241852569),(1583,79792941346134117385961476),(1584,6789226066378147176598),(1585,9298122853295369928789),(1586,42041460251313184637861118112282247301),(1587,729669461565677652),(1588,7895936133009253769302),(1589,9297888682611179692156),(1590,3837386685926861209608),(1591,132506654916791),(1592,69825297309766),(1593,436900847075991583),(1594,963856088674517057),(1595,76775054668776904028569750),(1596,7084387463660657369152),(1597,9297861644516982431772),(1598,1134992876527951957),(1599,10256632927401948676119),(1600,572010484829167686),(1601,1252030385236410391),(1602,237708063994559411358594727960),(1603,14610172622886114959389),(1604,571992982765573556913983725632),(1605,1040442027123351617),(1606,125356808290333),(1607,53332153114653),(1608,1134992876527951937),(1609,9298122853297181958166),(1610,127007955738790),(1611,9335038877586894831764),(1612,1035913683048079425),(1613,117658213949526),(1614,7379400247656378327068),(1615,8486403079599613861916),(1616,76776124651994073097543806),(1617,5866771765253798789260),(1618,1134992876527951956),(1619,76775054691297648394346644),(1621,53332690051137),(1622,572013783833829449),(1623,8523595835),(1624,1035930177400258654),(1625,6789090952341407989825),(1626,6789090952341407965249),(1630,42207532658296362448881344877815840917),(1631,1035913683048079445),(1633,4686026994657910317094),(1634,572010485231656980),(1635,139098690715676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475727,get4 s2475727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4643fa89750fed 0x10561f9841501fe 0x46423f827108f1 0x105426e84e30fee) (w 0x1d821f9cc5d07e6 0xc4448e811f196a 0x136e07b8760882b 0xb8c48748e191c2)) (q (w 0xbd44fc81b71712 0x2de4255835906ae 0x1c6c1bc88e10f1a 0x26c56e845f08c2) (w 0x1f8419d833d0132 0x15dc20a80dd1172 0x247442782711042 0x20d4434831108fe))) (q (q (w 0x1b4411a43798e96 0x2ee45e04415888e 0x120c02e8cb291c3 0x239c4354bc18622) (w 0x1d2c11d833d0132 0x136a654c3110676 0x15cc2b044db81f2 0x1b442f38383046a)) (q (w 0x1a6c22386fb0dde 0xb8c0138bd1117a 0xbd417d86270c56 0x136c3c68b790956) (w 0x112c22f871b1952 0x120c1d28913109e 0x2f0406e88b90fc2 0x21a417e837910b6)))) (q (q (q (w 0x264412a4379906a 0x158c435822d1126 0xe54236862d0c52 0x216c3a588210aee) (w 0x219c29a8b888957 0xadc0548ad31552 0x1b4641a835906ae 0x3054224889315a5)) (q (w 0x5cc36844498712 0x2a415c8aa88da3 0x1eac377c35906ae 0x49436887611022) (w 0x5cc3fc88350622 0x24cc22487608da3 0x1d2c2b8857310ce 0x3212368c3110da2))) (q (q (w 0x1f84320835917a2 0x20d409281730da2 0x27c0bd46d18ff2 0x1b04643815906be) (w 0x9c5e888bd121e 0xbec489862705c6 0x3c45bc88b905ea 0x13a427586d10f1a)) (q (w 0x216c255884f12ea 0x45c0998139069a 0xde407f81190226 0x20d462e88690622) (w 0x95204fc3f30ff2 0x32d438a4139847e 0xc4408c891d023e 0xc445cc8797197a))))) (q (q (q (q (w 0x2164138886f0232 0xc44659411f88fe 0xc444498a2082b3 0x2744440811700ba) (w 0x200c02e81590eaa 0xafc166809882f7 0xfce10e825506f3 0x3e407b891d0e29)) (q (w 0x120c3cb817b0266 0x317408f83111732 0x216404f880310de 0x1c8c2f7409f813e) (w 0x20e462c88b8823f 0x2fe440041338fc6 0xd640e2879482f7 0x2b428b44ab943a))) (q (q (w 0x238c0e6835f09d3 0x2f445f48b0f0bce 0x138c51d84b5094e 0xfec1c046d18c6a) (w 0x52405b882e921f 0x262489c1190296 0x52c0a4833b016e 0x2f060ae8ca29323)) (q (w 0x21ea60accbf10a5 0xf4a62cc85317f2 0x327c6404c5d887e 0x1e943ef4c858f12) (w 0x1441c64c9f9062 0x162437089ad023a 0x138c6564ca3844a 0x3e407b84209967)))) (q (q (q (w 0x52a210c913138a 0x112265ac11301ee 0x108407c834d0342 0x32d42c58933122e) (w 0xdba210c31100ba 0x244c4e2891d01f2 0x17aa224c3110232 0x230c64245eb81fe)) (q (w 0x2fc4174c859936 0xe2448b8113029a 0x162c49983d307a2 0x1ea265bc05d0622) (w 0x53242fc85f13b6 0xcf404c81df0bd6 0x32d44268c9f0676 0x158a2f5c31100ba))) (q (q (w 0x30544edc5350ae6 0x32e64c9814c982b 0x230c3c4897501fe 0x317265dcc9b09c6) (w 0xe5440e4c5d8b1a 0x52a65ec97508de 0x26464c88cbf807a 0xc4448980f70891)) (q (w 0x10dc634814e8893 0x26442f805703be 0xcec40f833d06ee 0xc445ef8c9f0bd6) (w 0x1c722f5c85d109a 0x2474623899101ee 0x25d419d80ff067a 0x214441c87a50fc6)))))) (q (q (q (q (q (w 0x138c1888bdf0c62 0x15c07b8b0c90bf 0xcec04c8c471322 0x3fc1ca87d7067a) (w 0xc445ef8cbd18e2 0xcf457c8990961b 0x20943c2837701fe 0xc4458688531962)) (q (w 0x1e16535885f09c6 0x215242fcc610299 0x1f7419d88e918ba 0x217c07f811712ea) (w 0xc44535878500ba 0x11242f584e3069a 0x1e3a2f5c631013e 0x30523c2c8511732))) (q (q (w 0x27141858393045a 0x17465d485f8232 0x17ac3c2885f190a 0x17ae3188311013e) (w 0x272c48e8bb706dd 0x90c1888119138a 0x169c0bf832690bf 0x53c47f85090846)) (q (w 0xd3c02b81df1886 0xe8c5f682b50132 0xc445ef885f0486 0xd3e04f85eb02ff) (w 0x108e271831114b9 0xc445ef885f18ea 0x24e449748ff813e 0x17aa4c8c2430afe)))) (q (q (q (w 0x1fea1a7c34f11fe 0x13745e545eb93b6 0x5340d984750fea 0x1124138877f00ba) (w 0xc4404f8119138a 0x52c07c873091ff 0x276e1888cb5123a 0x276c07f89750fe9)) (q (w 0x138c65687ef00ba 0x1dfc64787f493b7 0x1ff447f87f713b6 0x217c64448ff813e) (w 0x27c1a7873d11fe 0x31f4652434f8622 0x213247fc09f0892 0x27a463349db98c6))) (q (q (w 0x2fe440e49e98296 0x24744f44a5d9052 0x106436849e98622 0x27a407f8c9308de) (w 0x31646568a5d00ba 0x23fc04f89db09c6 0x2ecc3c5446f869e 0x138c25546d190c6)) (q (w 0xd3c47f846f0da2 0x12ae5fc874688df 0x2f7c42f842313b5 0xd3c188809f08de) (w 0x20045fc87f48847 0x1f821a7c34f0846 0x37426d88b91952 0x208407f805d0296))))) (q (q (q (q (w 0x108e1888cad12ea 0x22e404c833b0fc1 0x53406e81df03a6 0x11be3a583110296) (w 0xebc1bb863110cd 0x11b407f846f008a 0x112c4108577072a 0x1b4604f834f109e)) (q (w 0x1741888993029d 0xfcc62d48ff8ff2 0x37426d82fb0476 0x45c3a5831111fe) (w 0x219a26dc05d08de 0x1b44210c4db0842 0xd3c42d88690e96 0xd6226dc09f0892))) (q (q (w 0x1184013880d190e 0xbec313862d17a2 0xd62368c0f105ea 0x11b431682f51616) (w 0x23fe1ca8cb901fe 0x1fe441a86d1109d 0xd3c26d878d10d2 0xd64055868089b7)) (q (w 0x11464183b10d76 0x15dc1ca88ff147e 0x2ae27582fd024a 0x108c05584211041) (w 0x12f43c6844910b6 0x1d2c41a8311013e 0x21a43fc8bd11476 0x136c436884f0c6a)))) (q (q (q (w 0x325404c40ab869e 0xc4402b830b022e 0x21aa210c2430e96 0xc4423781171886) (w 0x2dc442744238e96 0x20841cf86ad10ce 0x1fe4211878d1916 0x217c210885b0486)) (q (w 0x27c1a780ab0e96 0x109c1e6882a8157 0x108608c8474869f 0x14641c983a7069d) (w 0x53c07f81b308da 0x117c06e83710296 0x22da1a7c44b138e 0xadc1af44238416))) (q (q (w 0x8fc41589d104ba 0x77c2368099072a 0x53c0d080ff0366 0x686188875502b2) (w 0x1ed43188c2710ed 0x22e438a87eb1022 0x220c0d080dd01f2 0xc4465a834f0962)) (q (w 0x1124432844b10fa 0x200c4378b990f2e 0x1a020d0c0ab013e 0x52435d88e10532) (w 0x10b422f80dd1652 0xec427280ff0a1a 0x15dc1ca8469147e 0x684022805d1056))))))) (q (q (q (q (q (q (w 0x21f422488650896 0x212404f82fd024a 0x2e643cb83110eaa 0x22020d0c0ab10de) (w 0x27c05587551212 0x26ec645882a869f 0x264443b834f01ba 0x2e643cb8311196a)) (q (w 0x217c432880310de 0x2ac04f87550342 0x12c40bf8882869f 0x1ab443b8377138e) (w 0xd3c02e882b073e 0x684121885f10ca 0x1d5404f8b990f2e 0x2ac42c80ab10de))) (q (q (w 0xb8c17286b2813f 0x5fe10a8b768157 0x198a0d0cbf90f9d 0xddc3d0434f8aba) (w 0x31c22f44498f5a 0x111c174844f0606 0xec24e840688df 0x101e037818f030e)) (q (w 0x198c31e841d1301 0x1bc632449d8cc2 0x1bc4257870889b7 0xe6431e863f1606) (w 0x143664089430832 0x197c15286d3046d 0x14dc29c8a2b0df6 0x15341fe84a50c46)))) (q (q (q (w 0x1ab61bb854f12b2 0x325a274c0a909d1 0x408746d182ca 0x1aa434c846f0d72) (w 0xd42000cbf515e6 0x4544ab43518346 0x14540e7851088df 0x217e3188800839f)) (q (w 0x299a47fc8eb0d59 0x30d24c0c5390a6e 0x2ecc3e749d1837a 0x11be07b846e93d3) (w 0xf42114c0f90451 0x217a479c8f30072 0x302c00a485f8962 0x17045114a2b82c2))) (q (q (w 0x1cc265801494bb 0x9ac1a881870312 0x3dc0b0832704e6 0x32045e3866286a3) (w 0x17044024af99222 0x5b60d4816c9607 0x155a4d4c0e51351 0x32ac3304b0b8712)) (q (w 0xe5a586c6351476 0x17b4295872b0856 0x145c152855d0857 0xc0444384690cc6) (w 0x189c312863d0c7e 0xc9a594c4e30cc2 0xa54403416d82da 0x203410682f296e3))))) (q (q (q (q (w 0x27ac079828b178f 0x143c58f86609797 0x1a643548bcb095e 0xd5c1ac82b90576) (w 0x20fc3544bcb961e 0x1efc5e5483f888e 0xafc1464c0b8f72 0x4d40a088e1182b)) (q (w 0x74c60a8098826b 0x23445d5818f1436 0x1cdc11180f900de 0x1e943db818306a2) (w 0x2e64605877b0f32 0x1ee439c87bf0c8e 0x302e04f87c3013e 0x329a47fc57911fd))) (q (q (w 0x9c400084790946 0x119407f85590466 0xb6c0058070986b 0x1a742c1825916da) (w 0x30d43d787b10da2 0x112447f820b0422 0x11bc3d086310f5a 0x8b4403812508fe)) (q (w 0x4fc0a081431222 0x302c3d187a50f36 0x2e3ce8b990ef2 0x138c640834f0a19) (w 0x1c624187a9074a 0x18bc072863d14cd 0x9c40008add08c2 0xb7c2ac85350466)))) (q (q (q (w 0x119440380ff1222 0x15b402285508003 0x160c3d8413f84b6 0x86400087af027e) (w 0x15e447f820b0422 0x1e8431887ad0892 0x8b4038847f0016 0x4943ce87a31222)) (q (w 0x8b445a40019816 0x27c4105891106ae 0x43c10686108017 0x3cc072880713e2) (w 0xb7c1ac82f5037a 0x4fe232812500e3 0x2c2c688411795 0x2e09f848300ba))) (q (q (w 0x2ba209fc37711fd 0x3cc07285b7094a 0x22bc2f1854d12b2 0x1fec10a857906ee) (w 0x1fc423f87ef0c62 0x2be42ae87fc869f 0x112627189110cc6 0x198c224855d12a5)) (q (w 0x32042a8c4e31222 0xd3c308c4830fee 0x660580010016 0x31c10682130d65) (w 0xbd440388c313e2 0x49400087f50f4e 0x280a000cc0b05be 0x8c41cd869912f2)))))) (q (q (q (q (q (w 0x1ae422386f5045e 0x2e08786b70d76 0x18f415e86e914c5 0x6f4579866106ba) (w 0x2c03f807b09ce 0x5044b188e08017 0x1c2c028822309b6 0x1f5c0c183510506)) (q (w 0x198a141c6470f06 0x86a1a7c41d0836 0x2c00285790d9e 0x1c72005c1f9069e) (w 0x1e14099818306a2 0x1ae6323801b0432 0x4cc0c18ae10e39 0x11841b883770f0a))) (q (q (w 0x2c06280e5089e 0x2444403827d024a 0x3e4385400b8416 0x1f5c141818306a2) (w 0x1ae400587830f4a 0x8b4318834f13e2 0x2e64403891101fe 0x302c0008647013e)) (q (w 0x2762005c47f08ca 0x504470838b057e 0x2dac0a086d08267 0x23441e1838704b6) (w 0x1cbc111806f0076 0x326c64f818306a2 0x4220a0c05d0c8e 0x2ca42868887039a)))) (q (q (q (w 0x37407981410213 0x8b41a783a505be 0x60c63442839222 0x191c64d8c9f0282) (w 0x22bc35c81090283 0xd3c11686310506 0xb7c000809f1222 0x2c24183a51816)) (q (w 0x25644c0854c8017 0x18c43fd857906ee 0x1fc417b80f301ca 0x2f0c31e8a628213) (w 0x43c03f807b15e6 0x1a6c34a84470d76 0xf0e0728af48507 0x8641e18283100d))) (q (q (w 0x18c43fd83770422 0x119423f87ef0212 0x18443f882df024a 0x136a005cc0b0016) (w 0x1bc01d80070266 0x1b42099c22300a2 0xe1c59488050366 0x2344099847f0282)) (q (w 0x88c03786310076 0xd44633873500a2 0x3fc11687890306 0x1f7440389111186) (w 0x2c3fa882d0f4a 0x302c323809f0002 0x25b42ae83008003 0x138c2868c810cc6))))) (q (q (q (q (w 0x4ce0798b088017 0x50607986b9115d 0x7341ae80ad0a31 0xa0c35d822f0d02) (w 0x201c4d48af3021e 0x1e6a056c34f1222 0x13a415e422f981e 0x298c37489d106ba)) (q (w 0x5040568387869e 0x6ac33182a5045e 0x1c4320863d09ba 0x11943188b7108ea) (w 0x2444000809f024a 0x1c6605880701fe 0xe540d5c2a50939 0x221c6408663039a))) (q (q (w 0xd3c2718b290016 0x3415b89d8845f 0x6340d9816506ba 0x1bc251814711a2) (w 0x1cbc05680510446 0xd44318814118d2 0x327c3d48c9b0306 0x3fc0388bcb045e)) (q (w 0x4944038911069e 0x302c0008647013e 0x50607282f480e3 0xaec15c868d021d) (w 0x31ca087c357161e 0x85c475435189ce 0x138c1178b22842f 0x198c1528386845f)))) (q (q (q (w 0xbd407980ac870f 0x1fba056c22f05be 0x8c408487fd1256 0xa0a084c2df03f2) (w 0x18c43fd81330282 0x1fdc08482df0fe2 0x201c07f8911024a 0x1ab40fc82368213)) (q (w 0x15fc53187fb0db2 0x1fbc2b887fd039e 0x11242ae863d054a 0x250c08586630aa2) (w 0x4242718c8f1902 0x1fc40928911100e 0x5062bc89588213 0x12820e7c57313b9))) (q (q (w 0x422224c1650996 0x1c60388c0b0002 0xd7404c82b70519 0x51c084c1b303a6) (w 0x144111806f18ae 0x60c39a8c67000e 0x43c06382f483a7 0x1e2423781d30f4e)) (q (w 0x1f7440388c301fe 0x191c09282df0f4a 0x6aa087c84d105a 0x24445f786630aba) (w 0x201c594810b039a 0x1fd408784e3105a 0x6605800100e2 0x1c60b284cb0451)))))))) (q (q (q (q (q (q (q (w 0x12aa087c223080d 0x1fa20d5c46f086e 0x1eca0e9c8450f4a 0x8a65fc88451796) (w 0x6aa0e9cbf903a5 0x31ec11481d3021e 0xe9400589da821f 0x4d4087400b8906)) (q (w 0x14407c806f0446 0x2c0e981ab000e 0x5ec0d08c7b0452 0x2c53a89e88017) (w 0x315c08484068017 0x14407c806f0446 0x201c3a981ab01fe 0x8a46488bf903a6))) (q (q (w 0x8bc4ed41098342 0x5ec00581a10212 0x215a005c001013e 0x400587f5161a) (w 0x2e2bc8ba08003 0x1aa434c8b7b01e9 0x43e2bc89768213 0x2a40ca80f11551)) (q (w 0xd5c1ac82f5053a 0x49409ac8071222 0xb7c42787f9106a 0x604f80010f8e) (w 0x4d20d0c20b13e1 0x2acc554413585be 0xd64054829f0357 0x2a414e830483a7)))) (q (q (q (w 0x8a61ab83591222 0x8a2146c20d107d 0x8a60118807018e 0x2c3c4fb8c3106ad) (w 0x2c3c11489f0860b 0x2124203c2df05ea 0x200c04f87d110de 0x30fc1ab40018002)) (q (w 0x18fc270409f961e 0x17241398a7088c3 0x132c5158c4b0e7e 0x1276323818309a6) (w 0x1f6c0c7806f0e7d 0x1ec08880a28957 0x111c35086b70096 0xb9420f89b706fe))) (q (q (w 0x96a088c62d05c6 0x1cfc2b8822300aa 0x1d8c4ab8ae90a9a 0x4fc06e80e508b6) (w 0xd3c25284af115e 0xef209fc2df0266 0x1541c3825b09ba 0xddc31787630c7a)) (q (w 0x113c1e1873f0a8a 0x82c1088283018a 0x1dac0c18133027e 0x18c432387590ede) (w 0xbf418a822f05be 0x2444116834f0002 0x12aa09fc80701fe 0x60c19e833b1326))))) (q (q (q (q (w 0x1d6a0c1c49d0c8e 0x2f2c3ac8183015a 0x27ac06e80ed0eba 0x2b60008ae70f4a) (w 0x2b4117c27f0ed1 0x29f44f540ad8002 0x4056822f1732 0x2f2c0c18758815b)) (q (w 0x27c417d875b01ba 0x43b287a50eba 0x60c06e8cc48507 0x85409f87590eb6) (w 0x1d74318876f0506 0x1d5c00087650f4a 0x8bc0008b9904fe 0x21aa056c001015a))) (q (q (w 0x12344b6413f8ba6 0x1c4432381730986 0x60c54783588307 0x1c6c4db8027101a) (w 0xbd417d89eb0c5a 0x2b43b6884f01da 0x1a8402540ad8002 0xb8c172841f088e)) (q (w 0x2fe43ba41838c5a 0x27dc10d422f84fe 0x203450c86fb0d96 0x26dc4bf80270a8e) (w 0xb9425484bb05f6 0xbd4550862d05c6 0x1db441a886d01da 0x2b60568001045e)))) (q (q (q (w 0x2b43b4827f109d 0xdf423140ad8002 0xa0e2658c2c845f 0xe1e2e48273051d) (w 0x12764cd82091341 0x12ae226844f02ad 0x28cc17a84a9159d 0x139e348876689b7)) (q (w 0x30c226dc9f709b5 0xdfc40644e993ee 0x4c408887fa8a1b 0x8444554111825a) (w 0x12c35187068a8b 0x29c56383a9085e 0x154623185190262 0x18460008a350ebd))) (q (q (w 0x25b4287885f0221 0x3b430882f51166 0x43fc87f50ebe 0x174432b40ad815a) (w 0x184601085508223 0x1a0625988ef0262 0xeb41d985770735 0x4c43088462875b)) (q (w 0x2fb444982548c23 0x1a4638689f28d1b 0x103c4ae82af0d25 0x173c31046959506) (w 0x1ab601384628d47 0x1ae632c83550159 0x1b2e4eb8aa70cbd 0x225a367c1c70d51)))))) (q (q (q (q (q (w 0x112c1f046d1853e 0x1bd62c688ec8dd3 0x271232dc65b0abd 0x16ac3ea470788fa) (w 0x28fc2758c7e8e1b 0x112c17e8c710c5e 0x188c32d8c708f0b 0x1aec36a82348cb7)) (q (w 0x1e145238bd105c6 0xe5422582fd0c5e 0x8fc3f646bb8a6a 0x15c0a746d5829a) (w 0x11f41cf8c6e8f0b 0x224c5dd8098907f 0x56c06d485f8b1a 0x8fc12b411b8236))) (q (q (w 0x56e2c6889310be 0x28aa455c1950451 0x203245ac4c9099e 0x22d40c448d1804e) (w 0x1b240c548b582c2 0x23b60ff823691c3 0x6e457248ff8636 0x254e0cb8aa89257)) (q (w 0x30a4abc325030d 0x131c3c3404d809a 0x258e2ee8a8892bb 0x25e626685dd0cad) (w 0x260600a800d1531 0x62367c1b90d9d 0x1894348499381ee 0x28fa348c63d0c7e)))) (q (q (q (w 0x13a444c49d981fe 0xd5c1ac84eb053e 0x12ec31a8a1d0cbe 0x2052275ca3b0952) (w 0x142c2758357053e 0x13ae31a865f0d72 0x22ac4f848159082 0x226640383591166)) (q (w 0x4b240ac81510fd 0xc0a455c1bf01d2 0x234417a49db85d2 0x48404c49dd81ea) (w 0xb9417a4121807e 0x952501c0e513d3 0x172c60e4a3580ae 0x298e2e98c1a948f))) (q (q (w 0x223a212c5410849 0x19c456d488f83d6 0x29c602d8c5c94cf 0xe7a344c6730d11) (w 0xc4461743b98772 0xfce00883f294fb 0x304a541c007188d 0x2f7c4af4a8f886e)) (q (w 0x2a660038bb692bf 0x1a3241fc481107d 0x1074215468d97be 0x1a4631a86908857) (w 0x100e20184050cad 0x178a06bc63b01ad 0x3cc14544058af2 0x13a615c84e88517))))) (q (q (q (q (w 0x254a146c2130519 0x178e1ac83570152 0x29a24a9c0f90e59 0x275a534c0dd08fa) (w 0x23fe173864111fe 0x65455986270605 0x2b1e53c83cc954f 0x1caa567c47b04e1)) (q (w 0x167c47f85ed0db2 0x275c4b7865f054a 0x15cc411472b85ce 0x11f448948ff8aee) (w 0x242402b895e95b7 0x308241fc83f0486 0x196c35d49098ba2 0x174c04a465b872a))) (q (q (w 0x14c1c48c108d77 0xe41b64add8b0e 0x15c510814c8073 0xcec44987ed0132) (w 0x2e5a570c311067a 0x17542094ae583b6 0x11442344413886a 0x2d244f34451891a)) (q (w 0x190414a86e695e7 0x2d04172879e852b 0x85417a897f174a 0x2bca57ac2110432) (w 0x1c0c2184af3820e 0x255c48a44318d4e 0x16c4380470380d2 0x2f4444b49158b72)))) (q (q (q (w 0xff42468aee92af 0x1282577c97f1476 0xc9a57cc4790392 0x179c32f45a58b4a) (w 0x2c762718b1c961b 0xc0c119823113dd 0xddc0bf4b238602 0x1d62594c9291052)) (q (w 0xbec10a858d16fa 0x1dcc5c187630876 0x2e144134b49976a 0x250633b894096f7) (w 0x8542c68b7d0f31 0x2e0c3de843b05f6 0x1cfa5c2c7cd01e2 0x1dd25dbc00f000e))) (q (q (w 0x2b825ddc76509d6 0x20a43a984810b1a 0x20540788b8315f6 0x2b844da873a95c3) (w 0x2b8457d887495c3 0x742570cbbb0d72 0x2acc233c2bd08ce 0xd5c1ac829f0152)) (q (w 0x18d44948bc38cbe 0x240c2c68b289797 0x292403480650f66 0xcf404c844100ae) (w 0x78c3a988150676 0x322c41440658622 0x1942b9857910f6 0x2f2c3ca8357056e))))))) (q (q (q (q (q (q (w 0x2b845dd86b90a16 0x1d4e14f85e280cb 0x1fa432081d30cbd 0x1941a783571796) (w 0x19657086b90a16 0x19441c84eb10e9 0x74e5a486b880cb 0xd6417986271565)) (q (w 0x1d64570c2150dde 0x74c3ab84d1144e 0x1d943b787730cee 0x74e03286b90a16) (w 0x854313895710f1 0xbd40e181b71916 0xd5c1ac8b7b05f6 0x21824abc34f01e2))) (q (q (w 0x209c138865b0e0e 0x196e2b985590d72 0x25d43488b0d1595 0x46406e88610896) (w 0x17449b814f01fe 0xd3c285865b0902 0x1ae43c981e30622 0x74403f82bc8cb7)) (q (w 0x85450c86c70dc6 0x2ddc05482110432 0xddc0e8c35706b2 0x280c6458b93104e) (w 0x142c4ab865b10f2 0x1ae403281d30c8e 0x196e37c8618857b 0x198c2f28a5d0c39)))) (q (q (q (w 0x24fc29884c709ba 0xd5c1ac82b70366 0x1b1e21d84810cee 0x1e82371c0f105f5) (w 0x1aee33b87830d76 0x1b1c32f829f1891 0x85431381c3036e 0xd645018b830432)) (q (w 0x3c437182f506ae 0x195c04a895c8df3 0x7421c3c979070e 0x15e41bb83c30a16) (w 0xbcc2f1896c83a3 0xd3c28582150572 0x1b1c35d470786ae 0xaf437c81d10e0e))) (q (q (w 0xaf60e980650d72 0xa7c6438209112d 0x189c0e181b70cbe 0x1b8c17a835706b2) (w 0xaf4104c83901e2 0x1a44534885c8d77 0x65c0ca8ab312ea 0x289c3d686ef06b2)) (q (w 0x1aec3c781e309a2 0x20e443986770622 0x142c03281d3057a 0x142c09a40658d72) (w 0x4d635c875b0eca 0x65e2a483fd08b9 0x74e57d8b850f9d 0xaf63e787bf09d5))))) (q (q (q (q (w 0xaf44a081d10f79 0x1ae43e681d30ef6 0xd5a09ac065026a 0xd3c50e865f0ea6) (w 0xa7c23341d18c6a 0x74e054865f1566 0x4d20e8c50b03a1 0x2a9c37742bd94ea)) (q (w 0x142c233c34f06b2 0x13ae15e81350d72 0x2a9c3138a171551 0xd5c1ac80a903a6) (w 0x1ae428584eb069e 0x82409ac2bd026a 0x289c23387ac83a7 0x74443a867709a2))) (q (q (w 0x1f2443981d30f1e 0x1ae42858065026a 0x4d6494885080cb 0x5e457a41d190ae) (w 0x215c1ac8b8b1476 0x321a0bcc851105a 0xd5c1ac80f50572 0x74e428882d042a)) (q (w 0x1cec42980dd107d 0x189c3208cc305ea 0xa7414f865f0cc6 0x70c0db89e1112e) (w 0x5cc1ab83590366 0x70e188882d10aa 0x15e45be843b1039 0x22643e142098ae2)))) (q (q (q (w 0x1e9c42a82090386 0x5e4428882d03a6 0x5e603287690d72 0x142c5e1806503a1) (w 0x215c31a81790d72 0x142c57041c380ca 0x5e4428882d0d72 0x25a451341d180ca)) (q (w 0x142c0e887a710aa 0x1e2435c81c309a2 0x22f2032c06502f2 0x84c17d4179978e) (w 0x5e40e8c0f30387 0x826318806483a7 0x44c36a42bd9776 0x10c449891704ba))) (q (q (w 0x17437a8ae51266 0xc442c4848115ba 0xaec15c81aa8087 0x18d457d835706b2) (w 0x18d455786b90a16 0x218c06e8ada8357 0x65455989750d22 0x21142858aa90bc6)) (q (w 0x27744b8419586b2 0xae40ca8c8701e2 0xc441ab83590576 0x6ac42282bd0d72) (w 0x65444c87ce832b 0x2f0a0cac1ab108a 0x1ae4285863515f6 0x2d143e741ab832a)))))) (q (q (q (q (q (w 0xb3c02e804311e2 0xc4465187948087 0x22644b887cf01e2 0x89408e8371108a) (w 0x6ac3d980430b12 0xaf403286b9032a 0x10dc3964043902a 0x6ae21b8798832b)) (q (w 0x1c42021c2090085 0xdfc26185371662 0x26dc0a8871b1596 0x122c0768661175e) (w 0xe1a275c16508cf 0x174c16786571852 0x13ac51143878cee 0x134404a86911502))) (q (q (w 0xe1c3d687790f46 0x3b4323850b0cee 0x1c1bc8a6489d7 0x10dc0ae81610032) (w 0x1c03788e086f3 0x1cc2338a2a8bc7 0x6400786c90316 0xde4193826b0bc6)) (q (w 0x3b442086910c8e 0x1e4c21b84d10a16 0x119e33b8a2686f3 0x119a2f1cabb0da1) (w 0x178c330446789a2 0x13b433045e38cbe 0x175c1bc44ed8d22 0x18c426188730916)))) (q (q (q (w 0x9c40683f90e22 0x26844cd89eb12e2 0x142c4e480ed070e 0x13aa1bcc6470d72) (w 0xae434c43878c62 0x13b224ec7b1093a 0x12741c382b901da 0xd5c1ac80a90372)) (q (w 0x142c1bc89c9069e 0x25ba1bcc6470d72 0x2d8a132c2ed04ca 0x119c4d0879b042a) (w 0xbb61e487e70efa 0xde635c83791392 0x21121c3cae90a99 0x268224ecaaf0c6a))) (q (q (w 0x2944ff44c391a2 0x130c59c892b06be 0x266c4b882e3004e 0xde424e80ed1342) (w 0xae434885e2814b 0x6fc0dc80a501da 0x142c1ab83590152 0x2961bc849d0d72)) (q (w 0x194a0dfc4dd0bbd 0x16e432943798b66 0x13ae2d38b068987 0x2b0a276c4bb0985) (w 0x224c53d45e38396 0x106459288308d77 0x1b4641888e28d8f 0x1b5658d8c030f8d))))) (q (q (q (q (w 0x1b1a37acafd1151 0x139c53646c78836 0x9c2d584db0f56 0x26844b8864d0416) (w 0x12ec25e87e10f1a 0xbd4519862705c2 0x1d2c41a80ed024a 0x12bc11744db9806)) (q (w 0x1e54267886c845f 0x1be6226845e89cf 0x1f3a383c3951051 0x22cc3e7474b9636) (w 0x1e8e3358a268ea7 0x20c63da82151341 0x13a62768afd09d1 0x17cc49e483f86ae))) (q (q (w 0x23862678ad891a3 0x13b44fb82b916dd 0x12843dd492b95fa 0x1df42f988e111b2) (w 0x28e23ddc4f90cd2 0x1eec15a81a9115a 0x6cc3f3867116b6 0x1f7c13f87e106b2)) (q (w 0xa0436147bb86aa 0x12ac249845e8d87 0x1afc571831d02ae 0xa740e386cf072e) (w 0xd641ab8101024e 0xb9c181830115da 0x7fc1ed86c288bf 0x2bf432681010542)))) (q (q (q (w 0xc7418d845f06ae 0xb9c181830115da 0xa74409445f8c76 0x177c183841909de) (w 0x2a22183c10715e6 0x1b240d488e117ca 0x17cc2fd87390692 0xd543dd8b5b08be)) (q (w 0x13ba22fc67109f2 0xd0c46844ab833a 0x13e4232861516b6 0xd640d988e108be) (w 0x117e338846509f2 0x1f2a2efcb1b0f89 0x128c0a846bf959a 0xe5459284dd0a5a))) (q (q (w 0x2b343de41518896 0xd640d986bf02a2 0x54609284870bbe 0x117c35fcb1b0ef5) (w 0x1b0e0768b8288bf 0x71c18387bd0f92 0xd641ab8afd0372 0xe7c2ef815116ba)) (q (w 0x142c052867108be 0xc1e58d87cc82a3 0x104c53b84f51511 0x128c1b8879915aa) (w 0x3b4550897109d2 0x6e415b8b1b0f7e 0x19c41ac83570366 0xc1c0a886bf0876))))))))) (q (q (q (q (q (q (q (q (w 0x9c34141518daa 0x10ec27c8b90860f 0xcfc3ef44138ce2 0x13a64cd845f85c2) (w 0x19340138547162d 0xb8c17289a112e2 0x2a8425d899b0c4e 0xd22367c0ed074a)) (q (w 0x170443946d58346 0x21aa2e2c5c513fa 0x2be23ddcb690b82 0x22cc3e6481389fe) (w 0xb7c17087b6915b 0x1f34566886091a3 0xf2413f87e0926f 0x24fe5678474927b))) (q (q (w 0x255e23c83bd04e1 0x262a49fc93f08f1 0x1324622495d887e 0x1b2442188e11112) (w 0x13e4338878f0e9a 0x23623a6cb5b0bf6 0x6cc44484a3124e 0x2bac09089c906b2)) (q (w 0xcfc5ad85fb09f2 0x13e459e893f0ce2 0x4864e4815109b6 0x24ac4d0830712e1) (w 0xb8c17281b9038e 0x3b44cd835706b2 0x191c31985410242 0x1f3c31887c88243)))) (q (q (q (w 0x22261e487e8860f 0x222431888ab0e99 0x19c45758307067e 0x13e459e893f01fe) (w 0x4bc10c81828e9b 0x4be076899b1342 0x26404d88070e9a 0x17ec0d680ff007e)) (q (w 0x13e459e8b5b127e 0x289c3d541838242 0x27ac25189a1042a 0x18c4433866b01da) (w 0x9fc0c1812110da 0x1d3619f893c8307 0x6b404c809b025d 0x4be49f80ff007e))) (q (q (w 0x266c316841f117d 0x107c48d812e883f 0x21cc27c8bad056a 0x60c090887f0c62) (w 0x4860c1827f10d6 0xd5a097c9c902a1 0x4842ef4151853a 0xd041a1885e8307)) (q (w 0x26ec46888bf0416 0xc54076899b1342 0x4bc1838355024a 0x24dc0c18acd0e72) (w 0x484274812f8242 0x1d3c1ca87408307 0x242c26e8843164a 0xe7c0d9852d16ba))))) (q (q (q (q (w 0xd6433884a3090e 0x136c51986cf0c66 0x4bc09081250c8e 0x2222090c18301da) (w 0x486090812f067e 0x18c419f83c90fc5 0xbb2090c12f0242 0xcfc2a086330e76)) (q (w 0x4861e4812f0242 0x486090874d025d 0x4bc19f83c90fcd 0x6e441f41218242) (w 0x294090884906b2 0x1fcc44a818a825f 0x6cc3e887eb0b9e 0xb7c17082b70f6a))) (q (q (w 0xd5c09783590946 0x1d543198aa11336 0x29444189c90f2e 0x29409088810242) (w 0x16345be8830825f 0x21dc361882b0876 0x4bc13f886f0c62 0x48444080a50242)) (q (w 0x88c01d40a5814a 0x17043d8404f809e 0x622090c5d71446 0x1842097c18d0166) (w 0xb3438141838962 0x15a20c6c0990d92 0x1852176c5f70b06 0x116c1c3441f89ea)))) (q (q (q (w 0x15421c3c4af094a 0x140c5ab44db8266 0x140e10c8b7489d3 0x1a0a2a8c2151801) (w 0x37c0bc45d783f2 0x12d437d85df85ea 0x27dc32686530c4e 0xbd4075864d0c72)) (q (w 0x129c32746119162 0xbcc59d86270df6 0xa162dc85b1050a 0x2cfa2efc80d0bbd) (w 0x201a30ac6fb0c72 0xa14568462d81fe 0x87c12b42858c22 0x1a9612186a48c23))) (q (q (w 0x632364c0e71165 0x49c17a418d8446 0x1b3e16f830306b2 0x1302381c0a50f86) (w 0x281432684930b72 0x27dc31d80d7124e 0x1d0419f87dc8e83 0x2943d3882d0a16)) (q (w 0x1d04142884e8e83 0x215c3d3882d0e06 0xae41ab4285814a 0x177c1098b3a8e07) (w 0x1d060e38bd68bbf 0x1ca620e87290bdd 0x1d361ca85770ac5 0x1d560f68c4f0001)))))) (q (q (q (q (q (w 0x225a3f9c19d100d 0x64c1ab829b0502 0xa0631d864d0636 0x20c65d289f70f59) (w 0x32fa41fc2411881 0xe1c4ac4895807e 0x15e44de80e501e6 0x160c4c6438786ee)) (q (w 0x1a8e2c486a29157 0x295a1f9c23b07e5 0x11ae23584690216 0x197a458c5890ffd) (w 0x1fd246cc31b0546 0x239c42148e181da 0x246e27a8bac9217 0x1bea460c32b1181))) (q (q (w 0x24ae4fb8653096a 0x66e18e819b0cc1 0x2cda15ec2bd0ed1 0x230c3ab49378af2) (w 0x197c5778356927b 0x187a49fc635143a 0x2b44014959887e 0x82c10a8918815b)) (q (w 0x25a631d862e9233 0x2ce24bcc6410cbd 0x2344179498b8046 0x31c0fc897a931b) (w 0x1b9c4eb896f0cbe 0x25524dbc8d90046 0x197c2cf81fb0192 0x2364011896f063a)))) (q (q (q (w 0x54c0aa826292ab 0x54e320831d12de 0x5561b581eb0e89 0x18ba08ac11508ed) (w 0xe42131c2e10c82 0x2c2a205c0330816 0x13fc000496f8b16 0x1bea4cac471132a)) (q (w 0x13b64fb84ed15fa 0x193c31b8b411665 0x18ba4eec6530b6a 0x13042a189e1891e) (w 0x249c5d2864d07fa 0x266c4ffc63b05c2 0x161412d4a1785c2 0x280c37a4a2380ba))) (q (q (w 0x28e606f89e88deb 0x186252bc5950c5d 0x2cea52ec5810be2 0x17340064a698a06) (w 0x115c52b4a6d8b7e 0xb8432783fd0dea 0x8a417a4a779172 0xb9c0c9822993e2)) (q (w 0x2a45c788ec94f7 0xc0418d8193053a 0x18ec173835706b2 0x29f2476c83d053b) (w 0x2a8618881131772 0xc4411d8a3514f9 0x2cac0288138946b 0x2a9e1888a350e5a))))) (q (q (q (q (w 0xdaa557c04310a5 0x12cc4f14abb929a 0x1a2c2f484f093c7 0xe0c37686af0d4e) (w 0x29c081802107ea 0x27cc28a89e30752 0x4c409688ef153a 0x104a010c4b301d2)) (q (w 0x6d409643839066 0x16ac2ad41b58206 0x18e4253864a8753 0x17a6258865287eb) (w 0x2c3c16f883d0451 0x192e13f87708453 0x1f92345c9df10e1 0x1f2c06e88b9067e))) (q (q (w 0x2a8455346af8452 0x18c443888cf0f5e 0xadc42984d910f6 0x326435782290f96) (w 0x1f9445b820b05c2 0x8a43e5833f06ae 0x192a114c87d0c96 0x142c1aa86590002)) (q (w 0x3ac0e142298452 0x184611d86108387 0x197a325c0511799 0xc6c46c819b1306) (w 0x1d3c423809b107a 0xca43f2864105c2 0x8a43fe833510fa 0x187c5df895c8d5f)))) (q (q (q (w 0x1bb621f808b0b1a 0x214a419c3290fc9 0x19cc43d887d17f2 0x236611487fd0cf2) (w 0x260e17a80ed10a5 0x20dc43e86410e55 0x5541b587e503d6 0x260c3b883130e9e)) (q (w 0xb7c11487fd05b2 0x8a635787cb11b2 0x1d12357c31302a9 0x1cae460836b05ba) (w 0x65607b80f90329 0x2942168c2d106d5 0x140c37d48d988fe 0x174189825e9307))) (q (q (w 0x29460bc84ec93c7 0x3cc4b8802705f5 0x2a9e1988c4e92e3 0xc4c02e847f029d) (w 0x15c53e4acb83c2 0x8a61148878959f 0x26da4aac64112a9 0x2a9c46c49b78c82)) (q (w 0x20cc3e54ad180ba 0x2943fe8b1b0792 0x12b451947718ee2 0xbec17182191152) (w 0x16b42d98a3905ea 0x8642a244ad81ce 0x27b423186f91352 0xb844ff82f28a8b))))))) (q (q (q (q (q (q (w 0x1dc63b888528df3 0x119c3c889b510a5 0x21e411488690f5e 0x181c3f6852e9067) (w 0x131c27a891b0bf6 0x1a2e318868a9237 0x1012419c7e51066 0x21c441289ff842a)) (q (w 0x8a443485cb1282 0x21a404a85ab0ee2 0x29d43e540958452 0x20cc04a8791067e) (w 0x494021887d0cda 0x8a443488530ee2 0x203c07a409590f2 0x195a407cb79190e))) (q (q (w 0x174c3c88833952e 0x21f4336887908ce 0x49411488690086 0x214c04a87af0ee2) (w 0x21ec1448852812b 0x24fc43e4467812a 0x119e23387909283 0x277410884bf1151)) (q (w 0x22cc4f880ef01c6 0x6324eecba51682 0x21f45e0874f0682 0x1bc42981250086) (w 0x65421b88b50e5a 0x8a4434877103c6 0x21ec59787af08ce 0x294c30c418d812a)))) (q (q (q (w 0x6563388893102e 0x16fc2e6841f169d 0x65220fc22910d2 0x21c42c4841f0686) (w 0x21a4233874f031a 0x21f20c6c8790452 0x1dc4092818d155e 0x3cc0728a50831b)) (q (w 0x20f4429819585ea 0x1f94170809510f6 0x84453b441f831a 0x2e0c32680f305e6) (w 0x254a233c63b05c2 0x32d4572814f07e6 0x1dc40f18311159e 0x2094240822910d2))) (q (q (w 0x1e4447687cb08ce 0x214c0218a0110fa 0x4941148869107a 0x6343f282e10ee2) (w 0x107c3d7809510f6 0x1ebc37088788e5b 0x23b43e58311083e 0x25443d872d10e2)) (q (w 0x107e3b8818d0fca 0x1f2c20f8acf1281 0x25443d877111da 0x294204ac18d0fca) (w 0xfa43d7418d9406 0x7bc41e874f031a 0x214c4b880950ffa 0x107e3b8822910d2))))) (q (q (q (q (w 0x21a404a89230ff9 0x107c43d87710452 0x55416b87448e5b 0x1a2c3f247918626) (w 0x19ec39687af0f22 0x1ff43a7841f10f6 0x1dc41148869012a 0x8a600b827a812b)) (q (w 0x82220fc3110e65 0x1a2e39a867b814a 0x107a021c0a50085 0x1cc439c8735014a) (w 0xc2c0088007001e 0x107e39c8041007e 0x107c39c830d17bd 0x7841ac8730883f))) (q (q (w 0x6cc0088007001e 0xf401f80dd028e 0x1cb418981f48e5b 0x51c44a808f010e) (w 0xbd401e803f01ba 0x4b20a3c41f05be 0x107a081c1030376 0x2edc52c8749159a)) (q (w 0x273a0a3c011028e 0x3ac58441bb81da 0x7d616c875081d7 0xf42c682d904b1) (w 0x952396c7510082 0x82c39641f583ea 0x3b445780a50e7a 0x3c39a8489083e)))) (q (q (q (w 0x445db8147000e 0x1cb61898144828f 0x374457820b03e9 0x10401e803f028a) (w 0xc4c0a3841f03c2 0x3c0088727028e 0x1d0c2034041800e 0x1c00787610e62)) (q (w 0x2e64020841f0022 0x3c00387350ec2 0xdcc1d640418022 0x2c6c3968732828f) (w 0x21c07888e883eb 0x1cd2043c091011e 0x21c39381e903ea 0xfc00782f501ba))) (q (q (w 0x10401e8011000e 0x1e39e841f05be 0x1c20f87431131 0x3e16c8522800f) (w 0x460768215115d 0x25201ec57b0129 0x1564138403f9122 0x21e2ac858e8083)) (q (w 0xd32047c5590741 0x17dc04a40918ab2 0x9c62b3809483eb 0x2521a6c56d0129) (w 0x15ac04a43738ad2 0xeb62b780948743 0x1802123c559048d 0x160404a44078ab2)))))) (q (q (q (q (q (w 0x148e2c28094883f 0x2522b3c57f0129 0x90c04a45698b06 0x15ae2f880948487) (w 0x2522b6c5ff0129 0xe7404a456f8bf2 0x8f611e8094873b 0x2522b2c5650129)) (q (w 0x91404a42418482 0x15ee2be8094848b 0x2522beca130129 0x2a1c04a457f91aa) (w 0x160e46480948b03 0x2522c2c69d0129 0x2d7404a458f947a 0x17de44d80948be3))) (q (q (w 0x2522fccb590129 0x2db404a45ff925e 0x1a7656280948c03 0x252396c9f50129) (w 0x2d9c04a4733968e 0xaa62ac82a88e73 0x25239ec8090129 0x252c04a47439272)) (q (w 0x1d3e60c80948e93 0x25235ec6bd0129 0x2e3404a43a38746 0x1dc659e80948ea3) (w 0x2523d7ca670129 0x227404a47cb9886 0x1ff662980948fcb 0x252404c8db0129)))) (q (q (q (w 0x31bc04a48179322 0x20f65fe8094904b 0x252429c9970129 0x1b2c04a4869972a) (w 0x1a9635280948d97 0x252438c55912ad 0xbb404a4879934a 0x21ee455809485db)) (q (w 0x25243eca230129 0x2e0404a483f907e 0x25652e80949123 0xbe22acc5590dd9) (w 0x1bb625e80f113f6 0x22562c6843f16a5 0x271408c847d18ed 0x227605287349137))) (q (q (w 0x1ee2455c0e71625 0x6ac3bd40b18162 0x1c0c4c541ab8f6e 0xbcc10682f5157e) (w 0x124c48a48b585c2 0x18ec326892701ae 0x1d063a088b49193 0x194a45ac4b90ca5)) (q (w 0x1c48248d5897a 0x2236003888c91b7 0x1d1204cc0070131 0x1c3b34745800e) (w 0x1f0600387c08ecf 0x180a3f6c0070fd9 0x1c40d4603800e 0xb0e00382c29037))))) (q (q (q (q (w 0x20ea41bc007106d 0x1c421483b800e 0x2f600380bc9087 0x642423c007108d) (w 0x1c1f14191800e 0x222e003888a87c7 0xfb2474c007122d 0x1c1b643ed800e)) (q (w 0xb0600382c086db 0x224a425c0071095 0x1c2fb4893800e 0x23b6003890c8bef) (w 0x253a39ec0070e79 0x1c3444905800e 0x2436003896a8d13 0x313a3e5c0070f95))) (q (q (w 0x1c4a64917800e 0x24be0038cb69247 0x217a0adc00702b5 0x1c35d485f800e) (w 0xfa600383e88d77 0xe20aac00702a9 0x1c4854039800e 0x24e60038bd89217)) (q (w 0x1d52460c0071181 0x1c1c14755800e 0x1abe00386ae8707 0xb42395c0070e55) (w 0x1c55342d1800e 0x252e0038ad09283 0x1e4248dc0071235 0x1c55d4791800e)))) (q (q (q (w 0x9bc21b816c800f 0xb5c524416d8026 0x5540ec82c0929b 0x3cc57441d985a2) (w 0x2240b8494f8786 0x2a841a28a7d1272 0x254e08b809882e3 0x90c43e49579506)) (q (w 0x1ae44d7496b8622 0x2b043fc498b90da 0x211a4c5c86d1316 0x2646187836b05ba) (w 0x2d843c68a75109d 0x15c423499785b2 0x26464a08990934b 0x1db443589970f8e))) (q (q (w 0x168441049979316 0x98429b83770a8e 0xa3c2a2846313e6 0x1eac4a385d30946) (w 0x82c3188867042a 0x151616c8835115e 0x48a2a3cb07064d 0x3b42a241ad835a)) (q (w 0xc2c0228a928a8b 0x1f82185c243007e 0x23b43c68329140a 0x21b443585450f8e) (w 0x15164cb884f1316 0xd222d0cb7f13d9 0x6c441d82a71086 0x265e33486191872)))))))) (q (q (q (q (q (q (q (w 0xc9413a8be30ec1 0x77c5f085a908de 0x21aa13ac83b0be6 0x4fc3d543258b96) (w 0x4bc41d413f93be 0x1eea237cb6902ca 0x11be32a846f07e2 0x1f8423785d110d5)) (q (w 0x21b41928867027e 0x15143fc86b910de 0x213c078878d01ba 0x7d42b48996827f) (w 0x11be19f87c6864b 0x22dc5ce86558fc2 0x1eac3188867042a 0x1eee3fc86b910de))) (q (q (w 0x6c40b882ad0691 0x17cc57582750b52 0x132c2698b6910d6 0x1e3409f87bb0cae) (w 0x21b44c580dd01e2 0x1ae443780a50eda 0x4fe42785450ff2 0xbd416f82e10ca9)) (q (w 0x4fc3fc86b910de 0x6dc1ac413f8a8a 0x9d65648324836f 0x54a2a2c9170299) (w 0x15ac30c415384ca 0x15a433c82d90b82 0x1eee2b585a88cab 0x19a2436c5690741)))) (q (q (q (w 0xe7408a498b83ea 0x27d60c8884e932f 0x4fc3a281e506aa 0xf443c49fb8f1a) (w 0x1cf616c873c90f3 0x213a509c3131429 0x20d44f88213031a 0x1f1a0c6c7ab027e)) (q (w 0x1fe250ac18d066a 0x4fc3238a15050a 0x2bc437d42858eda 0x28ec4bf89f70b72) (w 0x20d42ef828510de 0xa163b6813f0f56 0x90c18688e7108d 0x1f84170819490df))) (q (q (w 0x15cc4d14a15909e 0x2852511c5b5042a 0x28f609f8835067e 0xe7a187c30f1295) (w 0xc4435287cb00ba 0x1f1c51e87aa9297 0xca450a4a3d831a 0x1f1c000813f106a)) (q (w 0x1eac0c68285147a 0xa1602b825e831b 0x20da3d5c9390289 0x1a263448a1583d6) (w 0x25a23c2c1eb0f09 0x8f443e496985ce 0x189c256864c90fb 0x97a256c0e705ea))))) (q (q (q (q (w 0x285c45b4315862a 0x2946052884e947b 0xa42529c4230fc1 0x234c4274a599356) (w 0x234e09f87e10f1a 0x1be252ec58d1779 0x1cc52c446788ce 0x47412b838d07ce)) (q (w 0x219c370858900a2 0x5cc52e882108ce 0x63441a82cf11a6 0x1db432685ab14a6) (w 0x4fc3f0863b14a2 0x29ec3e346f990d6 0x1db441a86f90622 0x4fc3f0863b14a2))) (q (q (w 0x18b45dc883a8df3 0x22cc4ee80dd0f1a 0x409f86f9106a 0x11bc1aa8a510eda) (w 0x29443b680010df2 0x20d444c446f86aa 0x219c23783110f8e 0x216a237ca510eda)) (q (w 0x11dc410857718da 0x1740a181370082 0x95c43c8259008a 0x29443b68001059e) (w 0x162408e837106aa 0x4de0c6846f044a 0x10dc13786eb0521 0x63402880570ec2)))) (q (q (q (w 0x1bae147818c8287 0x17c430d839318a9 0xc44375840703ea 0xb3c37c81430dc2) (w 0xd54528876d0002 0x162408e83710b9e 0x6342378225026e 0x7d45a5861a8287)) (q (w 0x1624112811d059e 0x101c14745f18b9e 0x50c00485f1067e 0x416786f91042) (w 0x8941aa8a510eda 0x4dc0c6846f0b9e 0xc4444c87c6826f 0xb3c41a813714ba))) (q (q (w 0x11bc1128a510eda 0x16f441d4137831a 0x20842bb87388287 0x50c3c645f1831a) (w 0x297418887c714ea 0x173c09b884f0be2 0xd54000846f044a 0xb3c37c8a510eda)) (q (w 0x62209bc86b031a 0x237a097c12f0f82 0x4fc31d89270946 0x27ec3f08c2305c2) (w 0x1fe40b982cb12ca 0x213a0a1c18d026e 0x50c3b688b901da 0x4fc46089f48287)))))) (q (q (q (q (q (w 0x1f840c687f90596 0x1db20a1c1370286 0xb2c4fa446f8d92 0x4fc09b87f9031a) (w 0x50c237878c827f 0xcac3fc418d8f8e 0x1fe40c68917026e 0x1fe4194813f026e)) (q (w 0x28044274137826e 0x1e3409b87e105c2 0x269401f41378286 0xb3415f8098827f) (w 0x6364c185ba8287 0x11be09b827f0159 0x2b423786b90eed 0x250c55b40018002))) (q (q (w 0x189c171801f1556 0xbd409882fb1166 0x28e445580e70382 0x22dc0c6889e803f) (w 0x2942c887dd015b 0x12d40e58ac31472 0x10742af446f894e 0x1fb4209441d8832)) (q (w 0x104e21d867112ce 0x278a253c0431059 0x1fc416c88f90aa6 0x2442098849094e) (w 0x17421d8b0107a6 0x284a209c5890902 0x12c441644a785b2 0x4dc5738631108a)))) (q (q (q (w 0x1b1c1c187f08be3 0x104c3b2882d014a 0x12721c1c8490be2 0x15dc40c83830c62) (w 0x10721c1c841083a 0xe0e1c188390ae6 0xe0c29a86311071 0x17c63188844883b)) (q (w 0x8c22386a10091 0xbd44cd8a030762 0x20642bb882d05e6 0x18ac03e8419082e) (w 0x1d9235cc3830a7a 0x1ae4315899b0826 0xe0c29a88391082 0x12c42884383905a))) (q (q (w 0x105c416841d108a 0xe0e1c181370836 0x17c4209c4b115cd 0x20e42bc83ee883b) (w 0xfbe20c8417083a 0x20b220ec39f0af9 0xddc41643ef87de 0x18c441c85790756)) (q (w 0x105e24e8419082e 0x105c42487710839 0xe941c188410ad2 0x21021f7c3ef026e) (w 0x206442483830bee 0x345e4441787de 0x2c042e0891b0ba2 0x120402e88410f5e))))) (q (q (q (q (w 0x105c3f880a50eca 0x212433683830a46 0x105e1f78819105a 0x210220ec39d0699) (w 0xd3c20b449d90de 0x105c19f8000882f 0x1d9402e85fe8afb 0x148c45b85e30416)) (q (w 0x1f641c183ef1032 0x105c09b87f10afa 0xe0c1f78819093a 0x17dc1a78848893b) (w 0xb64357457d9082 0xe0c2be45f18cf2 0x224a2bec3ef1032 0x20ea2fbc8410686))) (q (q (w 0x17dc420866b0ffa 0x105c2be83830002 0x22da2fbc3ef1032 0xd5c15b8911151a) (w 0x1d9402e85f70fb2 0x1efc2be87f10bc6 0xfbc40c8523093a 0x105e20b81370706)) (q (w 0x105a24ecb251059 0x19dc00044178c62 0x15ac4cc40018cd6 0x7a60f481368afb) (w 0x4da2f1c675026d 0x19f409b45f78cee 0x146e28d81368bff 0x4da268c4d1026d)))) (q (q (q (w 0x78c09b41e783ce 0x19b6338813683c7 0x4da266c4cd026d 0x10d409b44cf899e) (w 0x13e627c8136886b 0x4da27ac4f5026d 0x13f409b44f789ee 0x13ee27d813689fb)) (q (w 0x4da28ec51d026d 0x10f409b443b8876 0x14962928136887b 0x4da220c441026d) (w 0x148409b45278a4e 0x120624081368a43 0x4da23dc47b026d 0x147c09b447d88fa))) (q (q (w 0x7be0f781368a3f 0x4da263c4c7026d 0x13cc09b44c98992 0x7760ee813689e7) (w 0x4da0edc1db026d 0x7c409b41d783ae 0x7b60f6813683e3 0x4da299c533026d)) (q (w 0x14b409b45298a52 0x14be29781368a5b 0x135a09bc531026d 0x142c22144d78a16) (w 0x141e28585068887 0x1a1a222c50b0889 0x142c26a45318a16 0x1216285848489ab))))))) (q (q (q (q (q (w 0x120a244c50b0911 0x142c33f44838a16 0x633c80008a17 0x1d52338c5891521) (w 0xc3400346758116 0x19de0f5894c800f 0x1e1233ec47f132d 0x1634253467f8626)) (q (w 0x1a1e04486ba894f 0xfa209fc313027d 0xfbc1c343e986aa 0x66e320819a870f) (w 0x14ca010c1c10041 0x187a357c48103de 0x26440d86b98ade 0x14cc0d281f10d77))) (q (q (w 0x13e433446c78a52 0xf44200800c8dd7 0x8f420e43d187a6 0x1be627c8472883b) (w 0x195a3aac43b0c41 0x13e45754761899a 0x14b405f85288ecb 0x1dc622088368edb)) (q (w 0x20b21f7c3ef1031 0x104e20b88450826 0x105e20c841b0939 0xd3c42484f908e1) (w 0x1b441ce841308f6 0x20c040807d082e 0xfbc1ed83d907ae 0x10f40f8813680fb)))) (q (q (q (w 0x1f61c1807c8103 0x20e3ac80a50f39 0x3ec0b585a50029 0x5f60be802f0822) (w 0x1a2a1a7c43d0799 0x267c00a8017001a 0x1e244cd87568707 0xf5e5608760879b)) (q (w 0xe7a1ecc2431011 0xf6e41e82431396 0x226a1f7c4350a65 0x1f44f744138666) (w 0x106603e89f8882f 0x1a6220dc07d0f3d 0x1f437d449d80fa 0x1a2e03e86a68b4b))) (q (q (w 0x1aa2042c07d0109 0x1f41cb469980fa 0x1a9e03e8700872f 0x1a5a354c07d0e11) (w 0x1f41ef469780fa 0x130603e84c087bf 0x238a2ddc07d0b75 0x1f42cc46d180fa)) (q (w 0xbae03e82ea8b33 0x2cfa031c07d00c5 0x1f45c546fb80fa 0x1c2603e8bf08e03) (w 0x2aa23b0c07d17e5 0x1f43d2478580fa 0x1e7e03e89d08f1b 0x1bba3d2c07d163d))))) (q (q (q (w 0x1f418246ef80fa 0x27e03e809e860b 0xa323d7c07d112d 0x1f4084428d80fa) (w 0x1a4603e86908213 0x10c23dfc07d1645 0x1f4454443180fa 0x1f6603e89148f8f)) (q (w 0x2a52140c07d0501 0x1f450b47e180fa 0x13b603e84ec8fdb 0x1bd23f8c07d1255) (w 0x1f43a046f580fa 0x1fe603e88c88e83 0xa723fec07d14ed 0x1f4010429d80fa))) (w 0x203e03e880e8043 0x40cc07d129d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17249050865),(2,222653386473476),(3,140750441865376),(5,59380406493229),(6,128657491853445),(7,9445818463007228428481),(8,454910295299956761),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,2415992837),(15,69825498161177),(16,30226724546072329909936153),(20,1085473625283469366),(21,8560226109437932511365),(22,125358017388681),(28,108312969625746),(30,132506789388390),(31,8892159406476566265958),(32,13423403111),(33,8523522113),(38,62870636594534725597626501),(39,7231902881003271716997),(47,8560190076241860485272),(49,22971287808256118655918084),(50,125352848924696),(53,9445818464106941358256),(56,76472638606797828695203973),(62,79),(64,77379443782593027605930080),(65,864785696656367660),(66,222654191878160),(67,1080992018976014439),(70,1139539363417579677),(71,1144045712696524903),(72,14362927207),(74,77380144848958513351098470),(75,828762947891437715),(76,11678236816),(79,3911146642273403936813),(81,53332622319625),(82,5704785945),(85,3099282703358974140420),(86,309517049676330112221966598162),(88,100059853537308),(92,1044936279761125521),(94,1450145),(107,68723436527642),(108,121504424173632),(112,50583239335955),(117,55528692850693),(122,26642513949),(129,436879402505281556),(130,572010484829167638),(132,454888853145362448),(135,499958389288804420),(136,1153060609002799309),(138,972895730300821651),(141,824246153520513171),(142,8892375604548789969060),(143,1765480330611736622),(144,139104127500332),(145,819742003801809042),(151,990894732896059540),(153,55531041865733),(154,1026890542418133037),(155,9445732883617782431840),(156,6789226074625692434568),(158,8560081975006121369749),(159,8892199938873212739686),(160,454914145604149284),(161,11879686302),(163,98530627521422909741015048),(168,4362461223),(169,314460346208910080513337851908),(170,9445602263284059603097),(172,6752197464193988886593),(173,8892235968220457369758),(181,120409074008211),(182,119859318202531),(184,77075884013481879942668436),(187,77380661380303428462518344),(188,218256078159876),(189,9298023774103567769664),(190,71635754669155803745919117),(191,57181383196717),(193,4612122914322634711060),(198,269902968419197943424187932690),(200,6494033124650616791104),(201,549474892626935839),(202,562996687900393517),(203,31435797993682746101833796),(205,69822948196383),(208,1351735),(213,6715348961458999623708),(214,100065759912082),(218,247715023881969684),(219,4362330141),(221,50583374045209),(223,1004350551364132889),(225,3020103685),(228,100065961246871),(231,60480052568134),(232,5704622085),(233,218258762735634),(235,88521357631584),(236,9445602263284059578521),(237,88521357598816),(238,106113677910112),(241,88521223381088),(243,88521223315552),(244,106113677893728),(246,88520954880096),(247,106113677860960),(248,106113677795424),(250,140203907735654),(254,131403183644834),(257,1044936280432205960),(260,139096744271896),(267,463926291520135173),(272,1058471818326024355),(276,8634058123377506631851),(279,454916894383251476),(284,8560081979953923776648),(286,11208515686),(288,11745419366),(289,12282290278),(290,100617059360870),(291,819750800901554279),(297,77380144857966261287911589),(305,69825565704251),(306,69822948155427),(312,130857454583910),(314,77078356138431172374741088),(319,6510092313),(320,562985691509047312),(321,9335038892430503157900),(322,8560118009300698472593),(324,8389304349),(325,216059739389973),(326,29318849409574664082276370),(330,972895725535322167),(334,563006032876888119),(340,633902075796053851399440171111),(350,83571407069208),(352,106114751766686),(353,132503030833310),(354,995351048690933780),(360,9445602263284059578528),(372,216057726263300),(373,3911101602428839280644),(374,140203907137638),(375,549493036313698323),(386,37782510936673213630234669),(387,100063880446006),(389,72844569857856028568395796),(391,968384433756758169),(394,70124781907124696812552328),(402,9445881516151260315750),(421,27202085455049552476389380),(422,127556637737062),(423,65289410742128094764662880),(424,572010485164548127),(438,108312768168068),(439,109412279795844),(441,130857454321766),(444,68726255485005),(448,25390246441303525124358148),(449,9335106463470297022591),(451,454916894383218724),(453,125358017413317),(454,112163609419908),(455,125357748953220),(456,125358017388676),(459,224853215133712),(460,179227241021511),(461,179227241136199),(462,118210990497894),(463,14362935495),(464,1071984267951915110),(465,130856246362214),(468,130300651741276),(470,130855172620390),(476,1071974373085733030),(478,1049460773398061206),(481,5704810515),(484,5704736793),(486,85772107923484),(488,579426064126848921316006887557),(491,1139540461855711328),(492,130857253134438),(493,8449509606851800621158),(495,222658218901580),(496,463922444504809545),(497,112710814679172),(500,869289846576750677),(501,224852409786389),(502,120407396073604),(503,77380144776890474221011040),(505,6789226072975619637384),(506,68726725288027),(507,53332622811168),(513,140754468610253),(514,486444290798067748),(515,100067035111527),(517,15302434957),(521,76774833294327874447663257),(522,1992455546986249207812),(523,16624427273292065200537604),(524,3800475185030400983044),(525,2535571103424877847793002120101892),(526,1044953324540158054),(527,132506789159014),(528,999917878961954969),(529,1351739),(530,130307496837164),(533,274854729019146898384798203934),(535,1513254010118275088),(536,3542139695506580029456),(538,132505178579040),(539,102815948365981),(541,132505178546272),(542,114912455172192),(544,132505178087520),(545,1004422578033639521),(546,941364485729419361),(547,216056316706820),(548,1139532766213791901),(552,51133398310982),(554,14942268070955837972498),(556,3837377677628765667349),(559,1148535565005275187),(560,8523620443),(563,37782658537648501119475740),(565,252568180981081323446043262992),(567,581888038126863728182108192793),(569,8191327264457341984921),(573,119311441666144),(574,119311441272928),(576,119310501748832),(577,119311374549089),(578,119311374155873),(580,119310434631777),(590,217706389553168),(595,1085478024068251801),(597,12913288357932669026327),(598,563005483993243673),(608,32040076413534074370097180),(609,68725651382317),(611,139103053766752),(612,121510732996704),(614,139103053652064),(615,121509793472608),(616,139103053258848),(618,1135028616763637857),(619,138553297436769),(620,68725986992187),(621,250093207781356213307932090388),(623,32040113316027771239383056),(624,69827176439899),(627,9298154421375527026716),(628,1148538865956675741),(629,131403183644839),(630,217711691604013),(631,12913288357932669026334),(632,12913288357382577635358),(633,122610245099616),(634,140202699612256),(635,122610244640864),(636,140202699579488),(637,122609976205408),(638,140202699120736),(641,218259836411922),(642,1144036915530088606),(643,1144036915529629793),(644,1144046262788374702),(645,1157564759124344929),(646,1787984583108108339),(653,122610379333728),(654,122610379268192),(655,122610110439520),(656,121510599204960),(657,15638012006),(658,141301808504928),(659,119311038685280),(660,9445732885817342951520),(661,4095654622005155168302),(662,9445732885817342558304),(663,9445732885816805687392),(664,1157563658807017569),(665,9445723876418527690848),(674,65289115531160426537730184),(675,1053945128685985946),(680,486445391383437357),(684,77380624486803734560645223),(685,69827377856604),(690,131404995551334),(691,15638241382),(692,16175145062),(693,132507192090726),(694,140203772993638),(695,132507191599206),(698,463926292661215268),(701,1031442525658071142),(702,77380587593334282597826662),(703,127556637876326),(704,77380661380295731948421222),(705,1062975419295572070),(706,16174669926),(711,77077913394053206253109350),(715,15906611325),(716,2474723869777703116789720767758354),(717,549500184615862322),(720,9445872506193091788820),(722,217710416576588),(733,4021867644610805334060),(734,8707655931444088512657),(738,139104127500388),(747,3689546994568474542084),(751,26642587673),(753,141304358510688),(756,68726725288021),(757,8412580045369557647398),(758,1648378493627318318),(759,1648386740300103726),(760,1139543209829425305),(763,141304224686176),(764,1153061708513927270),(767,141303418986592),(768,1085496718383169638),(769,122607426191521),(776,8560320675683251912867),(778,14610384314612012662860),(790,1237047),(805,8560320675682781962373),(810,1139543212648046694),(813,5192893616968946621027036181577766),(822,141304358903904),(824,132506520682669),(826,139648782508177),(827,936854835633987724),(829,139096744435777),(830,968384431072108646),(831,972883632652976273),(832,3579051173862111911956),(833,3689546993468761587716),(834,1044950024864448657),(835,8892267502762154139788),(836,1148550409084141721),(837,213858098855952),(838,8892159406475895406728),(839,562997787881611284),(840,4686026990258655297556),(841,71335257271255916770336908),(842,5192893616969020610720845159334061),(843,220459195646028),(844,215507366297616),(845,224852409729028),(846,1085496717242605670),(849,9445818459157528182957),(850,1148550409419677798),(851,224307486343244),(852,216061149134924),(853,14647120165776485146642),(854,414377897445457925),(855,77379369959587935748825184),(856,77380144830940814427586705),(857,25388696716618210033680388),(858,69827176407131),(860,77380144830929269756911718),(861,633898146454972587193329123430),(862,8449437544858575323238),(863,819740899792879641),(865,55531042054169),(866,3984965149814021595204),(867,5192893615759578259755803716927584),(868,3691225113),(869,8559861274430962884663),(870,3252517),(871,4362526745),(872,3911115109377417396240),(873,3252519),(874,864793395251757217),(876,3350823),(878,837758600931737658),(880,1085493416627118216),(881,5704548381),(883,3959873558),(884,463922444504834121),(885,1153061708313059424),(886,563009332753760285),(887,3542067620869038112792),(889,3252551),(890,4612163446722233909252),(891,563017030879158357),(892,77076990962255236231798880),(893,1783494180103602273),(894,549471593823551514),(895,3219805),(896,68726255026205),(897,4362461229),(899,9298059801251721961543),(900,32040260867454665727688722),(901,900808995714924616),(902,130299040931876),(903,774708206148550700),(906,1144003375592931454),(909,46734747738132),(910,1026909785281298532),(912,16107651092),(915,729668911339962396),(916,4649079464410648657936),(917,9445818439364909662365),(918,1071984269093052518),(919,963859390498111574),(920,864780198695960640),(921,127556637212727),(922,89070240825428),(923,819744202422255670),(924,1085493417700860006),(925,102261359853597),(926,1148550409621086310),(927,729666712316706840),(928,35738087694361),(929,1031415585207107686),(930,12953542800),(931,1134996176338190460),(932,102815948365926),(933,1135007169977688089),(934,463924643527991334),(935,1085496715363328102),(936,100615582826598),(937,138550679928852),(938,77380144848956864083656800),(944,1783494180103561313),(946,9445881516151193395296),(947,12550856848),(950,9445732885817342435424),(952,1148550410157957216),(960,65893984305373307922112576),(962,29015916919841163728584720),(963,1053962173263609884),(966,69825498456123),(968,140750441898137),(975,1842025578270933025),(977,1148557009375428781),(978,4686026979260921790480),(981,55617007876359857164681352),(983,220701673461628944),(989,1085497268340342886),(991,3800277004653141557252),(992,102815142985872),(995,3911115109376611991556),(997,8892159406475358306406),(1002,59380540940324),(1004,1837537374759501869),(1005,463042169349179571497212215443),(1008,3911115112128210075664),(1010,9445818464107209531494),(1014,37782658537638053342838809),(1016,14610384315711524388909),(1017,6375792671),(1020,224308761157677),(1022,37783433359450239427428356),(1026,128657491853396),(1027,450582),(1028,130857252995174),(1029,7674638256168252833925),(1030,26642636804),(1031,2398283919906394349597),(1032,102816619536547),(1033,77077138554231571273400472),(1034,1135039056016220225),(1035,8449433028613221974118),(1036,30529029805966681960906773),(1037,132504104607902),(1042,132504440201318),(1047,828762947555868816),(1048,125355869315179),(1049,1153060608666148893),(1051,17114341520),(1053,17114292368),(1054,125907370434662),(1055,140202095272038),(1057,17114259600),(1059,12953510032),(1061,9445602261634725028000),(1065,1085496718383431782),(1071,8892235968219853389982),(1076,8892154899027104694374),(1078,1085498365368909926),(1079,1085478024068391014),(1080,1049460773397643367),(1085,140203907276902),(1086,7416419870133569396838),(1090,51682885427222),(1091,53332152868895),(1092,1135009369000943641),(1093,129203489095812),(1094,6420241650806150021252),(1095,869278850789572753),(1096,140203907399782),(1097,16174686366),(1098,1085478024404041873),(1100,5235023927),(1102,729663412841750553),(1103,8389492795),(1104,1450049),(1105,122060556427423),(1106,15905824890),(1107,9445602261634255102097),(1110,16107618324),(1111,3691282452),(1112,128108474138688),(1113,450580),(1114,68726725287965),(1115,483364),(1116,483348),(1117,828757450333233285),(1118,218255339962372),(1119,140201154904115),(1121,6510092317),(1122,8892375579807764914321),(1123,108311895253074),(1125,77380661380311125580972207),(1126,9408979020804519690448),(1127,6778404909),(1128,12483739699),(1130,68726725189661),(1131,572010485164728352),(1132,64987179224166896868991112),(1133,12953460894),(1134,128106527227976),(1136,105557411438613),(1138,9445818464106941382849),(1139,1085478023464272017),(1140,70125667436400930001584260),(1141,56631627382820),(1142,140750441865373),(1143,436895897662758932),(1144,8449514106052710547592),(1145,70126110225834137408020616),(1146,11878793260),(1147,27204003916433218269806615),(1149,7969898764533436194964),(1150,47834460618772),(1151,125357748199527),(1152,12953460820),(1153,70126110081705203691749508),(1154,97318457319579),(1155,5192893615759615162255549444726960),(1156,9335137999113988522038),(1157,9408924955615335735462),(1158,1153027620029792413),(1159,32946327961800136819097604),(1160,450598),(1161,7969961814929762885780),(1163,106114550341785),(1164,8560117987306237329445),(1166,101167352012950),(1167,8412580045369423429668),(1168,1153027619828400287),(1169,12953510065),(1170,68725986992148),(1171,8389361723),(1172,69827377799213),(1174,14610226646838981910546),(1175,8449581673792694313113),(1176,9445872508951737270445),(1177,8560320675683251806344),(1178,106115154206864),(1179,59380406493220),(1180,95668317429913),(1181,8892375579808369000584),(1182,702645111263600664),(1183,69827377807425),(1184,106115154321561),(1185,69827176439895),(1186,9297717512834285543444),(1187,1139543211641413805),(1188,50583239426073),(1189,77077913294947074067079270),(1192,15638011988),(1193,824254399589310608),(1194,4685738734590984757269),(1195,55617339994316576826458245),(1196,77380144857964063338397841),(1197,1044936280432304264),(1198,9445818463005349118097),(1199,842274297670320272),(1200,8389361715),(1201,76473302901278405414985782),(1204,563003834994483255),(1205,905324141422518374),(1206,8523595827),(1207,1062975419631042693),(1208,696325),(1209,468414498119122961),(1210,51682885672982),(1211,499958389490360388),(1212,8523726907),(1213,33549388792942766262992900),(1214,3959717908),(1215,8523849836),(1216,1053962173263970376),(1218,486445941273698340),(1219,68725986533401),(1220,866596112242180292797012377630),(1221,1153061708514443366),(1222,12483739684),(1223,15053110669932885622814),(1224,1153054008711504025),(1225,8855166824842150453380),(1226,8080646800015084748953),(1229,5704663065),(1230,15368945748),(1231,1053962173263904832),(1232,5704548377),(1233,563009334029361188),(1234,106115154256009),(1235,968375087236694169),(1236,6174711827),(1237,128655344099495),(1238,1085480221749313693),(1239,141304223744096),(1240,9445818463007429755073),(1241,46732599918617),(1242,5704736797),(1243,38385571736290644273176597),(1244,454914145604149268),(1245,454911396825079828),(1246,3837377677627759034388),(1247,3726679198787327729684),(1248,454916894383218717),(1249,9372085521654668328988),(1250,972895730301067417),(1251,50583374045252),(1252,4362313753),(1253,968375087236694163),(1254,141304224292990),(1255,50583374045204),(1257,53330676416541),(1258,11207630898),(1259,3959873574),(1260,83018967064646),(1261,216057726025732),(1263,6778478637),(1264,549493036850831410),(1265,8560194579841018003609),(1266,463926292795432998),(1267,47832447205401),(1268,163859),(1269,6174711828),(1270,50583239426068),(1272,450596),(1273,67626139820052),(1275,8389484589),(1278,1139541013557887076),(1279,486444290798067757),(1280,5704663069),(1281,696339),(1282,3959660569),(1283,3691298838),(1284,1153027619291398297),(1285,68727664812061),(1286,68725986779165),(1287,6174711837),(1288,995381289220677764),(1290,140200685871257),(1292,213857293451268),(1293,8117346601489669456017),(1294,8523849822),(1295,53332421566534),(1296,8560118013149794459784),(1297,68726389776429),(1298,38387305919409498815537198),(1299,1153060609002799277),(1300,25691666068309712209895445),(1301,8043699253277296402579),(1302,3837377677628094578708),(1303,121508920795200),(1304,864760401983127606),(1305,8389361684),(1306,9408663733091710558361),(1307,87421510385811),(1308,204819),(1309,8523849820),(1310,37782658537648500179697689),(1311,47834460635158),(1312,50583374045213),(1313,68725651447876),(1314,1139532208202743836),(1315,1085497817693896828),(1316,7674638256168789745804),(1317,131957100593356),(1318,463918596079820822),(1319,1153027619828244625),(1322,6789226074624954130568),(1323,549499085104234546),(1324,584378427566128469632441680012),(1325,8560284664479895593158),(1326,8892235968219987607705),(1327,995415928669397190),(1328,66498447125092136012382340),(1329,1085497816955330684),(1330,1062946280693801093),(1332,218259836313618),(1333,69825498636347),(1334,1085497817693896837),(1335,77380587593335931865243849),(1336,1085486270942593169),(1337,1139541012483932224),(1338,5704704029),(1340,905319193217540233),(1342,140200014717072),(1343,1135028616763637789),(1344,1153060609002922204),(1345,6789185531782209126533),(1346,77380144848956862405533818),(1348,1053962173263822902),(1349,1143997876692230165),(1351,628940037776913478527738871934),(1356,7969822193443696459909),(1357,792728653180010605),(1358,53332421550100),(1359,139650460467345),(1360,9408663722645611774099),(1361,131951865069653),(1362,89620399431826),(1366,69825498406943),(1368,28713242729567838944813060),(1369,69827175915551),(1370,38387305910397901178519568),(1372,52232909922324),(1374,141304223744064),(1375,4362330137),(1376,141304224292960),(1379,534852968530387177594783252633),(1380,141304359002208),(1381,7933005281333618090132),(1382,5838921753),(1383,140200014717065),(1385,1031434827935907973),(1387,1031438677367636101),(1391,1135035763589218428),(1397,1153061708514549982),(1398,32439284260889),(1403,131400163344478),(1405,69827377668125),(1406,8389353557),(1407,77380660763244851725328454),(1409,9335137999113988702292),(1410,1135009369202589819),(1411,128654404575399),(1412,55528692809733),(1415,6510092319),(1416,125354526933013),(1418,572010485164728400),(1420,4058752127208774099017),(1421,5704704025),(1422,572010484828921881),(1424,1787984582302801971),(1426,51682885673030),(1427,68726725304412),(1430,1044936279761002629),(1431,8389435437),(1434,4612172464368527310916),(1435,59380608049188),(1440,8389353501),(1441,8389402715),(1442,1368119),(1446,14462814860124271362078),(1448,3355762723),(1450,9445818464105330712752),(1455,9335106465118356217914),(1456,1153027619291373721),(1458,13423386765),(1461,1053962173935091798),(1464,972895725535838263),(1465,11216075287318893994000),(1467,57181383196708),(1468,237587),(1471,140754468831325),(1473,55531042054164),(1475,140754467790941),(1476,468430992672432175),(1481,131956697792617),(1483,7969817686545936883848),(1484,6510256157),(1485,121502545084448),(1486,6778445869),(1487,486444290798067732),(1488,59380608049197),(1489,68726456885293),(1490,8389484645),(1491,563009333223923732),(1492,8892389086209070366883),(1493,9335106465118087782454),(1496,9335137999664684073153),(1497,69827377766429),(1498,10200784917),(1500,6789108968389319229585),(1504,6899798442230055862412),(1506,8633945524040033935514),(1508,130307430326404),(1511,76776124651994072158019710),(1512,69827176489007),(1513,1787953793560887300),(1514,46733203898393),(1517,8560118009301302313093),(1518,1044936280230731909),(1523,65288783381671362860032133),(1524,69827377872990),(1525,118210788843670),(1526,101167352037535),(1530,436899746289295377),(1531,999917328065290387),(1532,69827377766485),(1533,8560194579841554874513),(1535,1153060608600146093),(1538,1144042962843959422),(1539,468429893161000965),(1540,9371846778646071795783),(1542,1144036915731415198),(1546,842269349196890252),(1547,999920078253678749),(1551,68726255525965),(1553,1220667),(1554,1153054008711512224),(1555,6778363924),(1557,10000048173),(1561,77380144857966264442298513),(1563,59380540940333),(1565,864791195691499647),(1566,8892235962171398496401),(1570,1053967671761666148),(1573,1053962173263577112),(1574,1153061708313092311),(1576,77380144848956864553558161),(1583,79792941346134117385961476),(1587,729669461565677652),(1588,7895936133009253769302),(1589,9297888682611179692156),(1596,7084387463660657369152),(1597,9297861644516982431772),(1600,572010484829167686),(1606,125356808290333),(1607,53332153114653),(1614,7379400247656378327068),(1616,76776124651994073097543806),(1623,8523595835),(1625,572013784035156041),(1633,4686026994657910317094),(1635,139098690715676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6520a9c07d02a5 0x1f4256419580fa 0x208603e8a3c895b 0x2262233c07d08cd) (w 0x1f40c6482d80fa 0x185603e8614831b 0x258a03ec07d0159 0x77435d40ad8b92)) (q (w 0x141a35dc5ff03e2 0x13341c14835893e 0x5940974839898e 0xa7c55987ae825f) (w 0x18d41ab83590152 0xff42c985ba9083 0x17b639285ec8b77 0xbd2420c27d1081))) (q (q (w 0x150c172862f019a 0x224c30f48458a06 0x213e27e86671093 0x199631086650c35) (w 0x29f242dc05b04b1 0x1d52142c311050a 0xab404c47558b1a 0xd64054828090cf)) (q (w 0x2012140c2e706ae 0x18722eac5d50b86 0x1104423486b8882 0x225e220813690f3) (w 0x20142fa85c10c31 0x17d621a84410132 0x186244cc43b07a5 0x19ac42a489b8b1a)))) (q (q (q (w 0xa7c36848a990ae 0x2a432f8ab30b26 0xff431a835906ae 0x18d43fa897f0c9e) (w 0x23062e88b029157 0x192464c65710ad 0x234e42b86311392 0x309c3ee80dd025d)) (q (w 0x1e9c46987890e82 0x19446485d31182 0x232642b863110a2 0x28143d187ed10ad) (w 0x1e223f6c2e105e6 0x131c2648857095a 0x1e9c42a827f0fda 0x227c1fe8598895b))) (q (q (w 0x28e44ce863b0c9e 0x21441708abf140a 0x12b62458859095a 0x1e2442b84cb1191) (w 0x21542568a051156 0x262256c48b06aa 0x18722ccc1dd03e2 0x11ec29447ed8586)) (q (w 0x219e0d188669157 0x234e14b828f0166 0x236a46fc1f50fc9 0x7c400348e38672) (w 0x26c3df48f9908e 0x156616d8558922b 0x7760ee84fb026d 0x13ee26384cd1009))))) (q (q (q (q (w 0x13d442788930be9 0x17d62b4898b0bf2 0x18ba427c1e70131 0x140c34b80cd0c86) (w 0x122c26287110e26 0x17742a4880507f2 0xb845ff86570b56 0x8543d384a310ae)) (q (w 0x3341a5831c8bbb 0x64e17081930c5e 0x5c406388070f85 0x1e2406e87690d66) (w 0x1e9c1678284818f 0x2144223820d0b12 0x42610581090d32 0x1f0c084829b0631))) (q (q (w 0x22dc01182e1105a 0x42645c80e3176a 0x42442c86410639 0xd5c1ac80a902ea) (w 0x1f740db82e11172 0x45c0a2410990aa 0xecc095835882eb 0x19c43518371084e)) (q (w 0xbd440e87410f4e 0x1bbc4aa412b85c2 0x66e170819b0f1a 0xa140dbc82d0f85) (w 0x1da40cd8859050b 0xbd445b820b0256 0x1624170881d0aee 0x82c142412b9142)))) (q (q (q (w 0x24443e1419b916e 0x44c3d54285845a 0x97439a8c67047e 0x6dc18889330c96) (w 0x22842c4876900ba 0x216214dc12b0f12 0x9fc3aa46ef8f1a 0xa6c3a087a70b9e)) (q (w 0x1772095c8a10256 0x72c28c880508de 0x18843aa84270866 0xb8417a84ad0baa) (w 0x277c3d382cf116e 0x216214dc58d0fba 0xa6c3b480650336 0x277c3d382cf0b1a))) (q (q (w 0x21620cdc7dd10a2 0x2912063c065018e 0xa6e42b87a304fe 0x1e9c14d827f08cd) (w 0xa6e095885113be 0x31c14d895510b1 0x8443d3819b103a 0xbd445b89df0046)) (q (w 0x4ac42885730a6a 0x42442a87dd05c2 0x2bac27e87ec818f 0x15dc58c41098be6) (w 0x66e22088428257 0x82214dc8930c39 0x21644648a45140a 0x1e9a237c6470bea)))))) (q (q (q (q (q (w 0x179442083d9026a 0x18ec14e87c30cbe 0x1f0a09ac46f10ae 0xa7614e84ad90f6) (w 0x11bc42b813510b2 0x1bbc41684ac826b 0x44c40b4135826a 0x4d442a446f8ea2)) (q (w 0x632063c7dd018e 0x18dc1fd82f3032a 0x193c521865312c2 0x1c5209aca0315fa) (w 0x2a3c256c0f901ee 0x1fac27687b5086e 0x1ddc17a88b9101a 0x1f22eec971014a))) (q (q (w 0xb8431d889f14ae 0x17d63da8a8f0fd6 0x115c2fa817909d9 0x1e5c0f185dd01ba) (w 0x4d425184bd0976 0x220c57e8a0312e2 0x177605287770c62 0x74e2768a0303a5)) (q (w 0x13b609a84b10bb9 0x96013802505f5 0x3dc5dc811b0131 0x82c52e40278226) (w 0x17d625881348237 0x1aa408f46ef9106 0x15a41218600823f 0x90c5f687ca8e23)))) (q (q (q (w 0x1e36120893a8e83 0x1eae2c6843b07a9 0x67415289770e51 0x28fc4f2855f12e6) (w 0xe5429a83770dd2 0x205e16b87448fdb 0x19342ca85930255 0x3c442c45938c6e)) (q (w 0x262464c2fb1083 0x29d442c491b8b0a 0x82c38088769257 0x1f44188825f0dc2) (w 0xb3c2c6805d1256 0x29442c493b8f6a 0x232249dc93b0eee 0x9f449d494d842a))) (q (q (w 0x38c384493b9106 0x18dc31c82f50a92 0x15e432686270c46 0x20ac49d8880929f) (w 0x220c4648211129e 0x2d045bc818c9277 0x1c040c6c5b30b5a 0x25343da893b129f)) (q (w 0x25344a7493b9106 0xfe43848380929f 0x152432988d501c6 0x188c31b863905ea) (w 0x1dda384c64d0c4e 0x21bc4f187d10d92 0x15e42b9882b1102 0x86416587090ae2))))) (q (q (q (q (w 0x253c464820b0422 0x200a464c94d0f6a 0x232632388c91276 0x156446ac33b0131) (w 0x1f44415833d0e22 0x2e740a088810fd6 0x1c520a0c21513be 0xb3c21b8a2b14ca)) (q (w 0x2a0425181410f6a 0x5062e083f107ce 0xb3c14785a70c31 0x277c45b87b50416) (w 0x15662e081410fd6 0x82c51389ad179d 0x24ee4ef88b70f6a 0x4f24a6c4cb1941))) (q (q (w 0x1f542b88585111a 0x21da09ec215166e 0x2c1c449813d0c62 0x305c19380f90362) (w 0x30140b58165025e 0x1ddc32b85ab0ba2 0x289c3da8859014a 0x21da09ec001129a)) (q (w 0x22363f586311276 0x4bc1b1817d0505 0x195c40185f10e56 0x4f64a6888d027a) (w 0x289c09e81111809 0x14ca09ec001129a 0xa0e21d81e30902 0x18c442c855910ed)))) (q (q (q (w 0x4f6415813d0b1a 0x1ed410a840510b1 0x16ac2e585d310ee 0x64c3f54559827a) (w 0x1894314844d0282 0x118c10c821108ba 0x18c443b8377070e 0x2164251894d09a2)) (q (w 0x156409e81730cae 0x2d8454589b88283 0x21dc1c3821511ea 0x195c25184d10c62) (w 0x15640a0880310b2 0xe3209ec001027a 0x2c8430a4141886a 0x268c2d682f316ee))) (q (q (w 0x15662ff88f88327 0x17b230acac111f1 0x18f423483990de6 0x138c4a186630c4a) (w 0x27405085168733 0xecc1fc852a813b 0xe842b883990146 0x144411685e50726)) (q (w 0x1894234855d0856 0x42c4b68301054a 0x18fc331863d110a 0x8da050c4e31286) (w 0xfe41d980490006 0x11ac3d2869f0dae 0x1444050868b010a 0x15741d0842b0ae2))))))) (q (q (q (q (q (q (w 0x11a411682a50726 0x18fc31e85e50602 0x198c4b6810b0c4a 0x2c7427188851286) (w 0x1d8c5b087828007 0xb6433c8b608093 0x1d743e987e70efa 0xe6631887fa8143)) (q (w 0xfb21d0c4c50a29 0xbc0c5423d847a 0x128c1d443b38312 0x10145c389c68753) (w 0x120447d442b86ee 0x14bc0d8850488d3 0x1d12235c3e5086a 0x10ec243452b8882))) (q (q (w 0x1f6a2aec52f0a5a 0x20ec1a0834303be 0x29d442a45ed81ee 0x6360c687088c4b) (w 0x18a615d82b90939 0x210c41d82b50da9 0x13a404c463f8cd2 0x1ec4090883f1436)) (q (w 0x21843f6842b042a 0x120423e88271726 0x195c44080a50ee6 0x1e4c06e863110e6) (w 0x1f541d6442b81e2 0x17f415882150772 0x2d404c81211496 0x14cc27e84f909ea)))) (q (q (q (w 0x63c208842b0a5a 0x374078879303c6 0x16ac44080a50ee6 0x48631888730cae) (w 0x1f9c416833f0f99 0x48644081211172 0x48425184d11545 0x22e406e81708243)) (q (w 0x1f343d8833f0fce 0xcfc3f342b1905a 0x2e744ef87cd075b 0x1e4c158863110e6) (w 0x220409082b19732 0x48605287730cf6 0x22f41dcc62906ad 0x22dc5878411841a))) (q (q (w 0x220415889ae8857 0x2943b981210cf6 0x3cc3fe889e8243 0xac631d82e105ea) (w 0x12a4317853f00f9 0x4d415880e50976 0x18ec170844b05ea 0x108203ec12110fe)) (q (w 0x1f4430847d09f2 0x21fc052877309b2 0x2054440882d0f9a 0x12f43c9407d8242) (w 0x1f3403e83ac8563 0x48440a8881105a 0x1f6090887f03a6 0x1c0410c82110319))))) (q (q (q (q (w 0x636048846e8243 0xeb60f681db0131 0x1bea03ec07d10a9 0x19342d68193108a) (w 0x64e3278579096a 0x10861218311134d 0x190432f85e50745 0x1f9c21083351102)) (q (w 0x248c09f82430652 0xe8e4be87e2827f 0x1e4a210c73b0ef9 0x1e5a274c855191e) (w 0x14fe42c84ad191e 0x13a453581730141 0x223c28588610a7e 0xcd419483090476))) (q (q (w 0xc440928255108e 0xd9c187805d06aa 0xc3c16c8a5c861f 0x1624319430f8622) (w 0x19e4423805704be 0x21a274c31105b2 0x15c285825f0c62 0xc3c1888847066a)) (q (w 0xc3e1b384e9027e 0x264c42a868f0f25 0x374017887f10c2 0x95411d8309028a) (w 0xd9c42380571492 0x11f42ff8ac10a4a 0xc3e4a08311061e 0xc441b389a504a9)))) (q (q (q (w 0x19fc4a9814886cf 0x5320a4c9170622 0x245c188830f134a 0xd9c1848367047e) (w 0xc3c4a08006861f 0x220453587e6861f 0x174240814c86cf 0x1496311856089d3)) (q (w 0x103e03c840f08d5 0xc4419889170289 0x14fe198854488d7 0x211a2a2c0350e15) (w 0x17f60f785ff112e 0x2152331c3350e29 0x213442c8cb30ab2 0x4fc18889cb066a))) (q (q (w 0x110420786768cff 0x7bc2ff884711da 0x213419a88591966 0x87410f89a7010e) (w 0x93409f83110e6a 0x21e4524440f861e 0x213465981ef108e 0x11ac19a811910b2)) (q (w 0x89c01a8031010e 0x4fc40e867f081e 0x2544187824d04a2 0x103e188853e84a3) (w 0x82c29fc97d0fcd 0x248c1014677861e 0x236c510467f8622 0xc4401a846b022e)))))) (q (q (q (q (q (w 0x1f72345c251061e 0xc3c105832912fa 0x1cd4089846b01ba 0x946128867f0d16) (w 0x1bba33fc97d0fd1 0xcd444085590cf2 0xc3c105867e8d17 0xca4345855917f2)) (q (w 0x21fc1588a3a8cff 0x14fa158c68b0cfe 0xc3c10582b10cf2 0x225424142b18652) (w 0xf8c2098a4b0ab2 0xe41b7888b07da 0xcd400382b101ee 0x53406e8035108e))) (q (q (w 0x944187831108d6 0xac611f89170476 0xac2209c0311015 0x156400c42b18612) (w 0xca438a86dd14d6 0x6229fc72f066a 0x21a00cc70b0b1a 0x104c1e384830882)) (q (w 0xc3c29f8847044e 0xccc46d825d027e 0xf1e4a082b10622 0xcd4194836710c1) (w 0x97409f80870902 0xac4188833311b6 0x15621b3c30f043e 0xd9c209c4a70906)))) (q (q (q (w 0xac420943678562 0x11ac06e86768827 0xd9c1e381130652 0x293438543678826) (w 0x236c12e813f0b16 0x3fc15883110666 0x94418780350226 0x1c742ba8018878f)) (q (w 0x944105872f078e 0xac419988db04ba 0xd42078113027e 0xd9c18881ef029e) (w 0x98c3f34019861e 0x178c1d185351102 0x87c06e813f0416 0xc3c0f7814f0652))) (q (q (w 0xccc46d825d0b1a 0x94422582b10622 0xf1e0f780068747 0x16341e383a310c1) (w 0x236c1b3801904ba 0xe8e18882b10666 0x126c42384410a65 0xcd42fe85ff0a0a)) (q (w 0x6410f83a3010e 0x974187813f03de 0xac4188833311b6 0x2644043401986ce) (w 0x974187821f027e 0xac4188833311b6 0x2174516881e810f 0x28fc0828c088747))))) (q (q (q (q (w 0xda40a780dd0746 0x4fc1058335010e 0xccc46d825d0ae2 0x103c07f82b10622) (w 0x87c128801906ce 0x4144304087861e 0x103c07f83351102 0x1634128801906ce)) (q (w 0xccc46d825d010e 0x522043c2b10622 0x198a09fc3670662 0x4fc01a872f020a) (w 0x3fc0898019010e 0x9441878367081e 0x269418882b1134e 0x18445f688928033))) (q (q (w 0x2072043c3110476 0x29f441581058086 0x4fe00c87ef00ae 0x1f5c449842304bd) (w 0x414415833f068e 0x15c409f80190fde 0x5262bb88270622 0xb6c08288431055)) (q (w 0x45c541878284a3 0xadc44982c713a6 0xc44043870b0c96 0x20aa158c0190fde) (w 0xfec19f83810086 0x1f5c01282e30196 0x277c0bf82f30faa 0x2f6a0bfc215184e)))) (q (q (q (w 0x87412b430f80a2 0x1e84187870b0476 0x208c18888a102fe 0x643f781490562) (w 0xac6032882a82ff 0x26411f813f04b9 0x512199c3111126 0xccc08b81db027e)) (q (w 0x196a0bfc31102fe 0x288c2d588290002 0x208c3d085350faa 0x1c2c11682270446) (w 0x97c101825d0416 0x15120edc05705b6 0x4fc128825f0406 0x52418881db02fe))) (q (q (w 0xbca09fc0190fde 0x1fbc09282b1117e 0x20a20bfc20b0032 0x16240bf41db8412) (w 0x22fc467417f827e 0x1e0c4da87d68413 0xc241888a83067e 0xb3c12a881d047e)) (q (w 0xc4402882090f42 0x9464aa88b88413 0x162409282090561 0x643f7813f11ba) (w 0x94445b420982fe 0x1f5c415825185c2 0x1e841678811146a 0xb6c53e42b19446)))))))) (q (q (q (q (q (q (q (w 0xac40ed4309946a 0x82438583091056 0x49409f88dd02fe 0x4fe41380190fde) (w 0x1e0a09cc2bf0271 0xbd406e80f11542 0x1fbc021882b117e 0x4fe09f881d0032)) (q (w 0x1f8a0b3c16711a9 0x37407b88b90842 0x566089815882ff 0xbd417189710d05) (w 0x22e42a087dd05f6 0xcfc0ac80dd02fe 0x5fe13e8057018a 0x25c45c182e30d05))) (q (q (w 0x21643cb86e305ea 0x5140edc0dd01ee 0xc4413e817f0cea 0x5fe02b8113018a) (w 0x1e5c43b8b990bb9 0x37407b8c2710b2 0x1ed433a81450413 0xd5c15c880e8563)) (q (w 0xb843cd877d06b2 0x37407b82f505c6 0x5fc158833f02b2 0x44c09f831100ae) (w 0x1fe4318888282ff 0x21dc011820d0d36 0x3144ef88b9116e 0x36a158c17f14fa)))) (q (q (q (w 0xac43f5816782ce 0x8240bf8a7d0226 0x76a104c17f14fa 0x14f434141db818a) (w 0x9a158c74d13ca 0xae618889a7047e 0x7e434187ed0d65 0x1e5c15c88650562)) (q (w 0x22e445b88410046 0x8240ed81670fd6 0x314089817f14fa 0x59e09f8149024a) (w 0x21320bfc00100f9 0x76e22f82f501e2 0x215a104c47d0df1 0x31c3ee8a0d02fe))) (q (q (w 0x76c19f82091732 0x10c426417f8082 0x82602b809883b7 0x643fb81db10c9) (w 0x640bf87f683b7 0x30456b42b983b6 0xb6c03e40c195a6 0x643fb831114aa)) (q (w 0x31a45dc822700a2 0x20f418882b90f16 0xc444ab42b9873e 0xae453e81da857f) (w 0xcce0b3872e8573 0x196400c87f70572 0xae61cf883d03b6 0x2b3c1b3c68d10c1))))) (q (q (q (q (w 0xc4415c823b043e 0x154c33242b983b6 0xd1404482db10be 0xc442c583bf14fa) (w 0x1742378091125e 0x225453e436983b6 0x11bc048886106d2 0xae60ed82b900ba)) (q (w 0x242c44a80910485 0x21840ed831114fa 0x2244a5886086d3 0x2aa1c0c1db14fa) (w 0x5fc61382f30aea 0x76c00c87f7024a 0x2ae15c885d103e 0x2184449825f0416))) (q (q (w 0x15c04483110036 0x15c18889028747 0x29f404488611126 0xae43d483a303b6) (w 0xe8e1c081db14fa 0xe8c1f98bdd0665 0x29f404480570702 0x643fb831106d2)) (q (w 0x15d2199c1db0cb2 0xda640f884d042a 0xda2055c2150155 0xccc43085690b1a) (w 0xc221b4c2b910ba 0x13c15f4309843a 0x1e2c09c8c6900de 0x59c0bf8acf0e5e)))) (q (q (q (w 0x196400c87f70622 0x13e0ed830903b6 0x93411180970e5d 0xda43d48309009e) (w 0xccc43085690b1a 0x1522027c1db0622 0x29740a485351536 0x217418882cf007e)) (q (w 0x13c01983710572 0x1ea40ed8acf10c2 0xfe027803906da 0xf9c204806d14b1) (w 0x4e6004839080db 0xb3409c842300d9 0xcfc04b8a7d0fbe 0x76c18887a9007e))) (q (q (w 0x218201fc04f0572 0x102412682490cca 0xae40ed81390802 0x56c4304139809e) (w 0xd1c09c838f02b7 0xae40ed83110012 0xc440ad4139809e 0x22402781390072)) (q (w 0x21720adc1db14fa 0xfc0ad82b90156 0x4e41b6801b0486 0xe41b3403f809e) (w 0xc4401f8097159e 0x1a3201cc04f03b6 0xcfc3ef88610846 0xc4401c823b159e)))))) (q (q (q (q (q (w 0xcfc0b7403983b6 0x2fdc0d4849f106a 0x11f408c802701b6 0xe2a013c3111226) (w 0x85401d879d00da 0xb843fd82f90416 0x22c4325403b8fa6 0x19d4059833f0076)) (q (w 0x5144d3882f017a 0x52c3fa80f108fe 0x6408c831100a2 0xc4408c8a830efe) (w 0x22c417403b8032 0xc4402881450076 0x104013403b8232 0x244c11f824308fe))) (q (q (w 0x6401d87311396 0xee1888119123a 0x249440089c10731 0x1fbc02089c508fa) (w 0xc444e5824301ba 0xec3fa80f70efe 0xf5201fc0190072 0x17ac2c5825f0aaa)) (q (w 0x2f408a80bf0726 0x17446c847f105e 0x272c1168243007e 0xe400c81190622) (w 0x2f452e87fe807f 0xec01a80190622 0x13e188805111b2 0x2a6412180411389)))) (q (q (q (w 0x247401f8731009e 0x6401c83110232 0x1ffc16d80c280db 0x144440184271086) (w 0x11e426e89f30cc2 0xbc02880dd0082 0x11f4259813b009e 0x3e43bf87f500da)) (q (w 0x46448e803f0e62 0x6401c803b0622 0xbe01c81190ea2 0xee02b81ed0299) (w 0xfe0d8804108e5 0xec417809909d2 0x11f44d3823f0486 0xee01c81190622))) (q (q (w 0x8fc121803f0131 0x53402e8057134e 0xfe01c81190622 0x6cc027c359005d) (w 0x2e6401d403f807e 0xc4411f89a680db 0xb843be40ab8072 0x10c3cb833f05ea)) (q (w 0x7140a2878901ba 0x2ac541804f0366 0xec017831100a2 0x2ee2027c0390232) (w 0xcfc42186dd1846 0xfb403685070e4e 0xc4448e804f0e6a 0x46423c81b10076))))) (q (q (q (q (w 0x25b417a404f8072 0x137423f802f02ce 0x374121811908f2 0xc444e5823f004e) (w 0x9e01c803f009e 0x11fc01380410ea1 0x9e01c8119007e 0xbe18c8627063d)) (q (w 0xe602e84811131 0x2ae401fc6a91699 0x1b64353404f8e36 0x5341c989d880db) (w 0x26453c81ed069e 0x13d4263852e8157 0x2f61678a5c8167 0xe2015c43f0055))) (q (q (w 0xac48140398b1a 0x1634449885f0132 0x36e27b852e8057 0x1f1a09cc1a70941) (w 0x10fc343413b8b22 0x34c08386aa82b7 0x5be291841c82cf 0x21a20bfc5d70561)) (q (w 0x15cc3d88a7d05b6 0x280c079817e834f 0xe7c41e82f31172 0x11943cd82e10f42) (w 0x1eb43d38083004e 0x8fc06082be82ff 0x374550825b0e1e 0x22dc17a87790416)))) (q (q (q (w 0x24449784811732 0x1742c5846f1266 0x1e6c17087ad02fe 0x1e7402187b50622) (w 0x1e9c041802708ca 0x1a9c1be819682ff 0x1a6c31786450c86 0x8444b58a030a6a)) (q (w 0x1740d382f30416 0x9c170844b0266 0x1a943d841978106 0x1e841cf85790fda) (w 0x9c232817f032e 0x1e9c02180830f6a 0x243a041c79d0f36 0x2cdc17182e5004a))) (q (q (w 0x2e20bfc2f316ee 0x90c04b895f0e86 0x1e9a0cbc3110ace 0x1ed20d3c79d0086) (w 0x20e04181a7067e 0x28e420a82e316a1 0x158c1528234834f 0xa7c1ab41c58abe)) (q (w 0x926336858083b7 0xd5a0edc1db0bdd 0x14ba126c5351712 0x96e33983370b32) (w 0x187a12fc5ff0ea9 0x9443cd429f8ad2 0x20c19a87b50652 0x2ac463814e8107))))))) (q (q (q (q (q (q (w 0x112c240808b00b2 0x2ae20583d480b3 0xac604188b30f31 0xae62ff81ef06d5) (w 0xafe31b86390b49 0x18bc2d285950c99 0xafc09a84570952 0x22f4041879905be)) (q (w 0xac615880e501e6 0xac615884bb0269 0x244217cc4570c5d 0xb7c15882f303f2) (w 0x64a158c0830f32 0x18b40a241938c76 0xac615887a68613 0x1e6218cc0a500c9))) (q (q (w 0x22ba18fc083105a 0x26a4223828b0d5a 0xcce2ce859a8517 0x16921a7c66d0ec9) (w 0x28ec422854313c2 0x25fc2d685b305e6 0xda616f83678c6a 0x53a1bec8f51135)) (q (w 0x1d621c0c48103de 0x29d458d877916c2 0x20c3cc87a711ea 0xc7c3ce87b10cf2) (w 0x20c15887b28107 0xcb419785068107 0xb7c26d80208563 0x860e084b301da)))) (q (q (q (w 0x2e7a09dc2110275 0xb1432b431f81da 0xcb632086ca858b 0xd2a1c5c2150a9d) (w 0xbcc06784990426 0xc741328661155a 0x33e32082df0dce 0x33c0f4890106d5)) (q (w 0x293c3ee883710b2 0x2152132c173121a 0xbdc06e812f1182 0x214410a89df0fba) (w 0xc7616f86570c62 0x216423880031099 0x195419782b10082 0x201426883a510aa))) (q (q (w 0xac618e84cb09a6 0x214415889df0fb9 0xc7426884890c62 0x9961d282650626) (w 0x994158c67910a9 0x1f0c15888ec84cb 0x1f0a132c7f504ca 0x1daa158c84d0006)) (q (w 0xe3e3bb831d8006 0x5021c8cc330889 0x75c42741418876 0x189c10982f28733) (w 0xe8e3f8864d02f2 0x15a419288db0c31 0x1f1a192c5f903ea 0xefe22e844f089a))))) (q (q (q (q (w 0x15321e3c4a508b9 0xfee29a8579042a 0xd6e353879f06b5 0x221c1af81cd00c5) (w 0xccc068846c80c7 0x83c031841508a6 0x16bc2cf87d5050e 0xfec1bd837506b6)) (q (w 0xe542af82a5143e 0x18e2bc89e50a6a 0x346236819d07c1 0x105436b8453010a) (w 0xe542af82a5038a 0xba42298332810b 0x221c04f8699088e 0x157c1528a1f010a))) (q (q (w 0x1e7c1d04085872a 0x1a5c35384df0e26 0x2140fc87d50b5e 0xdd41bb80630576) (w 0xa9450f83fb06f6 0x279429a83950abe 0x287c15283050af2 0x15e41ca89e50abe)) (q (w 0x18e1fd83750a6a 0x24a41fa8831023d 0x21613e85410b6a 0x17bc26283510da1) (w 0xd6c39187130576 0x2ba04fc6a90d2e 0xaec0e6842d0146 0x2c3c2788699013a)))) (q (q (q (w 0x34c199409d8e2e 0xe9c0e282e913b6 0x1c7c36984f10a22 0x111c2f38397093a) (w 0x1bfc2628b0f17ea 0xdec3ea820f013a 0x21404f85e700c6 0x14d41fd837706ea)) (q (w 0xddc04f85af0af2 0x2161fd8375010a 0x2760de81cd0d31 0x6f40e684610e51) (w 0x21604283dd06b2 0x27e24b84910a21 0x28e10082e90469 0x2be24a848f0a21))) (q (q (w 0x14440de879f131d 0x18dc31e84c50a32 0x27e37f809f0d52 0x2bc35485af0aa1) (w 0x15841bd80a30c5e 0x2142af83a7013e 0xfec1bb837500c6 0x309a051c5790a6a)) (q (w 0x2be0578455019a 0x18bc10082e5088d 0x27c05186d7015e 0x18c1bd837506ee) (w 0x2142af83a70ac2 0x18e2bc83fb0a6a 0xd7c58782bb0d31 0x230c3818063013a)))))) (q (q (q (q (q (w 0xbac068843080c7 0x15241d5810f0b6e 0xe5429a85790abe 0x157c152820f00c6) (w 0x27941ca85790a6a 0x23ac1ca857912e6 0x39c6134085842e 0x28e19a8880813f)) (q (w 0x28c09e8a050f2d 0xcd400c87770fd6 0x281464640a38652 0x336471836a815f) (w 0x7f413b82ab06e5 0x1fdc001880281a3 0x285406640d38f72 0x170c08440cd8626))) (q (q (w 0xb4c04141098336 0xe5457f86e8821f 0x66e4258082823f 0xd2208ec11d0105) (w 0x17242d482ad04e6 0xc1425a84c2839b 0x4da0fecb430e06 0x13443c34201875a)) (q (w 0x1334273420f95be 0xfb426a420f841e 0x80c123421787c6 0x1a1404580bb0407) (w 0x1ae30f806b088a 0x213205dc2250105 0x1dba11ac76b014a 0x541b74287814a)))) (q (q (q (w 0x1aba172c017001a 0x174c46942e98876 0x132410742d385a6 0x162c11289e285d7) (w 0xc165138082844b 0xba100c43b0401 0x20a017c9110542 0x173c04143338d62)) (q (w 0x18d45e8893e8693 0x17042e8838286a3 0xdee20f872c86b7 0xc942e085d11895) (w 0x312a1cbc1f5189a 0xe7c35243a1899a 0xc921cbc3a5072e 0xe5c3ba863b114a))) (q (q (w 0x73a1cbc33f0eba 0x54420a43a7872a 0x19a410885e50ac2 0x13e41e1854d180e) (w 0x1da41bb87ed0ed6 0x196417e83350ebe 0xeae1cb85350aee 0xeac19f81930eb9)) (q (w 0x1da410585748327 0xb5449e8069052e 0x18c04185d31086 0xeac1cb83350ebe) (w 0x1d8a0c9c1930eea 0x18c43b7819312ba 0x64e2e9884305aa 0x5fa1cbc4c70741))))) (q (q (q (q (w 0x18e2b98063042a 0xe5c1a78a410ed5 0x128c26887570ed2 0xa6e21a829a869f) (w 0x182c3aa83e10ec5 0x1da4225829b03ea 0x13f43b58c4b0ba2 0x17dc26e84f909ea)) (q (w 0x19a430286568743 0xd3e2fb834f0742 0xe8604c889310d5 0x16a457582ad09fa) (w 0xd3c1d5c5c10be6 0x17dc32b434f8bee 0x13d461b898a8787 0x174c2e080831896))) (q (q (w 0x1dbc1e185ab0ba2 0x2baa1eec5f70c62 0xf741cb88cd0a3a 0x26e21a7c5f7069e) (w 0x128c318876f176a 0x1d8c3b484d10eae 0x26e43b743dd8876 0x18843aa85890ec6)) (q (w 0xaf43af85f705b2 0x1da4251834f0eee 0x2ed41ee83970b82 0x216a1cbc4d10eae) (w 0xd4c3b18bc50a8e 0x6c4202849f0132 0x15642c286bb0a5e 0x312c2d5856905b2)))) (q (q (q (w 0x18c43b782151502 0xaf43af89470106 0x17443b4834f0eee 0x1f542fb83970cae) (w 0x18c43b782150b56 0xaf43af89470106 0xe5c32b834f0eee 0x10143b143dd8bee)) (q (w 0x8543b483dd0876 0x195c31885ab0ede 0x1d7c1cb89470106 0x17dc1a78777057a) (w 0x19ac0c943978ee6 0x3cc21580830ee6 0xb843b482f501ca 0x64e15e8777072e))) (q (q (w 0x1d7415e833f0eed 0x255417941938326 0x26c17a80ef02a6 0x44768757108e) (w 0xca43ae82e10ee6 0x64c3af83350eee 0x64e15e875e82a7 0xef423c83b71761)) (q (w 0x1b9c32f80ff0bca 0x1d6c3208659071e 0x13741cb848902a6 0x19641c78b71195e) (w 0x54c3ad8641072e 0x262428b438f8ee6 0x53406a814e876f 0x536044874481ab))))))))) (q (q (q (q (q (q (q (q (w 0x24421dec0270f71 0x19bc06643dd854a 0x9ae135808287eb 0x20a1fdc07d0ffd) (w 0x10160ca840187d2 0x1f3416f819510a9 0x102603e87ff0032 0x102404183e910a9)) (q (w 0xfa603e87ff03c2 0x1b7c379814707bd 0x167c51282670db6 0xa9447b832303fe) (w 0x19044bc8aad195e 0x11402b87450fce 0xc24403891108c2 0xb7c0f0812502e6))) (q (q (w 0x2184565882710aa 0x21fc1fa88810006 0x1ffc00c87cd07d2 0x1d143f3404580fa) (w 0x1f3418480cf00ae 0x7840b980450032 0x1f43ff83f51102 0x236a022c3e910fe)) (q (w 0x13445b081890352 0xfa443f80451582 0x11603e87ff03c2 0x1ffc00c80dd1159) (w 0xfea022c04500fa 0xe8a022c0450626 0x83406f83eb0fb2 0xb7c1798b4305ea)))) (q (q (q (w 0x51e076818281bf 0x16e406b84930981 0x18ec44f864f0b62 0x22b419487208307) (w 0x1143b9885501da 0x28143b9404587f6 0x1f9c1fd87cd0032 0x215453a80450f26)) (q (w 0x820ffc0450f26 0x24543a240218006 0x39c19488ac84cf 0x1f43ff80450f26) (w 0x18943c941ff83fe 0x1ffc00c87cd008a 0x1160ff877300fa 0x1f62dc8179057d))) (q (q (w 0x4ba0ffc41b0e11 0xb3c041412f8996 0xb361668082854b 0x20a10ec21d0105) (w 0x176404142238446 0xf7e2e98082859f 0x20a1f4c5c30105 0xa3c0414297852e)) (q (w 0x8ae13e822a851f 0x20a1f5c5db0105 0xa4c041407380e6 0xa4614880828527) (w 0x9da204c6930105 0x9f413c427784fa 0x1de13e807684f3 0x20a165c2cb0105))))) (q (q (q (q (w 0x1bc041426f84de 0x103e2e3808280df 0x20a209c27d0bc1 0x9f403c427384e6) (w 0xb5616a808280f3 0x20a134c2690105 0x19c041426d84da 0x1a6034808280cf)) (q (w 0x20a20ac8f10105 0x1b84041441d9262 0xb0e16180828843 0x20a0c8c1910105) (w 0x251c04144238b7a 0xb061608082885b 0x20a218c7810105 0x9f40b5444f9752))) (q (q (w 0x114e45d808282d7 0x20a22aca8f0105 0x298c04142218442 0x10de21b808288af) (w 0x20a22ecc3d0105 0x9f4275407180e2 0x11ae3d1808288bf 0x20a239c6710105)) (q (w 0x1a8c041448f982a 0x124e13e8a608923 0x20a1f9c3f30105 0xb4404144958e72) (w 0x125e3f2808285a3 0x20a24cc74f0105 0x160c04144a58e92 0x5f613e817c8987)))) (q (q (q (w 0x20a0a1c1430105 0x764041416d82da 0x5c60b8808283b3 0x20a262c8d30105) (w 0x17b404144db91be 0x139e2ea808289bf 0x20a056c0ad0105 0x2f404144e98d2a)) (q (w 0xae13e802a817b 0x20a068c27d01a1 0x424041427d861e 0x7360e680828213) (w 0x20a169c2d30105 0xa1c3fd4083844a 0xa1e29a811e844b 0x54006889d0e7d))) (q (q (w 0xe7464087f6861f 0x89442844eb8726 0x1f0c052875a844b 0x5c18745058f72) (w 0x9340d38560861f 0x48439286b303b6 0xb8c065880d0dea 0xbec17985b3004a)) (q (w 0x288c4f887d511d6 0x962b98ba50a6a 0xd645c480a916e5 0x203437280a986ae) (w 0x32e10c85350ae6 0x2a62b985350151 0x972090c107140d 0x29440e41a78406)))))) (q (q (q (q (q (w 0x2ac06141db8ec6 0x1dd405288568157 0x93621c84d48407 0xc0a26ac5b50dd9) (w 0x307c15f410b8216 0xb7c05843038ec2 0x29a4181453f86aa 0x1042c245459472)) (q (w 0x153e2d3828e8a8f 0x27dc0bc807d0df5 0xca43e8407d8746 0x13cc24341798fd6) (w 0x5e21d1c5330a5e 0xc2a0bcc8b31172 0x5e2185c2d9061a 0x2164052880301da))) (q (q (w 0x154658d875682f3 0x154e194877b0f22 0x131414982231421 0xfd41b58a9f10ce) (w 0xc4c4ef83df085a 0xb643be86790032 0xc8c130828e898b 0x26cc4ef834b0416)) (q (w 0x113432082e701d6 0x19044eb862f0462 0xb9c16c85350f2e 0x128c070877d15da) (w 0x1e4c26287570ef6 0x257441b42e78f1e 0x3b423183770f06 0x1d5c16c867905ce)))) (q (q (q (w 0x128c3c78793098a 0xb9c4ef83de85cf 0xb9e3c787930efa 0x1e3c17389df0859) (w 0x66a173c77d0f26 0x26cc105821505a6 0xb9c186867905c2 0x1e3c3be84c50eae)) (q (w 0x1e4c33c85530f26 0x43c942d38c62 0x1e5c344879285cf 0xb4c0f7831318f6) (w 0x1d5c19886be8697 0xb4c3ca84010696 0xcc40a385988663 0x10040d9834b0eae))) (q (q (w 0x1e540e982d30f2a 0x17fc17442d385a6 0xbe620c82f885d3 0x25c416f8a031166) (w 0xcc632484a90976 0x10c1a5c33f0f2d 0xcc43bd82d30efe 0x39407982f88663)) (q (w 0x12a425d82e105ea 0x1924198877d05f3 0x18dc01f4331826a 0x193457e819d0976) (w 0x32743748a3f0ca6 0x1dfc02183310f06 0xe43c9403f85a6 0x86c0fc83008953))))) (q (q (q (q (w 0x140c36682f501e6 0x280c32984bb057e 0x193431382f303a6 0x22402c421b8662) (w 0x9c53e83ad007e 0x86c3bd83110676 0x17a43cb889f0efa 0x2943ab83310086)) (q (w 0x13a01fc2d30efe 0x67429e853b1452 0x5241f0811f147e 0x1e5c5648783193a) (w 0x9c225803f0f2a 0x1dfc05287570ef6 0x16404c404f85a6 0x244254804e80b3))) (q (q (w 0x2943ab802708ca 0xb4c3bf80430ef6 0x14f451482f4809f 0x47c51f84e50c56) (w 0x2942258c9d07c2 0xb4c3bf80430f2e 0x9c3c18577009e 0xb4c3bf80a50eae)) (q (w 0xfc3ca82e70ef6 0x26444a8792823f 0x3741b88145022e 0x25d428789eb138e) (w 0x6f404e810d0532 0xc4435b83590366 0x9c232809100ba 0x1dec501804f023e)))) (q (q (q (w 0xb4c3bf80a50eae 0x1c9c167896e809f 0x83410881590f1e 0xbd417980dd0416) (w 0x45e02e81f705c6 0x47c08b8447009d 0x2943ab8a0312e2 0x1dfc3bd803f0f2a)) (q (w 0xa943aa403f85a6 0x1dfc416803e809f 0x13141e6403f85a6 0xb84318878f0f26) (w 0xb3412a41178efa 0x90c1888a7d159e 0x8b41768792823f 0x82c08f877b0602))) (q (q (w 0x1d5c3cb89df116e 0x45c3bf80a50632 0xfc318878f05c2 0x191418d41178efa) (w 0x1fc01782a102ae 0xbe1708301046e 0x1dfc2a885f10f25 0xf7c192407f822e)) (q (w 0x1e5c3c9811f8002 0xfc2a08b9d0632 0x1dfa03fccc700fe 0x19ec1a541578652) (w 0x55c08b807f0ef6 0x1fe08b807f0ef6 0x1d5c12b820b17a9 0x64121830d0efa))))))) (q (q (q (q (q (q (w 0xb6401f85690652 0x64208bc6bf0f26 0x31ea0a3c1470366 0x1d5c18982b900fe) (w 0x45e3c982d9022e 0x18ec41b86f70881 0xcbc30f85ab0efa 0x1e5c0fa86730b1e)) (q (w 0x1fc3ca82d9022e 0x45e01f87930ad2 0x15a412188c514f9 0x227c41d877c82af) (w 0x7d430f85ab0882 0x1e5c33682a509b6 0x1dfc02185f503a6 0xfc3c98569022e))) (q (q (w 0x23a201fc07f0f2a 0x148c02e816f0cfa 0x20e165808280ff 0x127201fc03f0f11) (w 0x16ea08bc7850bbe 0x18d432f8a1d091a 0x16ac147415992fe 0x28e40e1807c833b)) (q (w 0x86e2c689588387 0x18ec32688450605 0xb841b34237916e 0x11040fa861e8533) (w 0xa862b88573008a 0x2a7215cc1e9007d 0x39c01f42bf81e2 0x5e60bc8776859f)))) (q (q (q (w 0x119c0f184691055 0x24ba169c8c9007e 0x1194240805d031a 0xbe442c418d8076) (w 0x11941cf883d0c9e 0xb4c43b863b0076 0xb4e44187d10622 0x21640f18a01007d)) (q (w 0xc4417082d308d2 0x13b442c42d38fa2 0x64401888305cf 0x4d442c42ed8fa2) (w 0xfc0f184550946 0xbb443b88c9165e 0x220c06e82d30fd6 0xb4e5c18858826b))) (q (q (w 0x164c0e2845100d9 0x21dc0cb8149072a 0x19343f583fd05a6 0x189c31582e305c2) (w 0x220c41582f51466 0x1b609a87d10076 0x4d6036818d0fa1 0x12b442c81d307e5)) (q (w 0xfc0f18469172e 0x17409a88771192 0x1f44188806d0902 0x112036c1791106) (w 0x3c409ac03f027a 0x1b4613814990b2 0xfc4e18454831b 0x1620cbc0dd01e2))))) (q (q (q (q (w 0x20ac240805d172e 0xec1d681971376 0x200c05287770622 0x1b43e8833b0652) (w 0x22e201dc859031a 0x1b401d87eb0292 0x18c4036403b90ee 0x2e6409a403b8076)) (q (w 0xfa02cc03b10b2 0x17d442c406d9186 0xec02c8883026b 0xfa02cc82d0077) (w 0x220c01d813d14ea 0x4d60228859026a 0x5263a280570611 0xea0c6c47f00fd))) (q (q (w 0x11409e803f1256 0x1642028802827b 0x220c01d82df10b2 0x87c11c403b827a) (w 0x7bc173880280b3 0x78c01f88c910ee 0x4d409e88830076 0x303409b403b82f2)) (q (w 0xb2c1b541358a66 0x5e60f1803e827b 0x129a0cbc0f1184d 0xe1c0148829168a) (w 0x277c59787e90652 0x1142ff8001042a 0x71649488008053 0x150401d83190052)))) (q (q (q (w 0x1f3a014c0450002 0x2e642ff41e38032 0x8e426a88008473 0x1140008029007e) (w 0x8542a0803b0632 0x150418c81c48053 0x14e435a83be838b 0x16dc07988190c46)) (q (w 0xe2c4de854d0b5e 0x3ce1bb8579042a 0x15e41c585ab0cad 0x134414187ef06ee) (w 0x150418c87ff038a 0x225404c4239807e 0x15341b8833b067a 0x150418c82630142))) (q (q (w 0x15cc41240a18896 0x1d02050c1250142 0x17423280a10122 0x1ee43ff83bd0622) (w 0xf42050c5410632 0x1a741ce807f132a 0x1fe23f805d0b1a 0x71410a8b9d0141)) (q (w 0xec18c80f30fde 0x2bdc1b940a18a82 0x1fdc06984e30486 0x107c311803b00fe) (w 0x1fbc05087ff0a6a 0xc64014823901e6 0xa60cb85410076 0x123a050c43b0491)))))) (q (q (q (q (q (w 0x7f442b40d38446 0x7160b982ea81e7 0x108a0feca2f1001 0x1fd211cc83b05aa) (w 0x74c3ba424983a6 0xfbc153860284c7 0x17dc2e884cd0c3a 0x131c2668b6a8507)) (q (w 0xb562fb866885a7 0x17042d482ad0741 0xa6a173c5f709fa 0x1bac1738b6b0ba2) (w 0xb5427a84fd0bee 0xb5606387f48537 0x1fba042c3770109 0x17dc1d541db83b6))) (q (q (w 0x131c266899e85cf 0xbb631f852e85d7 0xbe62fb82e705d6 0xb4a176c5f705d9) (w 0x128c263820f1482 0x2941cb847d05da 0xb54173864705f2 0x892176c5f71076)) (q (w 0xb5419f87c3173a 0xbe62fb85cb07be 0x17dc17c84fb0cad 0x13ec29742f985ce) (w 0xb9c2fb82f903da 0x18c462242f985da 0xb4c143c577050e 0x5dc29780b3099a)))) (q (q (q (w 0xe5c240847d03da 0x262c17382f9014a 0x1f4a17cc2ed0bee 0xc0e01f834f140a) (w 0x1fbc17f80470f7d 0x1fdc2f2847b0ac2 0x4b409881070536 0x3a4181833f0a0a)) (q (w 0x1fec2b985350136 0xd3c2fb898b0c62 0x7b41cc87f5007e 0xbe4175852f0366) (w 0x17dc17382ed0116 0x1484293855c808f 0xc3c40980470bee 0x104290843505ce))) (q (q (w 0x17dc4c580470876 0x4ac40987f683db 0x1fec4cf87ef0a6a 0x10421a82e703da) (w 0x1484318898b0876 0x15720f6c5f7008e 0x149c0f685e50dd6 0x7b62fb80470a42)) (q (w 0x3112042c0851889 0x6a42508b6b074e 0x19a42f285fb0132 0x210c0f6847d02ee) (w 0x110421d85210c62 0x17dc4c58047086a 0xb0c524404785ce 0x11c28d865682ef))))) (q (q (q (q (w 0x21444841a98bee 0xdbc24089811182 0x3400a8b6b061e 0x17441ef8a73002e) (w 0x13e427a86310352 0x2242023c2e7008e 0x5c006801506de 0xb9c2fb898b09ea)) (q (w 0x1db431f40858ba2 0x13d426381a98a5a 0xb9c2fb8c4503db 0xa6e2e885cb008e) (w 0x85404285ab0faa 0x7b2042c29b07be 0x6a20f6c0470bee 0x26020d4c0470bee))) (q (q (w 0x17ec1698201050e 0xc3c023866908e2 0x5c00a836f133e 0xb9c0f68805001a) (w 0xa1e0d485f71316 0xa6e2fd82a70c39 0x2b1a13ac08504e9 0x9d2153c43b0536)) (q (w 0x2dac15389810dd2 0xa1c26e84f909fa 0xc3c402836d06de 0x267c00b800d002a) (w 0x21402382e70bee 0x4ac11a41ed83da 0x1fd43f687f68257 0x76c29a86590256)))) (q (q (q (w 0x2445388571044a 0x7d41d680990c42 0x69430184f90bca 0xfbc0d482830536) (w 0x7b42668631086a 0x11e2fb8047010a 0x121a042c2c91195 0x4ae12d853309f2)) (q (w 0x1cea0d2c771008d 0x3c6228a05065e 0xb9c32384cd041e 0x11c04285990166) (w 0x2ce1a781a50bee 0x4ac27e881b04bd 0x2142cc80b304b6 0x21602385f7034a))) (q (q (w 0x11c04285f70199 0x2ce1fa8046810b 0x128c095c0e913d5 0x131c27d8647041e) (w 0x2ce17380b3069e 0x15e42b9873d1301 0x96a0d2c5d113fa 0x2ce05980470ee2)) (q (w 0x2e820d4cb9d1211 0x2cc27a89fd034a 0x11c04285ab07be 0x8544c2404785ce) (w 0x2164fe83df0b56 0x5c00a836f1049 0x2140d485d1001a 0x2822042c3df13fa)))))))) (q (q (q (q (q (q (w 0x3a44dc40b383de 0x128c10784fb188a 0x260432386570c62 0xe5c2fb82d90eaa) (w 0x17dc16c80850166 0x1682042c08507ae 0x16bc2a541a581da 0xb643aa41a98a6e)) (q (w 0x17dc2688a8083b7 0x7b4095803e83db 0x195c05983970946 0x4ae16c85f70b82) (w 0xb7c0578b0904cd 0x4ac3e18851176a 0x195430a80b3072e 0x18c40f6803f05b2))) (q (q (w 0x208a042c0850bee 0x15cc2e281db0c62 0x4ae04285f70aee 0x10d462285791301) (w 0x17dc0ed86210c62 0x195416c80850ae2 0x441cb41db8256 0x1c2c41280391212)) (q (w 0x541b783df0af2 0x27f44608017001a 0x4ac32a81db0ba2 0xc644284085810a) (w 0x6941cb412b8ff6 0x195a0edc029042a 0x1fd403289c9148a 0x17dc268830483db)))) (q (q (q (w 0x195c2518462841f 0x76c107803f01e2 0x1fbc02383770bee 0x170409581ed0632) (w 0x83e023803b0bee 0x83c1c188390221 0x11c01d80850bee 0xec0ed812a8223)) (q (w 0x1fd404f806483b7 0x1634154420f83b6 0x2142fb83830ba2 0x44421d80470076) (w 0x17dc0278110844b 0xfc10782250b82 0x1704095865709a2 0xec04285f7044a))) (q (q (w 0x125a027c631008e 0x13c0f6856b03b6 0xec04285f70c62 0x20e41e1404f808e) (w 0x11c01d8085009e 0x4462b48620809f 0xec042835b009d 0xa43fa404f808e)) (q (w 0x76e095808580ca 0x8b412181210a09 0x1fdc5d0857306e6 0x486095835f024a) (w 0x13cc25082c71209 0x16ac0d982b70242 0x195c307860907be 0x131c023803b0c62))))) (q (q (q (q (w 0xe5a090c5f7009e 0xf7c0958121010a 0x13c26386310cae 0x216023803b0bee) (w 0x184c29784f71125 0x13c26380850cae 0x4143f740858bee 0xec0958215126e)) (q (w 0x14b43b681f2820b 0xc6436187ee8243 0x4ac08285ab03da 0xc14082c47b0076) (w 0x17dc02784c70c62 0x67c09041ed808e 0x12842fb81ed0a5a 0x49402784c709e6))) (q (q (w 0x195c30683728243 0x10ec020856f048a 0x14b429484710732 0x13c26384f30bee) (w 0x7b62d5831e833f 0x4841828105033d 0x131c02385f70c62 0x11f423a4105809e)) (q (w 0x13cc08283970232 0x131c32b4105809e 0xea08cc5f7009e 0x18c408c83df03b6) (w 0x1fba090c397008e 0x67e0958319063e 0x4ac0cf800b1039 0x15c42b986b883b7)))) (q (q (q (w 0x4d41cc8ba103e7 0x41404281db0876 0x17dc318812b0242 0x13c27b80470076) (w 0x8960cb812a841f 0xfc11289c90fe9 0x76c21d8529041e 0x131c31881190b56)) (q (w 0x11c01d85f7009e 0x13c26383050242 0x65c01f41218bee 0x10ec0f9855d0732) (w 0x2e840428121090e 0xa408281190b56 0x131c318812b0fea 0x11c01d85f7009e))) (q (q (w 0x4c07d849283b7 0x216c018822b00f2 0x127c28f80990d0e 0x15cc12181db09ee) (w 0x16ac5d0857103e6 0xa424381190876 0x4ac090808507ca 0x17dc02784c70c62)) (q (w 0x4143fa80470076 0x4c1ef81188027 0xf7c615812e8027 0x31c4e48119007e) (w 0x4ac00980650632 0x13c31880470076 0x13cc22440138bee 0x2724566803f046a)))))) (q (q (q (q (w 0xc6406381250f86 0x441ef408580ca 0x1fd409583970232 0x13c31880850f72) (w 0x4c2fb80470076 0x3ec014830481f7 0xec09580850fea 0x13c2638631008e)) (q (w 0x1da009c0130bee 0x36a014c18b0766 0x195c1b5881b0c26 0x4c02784c70bee) (w 0x21627b88a280ef 0x4c0f7831300ed 0x48c2a3847880ef 0x58c423855d06a6))) (q (q (w 0xa424f816502be 0xf9402383a30882 0x4c0f48077085a 0x36e2fb804f098e) (w 0x62c0be8559153d 0x14bc24f80290312 0x7a432b80db0876 0x131c009842d07ca)) (q (w 0x11c03b804f0bee 0x36e0cb87c88053 0x18c43e28b9d10b9 0x4c02784c7085a) (w 0x6cc0df852e81f7 0x3ec06d8107025a 0xfc073842d0c62 0x131c03b83970052)))) (q (q (q (w 0x4c21d804f0bee 0x36c45987c281b7 0xe5c014803f01ce 0x156400940db80ee) (w 0x13cc45540db81b6 0x131c2fb843b01b6 0x72423c40db809e 0x128435d804100be)) (q (w 0x1dc1d1859909e6 0x17dc06d804f098e 0x3fc438405f8026 0xe5c2b480e7025a) (w 0x6cc2798029007e 0x13c26380770746 0x13e02f85f701b6 0x13c2208745015d))) (q (q (w 0x1dc1cb80130c62 0x2ba027c029007e 0xe5c014803f0c62 0x7c409a402980ee) (w 0x11c2fb80890882 0x1dc02784870026 0x1d14014404781b6 0x2002009c013008e)) (q (w 0x4c41440298406 0x13e0e2803e808f 0x1f3a02fc4cb007d 0x21fa03bc8630006) (w 0x186a06dc5c5148e 0x10fc62840fb8782 0x20b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17249050865),(1,69825498636343),(2,222653386473476),(3,140750441865376),(5,59380406493229),(6,128657491853445),(7,9445818463007228428481),(8,454910295299956761),(9,16980516960),(10,128657491853459),(11,128657491853475),(12,12953510041),(14,2415992837),(15,69825498161177),(16,4685909890619016454169),(18,4649142513159855677476),(19,12282175574),(20,138551351246972),(21,4888625275893794880622946124103725),(22,125358017388681),(23,727993976133487966651116912658),(28,1085478024403689568),(29,2080894),(30,132506789388390),(31,1277980),(32,13423403111),(33,8523522113),(34,240),(35,1085477469681352776),(36,77378632022257240939659288),(38,62870636594534725597626501),(39,1053963817161850908),(44,8560320671284668424328),(47,139103053766684),(49,3800484196078483677229),(50,125352848924696),(51,79724056453164),(52,86321394720812),(53,42540184515161371762399048443273994337),(54,10469777473),(55,86321126219820),(56,76472638606789032333582380),(57,112710479093804),(59,9298122883533953269857),(60,918820095353978925),(62,4612122917072286138372),(63,8892299027961693282406),(64,77379443782593027605930080),(65,1031434828539699244),(66,120960977199200),(67,8892375604547917471897),(70,1139539363417579677),(71,1144045712696524903),(72,14362927207),(74,77380144848958513351098470),(75,828762947891437715),(76,11678236816),(78,1765464384605634593),(79,55528357339161),(80,9408924955614798200928),(81,139101174423678),(82,5704785945),(84,1369150918347989029),(85,4706083593994770681806047769927816),(86,9335119974267701608492),(87,125356808052761),(88,100059853537308),(89,1153027619291340896),(92,1044936279761125521),(93,15369281580),(94,8892235968219182211116),(96,8449514118148076478597),(99,140749971292225),(101,463926291318857765),(102,140754602696857),(103,4685909876325365424156),(104,8560127013751039508525),(105,842269346982043692),(106,7969822190145161552008),(107,68723436527642),(108,121504424173632),(109,1067479020398936164),(111,563003283426615321),(112,50583239335955),(117,55528692850693),(121,1134960438048989229),(122,26642513949),(125,596759038729728511355871690889),(129,436879402505281556),(130,77380144848956864083796113),(132,77380661380310574146781228),(133,47832447205407),(135,132504104607788),(136,9445818463005818880102),(138,972895730300821651),(139,29015916973886008658722832),(141,8892235968219987517477),(142,8892375604548789895212),(143,1148557009374461996),(145,819742003801809042),(149,125357211508836),(151,1139531114798620820),(153,55531041865733),(155,9445732883617782431840),(156,999920078253449367),(157,71028118550028103731789828),(158,1153027619828269100),(159,900820541056540744),(160,1085482422382919776),(161,11879563308),(163,53197348185958008469422105),(164,58337570707439727687139383),(166,12953542815),(168,4362461223),(169,139100503080984),(170,9445602263284059603097),(171,9408924946269419544678),(172,572025878864437292),(173,1085478021853487244),(179,119989208389033215431745559),(181,120409073803309),(182,119859318120492),(183,118210990202982),(184,77075884013473083581169708),(186,55617339931267281554931848),(187,596749968981843009669015109676),(188,88520954478620),(189,9298023774103567769664),(191,468429892221468708),(193,4612118410175063629852),(198,968384431071985766),(200,6493974558611322961964),(201,105563317854232),(202,68725181399085),(205,9445602261634724921388),(206,792727003912314924),(207,68916151280424301470851097),(208,1351735),(210,9445872506193091788825),(211,70124486759219518130684007),(212,481942341511651364),(213,6715348961458999623708),(214,100065759912082),(218,247715023881969684),(219,12214501441),(221,50583374045209),(225,563003285775425561),(230,76473339799255858810175532),(231,60480052568134),(232,5704622085),(233,8389304365),(235,88521357631584),(236,9445602263284059414572),(238,77379222417164391754752096),(241,1135013219238117430),(243,88521223315552),(246,1067408642728861721),(247,106113677860960),(250,140203907735654),(254,138553297731648),(255,170158797841034071737167071524999305248772),(256,633898146086073738915277381728),(257,138548666662977),(260,95668116070537),(267,9298154397737503719521),(269,9445818464104860745873),(270,11074297900),(272,1058471818325942316),(273,11074052140),(276,8634058123377506631851),(279,454916894383251476),(283,68726255525947),(284,77077913394028465295171628),(286,986380137414033510),(288,11745419366),(289,12282290278),(291,819750800901554279),(292,105561505398829),(294,76171218961780544453615713),(296,8523309100),(297,77380144857966261287911589),(303,8892393603553935360096),(305,1134990674685698072),(306,9334759612622918123565),(307,58337570342590426596450308),(308,96218744381484),(309,102816082649132),(310,129204361715756),(311,102815814148140),(312,130857454583910),(313,129205167022124),(315,837765199679471661),(316,1053937981793255469),(318,8560118009299960111148),(319,6510092313),(320,68723839295543),(322,12215181396),(324,8389304349),(325,1769965236796186658),(326,29318849409574664082276370),(327,1062946280492531756),(328,8707655929794820931628),(329,1062946280492335148),(330,972895725535322167),(331,1062946280089681964),(332,69827377799227),(334,77077912894082172043403323),(335,9445818464105330507878),(336,77380661087527115109998688),(338,16174686252),(344,963870384339034196),(348,106113677393948),(350,83571407069208),(351,53332421550109),(352,106114751643692),(353,132503030710316),(354,77380587570742607315804180),(357,12953460780),(358,11879456812),(359,10469187605),(360,9445602263284059471916),(362,140750374781012),(370,128657491853511),(372,8892321545959897243744),(375,549493036313698323),(386,1153060609002799148),(387,100063880446006),(389,8892199938868245635092),(391,1053962173263577153),(394,70124781907124696812552328),(396,125352849088577),(398,7895891080516546781208),(406,1044904939383906359),(409,77380144830940813823451180),(420,132507057823788),(422,127556637737062),(424,69827377504303),(436,69827377799223),(438,108312768168068),(439,109412279795844),(441,130857454321766),(444,68726255485005),(445,1085498366510047334),(446,77380144857966262360735788),(448,60755643707594021924831328),(451,454916894383218724),(454,112163609419908),(455,9334921779596522643480),(456,5192893617573557357046250717380705),(459,139098422247448),(460,95668317429856),(461,179227241136199),(462,118210990497894),(463,14362935495),(468,130306959990909),(470,95668317397088),(475,105785658232683075817701406),(476,217707664744478),(478,864775246866546742),(483,436899197338927172),(484,5704736793),(492,130857253134438),(493,8449509606851800621158),(494,7449534511),(495,139104396091436),(496,463922444504809545),(497,112710814679172),(500,132507057872940),(501,130307497500716),(502,120407396073604),(505,6789226067477725773868),(507,53332622811168),(509,1966272),(512,869282697402032172),(513,140754468610253),(515,100067035111527),(516,71335257271255916770066476),(517,15302434957),(519,130307900350508),(520,2398279411908451909636),(521,9298240007368015970349),(522,8449514106052240539692),(523,16624427273292065200537604),(524,3800475185030400983044),(525,2535571103424877847793002120101892),(526,9445872508951737270316),(527,132506789159014),(528,1085493416626815020),(530,130307496837164),(533,3578961116714045161476),(534,1139543211641413676),(535,1513254010118275088),(536,65893984305373307787018284),(538,132505178579040),(539,102815277228076),(541,132505178546272),(542,114912455172192),(544,132505178087520),(545,1004422578033639521),(546,941364485729419361),(547,216056316706820),(551,8892389086208466378796),(553,828753600633151532),(555,1085497816954929196),(556,3837377677628765667349),(558,8892235953375036973100),(559,131403116503085),(560,8523620443),(564,7416419867933875011680),(565,1148557009375428652),(567,1031424930250555494),(569,132506520682540),(573,119311441666144),(574,119311441272928),(576,119310501748832),(577,119311374549089),(578,119311374155873),(580,119310434631777),(584,9445818459157528182828),(586,1085493417700278316),(587,9445818464107208949804),(588,1085496715362746412),(594,102815276777516),(595,1085478024068251801),(597,12913288357932669026327),(608,32040076413534074370097180),(609,1062975419294990380),(612,121510732996704),(615,121509793472608),(619,138553297436769),(620,68725986992187),(621,9445881516151259578412),(623,9408681737044121247788),(624,69827176439899),(627,1085497816954601516),(628,5192893616969020610720845159333932),(629,497712046936370435849636716608),(631,12913288357932669026334),(632,12913288357382577635358),(633,122610245099616),(634,140202699612256),(636,140202699579488),(638,140202699120736),(641,218259836411922),(642,105565331324982),(643,1144036915529629793),(644,1144046262788374702),(645,1157564759124344929),(646,1787984583108108339),(654,122610379268192),(657,15638012006),(658,554003234286264358),(660,9445732885817342951520),(661,1085482422114934880),(662,9445732885817342558304),(663,9445732885816805687392),(664,1157563658807017569),(671,106115086311452),(674,68726255525913),(679,8818606645949653876780),(684,132504104656992),(685,69827377856604),(690,131404995551334),(692,16175145062),(693,132507192090726),(694,140203772993638),(695,132507191599206),(698,463926292661215268),(701,1031442525658071142),(702,77380587593334282597826662),(703,127556637876326),(706,16174669926),(715,15906611325),(716,106114550341728),(720,9445872506193091788820),(722,217710416576588),(738,139104127500388),(753,141304358510688),(760,1139543209829425305),(762,8389402709),(767,141303418986592),(768,1085496718383169638),(776,8560320675683251912867),(788,1783461189855322142),(805,8560320675682781962373),(810,1139543212648046694),(822,141304358903904),(829,139096744435777),(832,3579051173862111911956),(833,3689546993468761587716),(838,8892159406475895406728),(840,4686026990258655297556),(846,1085496717242605670),(862,8449437544858575323238),(865,55531042054169),(866,3984965149814021595204),(867,5192893615759578259755803716927584),(868,3691225113),(871,4362526745),(883,3959873558),(884,463922444504834121),(891,563017030879158357),(894,549471593823551514),(896,68726255026205),(899,9298059801251721961543),(902,130299040931876),(904,132506923229286),(918,1071984269093052518),(920,864780198695960640),(921,127556637212727),(922,89070240825428),(923,819744202422255670),(929,1031415585207107686),(930,12953542800),(931,1134996176338190460),(933,1135007169977688089),(934,463924643527991334),(937,138550679928852),(938,9445818463005349118048),(947,12550856848),(966,8892375579808368754790),(968,140750441898137),(981,8892303531561588949088),(983,220701673461628944),(989,1085497268340342886),(991,3800277004653141557252),(992,102815142985872),(995,3911115109376611991556),(997,8892159406475358306406),(1002,59380540940324),(1008,3911115112128210075664),(1017,6375792671),(1026,128657491853396),(1027,450582),(1028,130857252995174),(1030,26642636804),(1035,12953542833),(1036,30529029805966681960906773),(1037,132504104607902),(1040,4612140934770270109721),(1042,132504440201318),(1046,532535),(1047,828762947555868816),(1049,1153060608666148893),(1053,17114292368),(1054,125907370434662),(1059,12953510032),(1060,9445818464106941382814),(1065,1085496718383431782),(1069,8560194570494498078865),(1071,8892235968219853389982),(1075,11476934800),(1076,8892154899027104694374),(1078,1085498365368909926),(1079,1085478024068391014),(1085,140203907276902),(1086,7416419870133569396838),(1092,1135009369000943641),(1093,129203489095812),(1097,16174686366),(1098,1085478024404041873),(1103,8389492795),(1104,1450049),(1107,9445602261634255102097),(1108,141304357945428),(1111,3691282452),(1113,450580),(1114,68726725287965),(1115,483364),(1116,483348),(1120,1139543212782469204),(1121,6510092317),(1122,8892375579807764914321),(1127,6778404909),(1128,12483739699),(1131,572010485164728352),(1136,105557411438613),(1138,9445818464106941382849),(1139,1085478023464272017),(1140,70125667436400930001584260),(1141,56631627382820),(1143,436895897662758932),(1145,70126110225834137408020616),(1146,11878793260),(1147,27204003916433218269806615),(1150,47834460618772),(1151,125357748199527),(1155,5192893615759615162255549444726960),(1156,9335137999113988522038),(1160,450598),(1162,5350019682377314541572),(1163,106114550341785),(1164,8560117987306237329445),(1165,132501755527270),(1167,8412580045369423429668),(1168,1153027619828400287),(1171,8389361723),(1172,69827377799213),(1174,14610226646838981910546),(1178,106115154206864),(1180,95668317429913),(1186,9297717512834285543444),(1188,50583239426073),(1196,77380144857964063338397841),(1197,1044936280432304264),(1199,842274297670320272),(1200,8389361715),(1204,563003834994483255),(1207,1062975419631042693),(1208,696325),(1210,51682885672982),(1212,8523726907),(1213,33549388792942766262992900),(1215,8523849836),(1216,1053962173263970376),(1219,68725986533401),(1221,1153061708514443366),(1222,12483739684),(1229,5704663065),(1230,15368945748),(1231,1053962173263904832),(1232,5704548377),(1236,6174711827),(1237,128655344099495),(1240,9445818463007429755073),(1241,46732599918617),(1242,5704736797),(1243,38385571736290644273176597),(1244,454914145604149268),(1246,3837377677627759034388),(1247,3726679198787327729684),(1248,454916894383218717),(1251,50583374045252),(1252,4362313753),(1254,141304224292990),(1255,50583374045204),(1258,11207630898),(1259,3959873574),(1263,6778478637),(1264,549493036850831410),(1266,463926292795432998),(1267,47832447205401),(1268,163859),(1269,6174711828),(1270,50583239426068),(1272,450596),(1279,486444290798067757),(1280,5704663069),(1281,696339),(1282,3959660569),(1283,3691298838),(1285,68727664812061),(1287,6174711837),(1292,213857293451268),(1294,8523849822),(1297,68726389776429),(1300,25691666068309712209895445),(1304,864760401983127606),(1305,8389361684),(1306,9408663733091710558361),(1307,87421510385811),(1308,204819),(1309,8523849820),(1311,47834460635158),(1315,1085497817693896828),(1325,8560284664479895593158),(1326,8892235968219987607705),(1327,995415928669397190),(1334,1085497817693896837),(1335,77380587593335931865243849),(1338,5704704029),(1342,140200014717072),(1343,1135028616763637789),(1346,77380144848956862405533818),(1348,1053962173263822902),(1358,53332421550100),(1360,9408663722645611774099),(1362,89620399431826),(1366,69825498406943),(1368,28713242729567838944813060),(1370,38387305910397901178519568),(1374,141304223744064),(1382,5838921753),(1387,1031438677367636101),(1391,1135035763589218428),(1397,1153061708514549982),(1398,32439284260889),(1405,69827377668125),(1410,1135009369202589819),(1415,6510092319),(1416,125354526933013),(1418,572010485164728400),(1421,5704704025),(1426,51682885673030),(1427,68726725304412),(1430,1044936279761002629),(1431,8389435437),(1434,4612172464368527310916),(1440,8389353501),(1441,8389402715),(1450,9445818464105330712752),(1455,9335106465118356217914),(1458,13423386765),(1461,1053962173935091798),(1467,57181383196708),(1468,237587),(1471,140754468831325),(1473,55531042054164),(1484,6510256157),(1485,121502545084448),(1486,6778445869),(1487,486444290798067732),(1489,68726456885293),(1490,8389484645),(1491,563009333223923732),(1493,9335106465118087782454),(1496,9335137999664684073153),(1497,69827377766429),(1498,10200784917),(1500,6789108968389319229585),(1504,6899798442230055862412),(1508,130307430326404),(1513,1787953793560887300),(1523,65288783381671362860032133),(1524,69827377872990),(1525,118210788843670),(1526,101167352037535),(1532,69827377766485),(1533,8560194579841554874513),(1554,1153054008711512224),(1565,864791195691499647),(1570,1053967671761666148),(1573,1053962173263577112),(1583,79792941346134117385961476),(1587,729669461565677652),(1589,9297888682611179692156),(1596,7084387463660657369152),(1607,53332153114653),(1623,8523595835),(1633,4686026994657910317094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475727 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46623d84f3026d 0x19e41ef81050e89 0x4b60c7803e8243 0x2ca09ac3910c2d) (w 0xfa059c2d90bfe 0x57e07380ed04ca 0xec066867310e5 0x5f627c803a819b)) (q (w 0x16cc2a189e10981 0x65e5d2864f0c9a 0x1ef20dfc2110835 0xa8436787d70ece) (w 0xfec450866d0142 0xfe42a485790ae6 0xec0df86530982 0x65c31186350c72))) (q (q (w 0x2941aa82f301d6 0x2cbc51c81731042 0x32c26d40a1974a 0xd541fd8b2f0cda) (w 0x32e313864d0b56 0x12340658a1d0075 0x2cbc51c82190836 0x19344b082e3174a)) (q (w 0x126446840cb8c4e 0x187421a830f0212 0x9433681f51142 0x122c2468a1d0076) (w 0x32c17d80e70982 0x19341fd85ab0b66 0x4941aa862712c2 0x965d28b2f014a)))) (q (q (q (w 0x9417a80a1059d 0x19b401d40258a8a 0x32e00980448143 0x215c42a827f0025) (w 0x2872084c99d00ca 0x16c415d8027156a 0x193432783fd06a2 0xd5c0ac81090c6a)) (q (w 0x150408486350c9e 0x45a0cbc1b7057a 0xd640ac89c90372 0xd6208bc6350c9e) (w 0x65c2a08117038e 0xd4408441178212 0x65c13f811682b3 0x94032411782b2))) (q (q (w 0x196084811710a2 0x1eba012c02510a1 0xd743e182330fe6 0xcfc2b985350ac2) (w 0x1374334898b0bca 0x195c04d84a30a2a 0xf7c0e580c71076 0x215c02280130cd6)) (q (w 0x2144032803b004a 0x31e0cc88f6804b 0x15c22983f30e69 0x90c53e80970112) (w 0x15a402241098622 0xa942b4827c822f 0xec08481b682b3 0x426012876900ca))))) (q (q (q (q (w 0x279401f845d1039 0x19b442b863b1416 0x8b43ee82d50cd6 0x9c04b833f14fa) (w 0xd5441687c30622 0x25e02280650076 0x8ec51a8bed0285 0x20720cbc311043a)) (q (w 0x95405e822d0e9a 0x65c39a80510446 0xa9429a8311004e 0x42404b8045036e) (w 0x943b480650076 0x288c42b402590a2 0x11401288510026 0x21ec428802500c6))) (q (q (w 0x18e02280650076 0x1f0c0128b9d10a1 0x19b4022402580c6 0xa141b9406385aa) (w 0xa740224097867e 0x18c442b80650076 0x25c3ee4109804a 0x11401e81f50212)) (q (w 0xf601280650076 0x19401d835500c5 0x20b419f87c280c7 0x18e032803b00c6) (w 0xea04bc9870ed1 0x65e0328109867e 0x120c01f893917cd 0x119404880c11186)))) (q (q (q (w 0x29f41888345004e 0xf403180650076 0x18c4298403d804a 0xc4411d821f0d1a) (w 0x2ee2060ca7d00ae 0x44c461803f18ce 0x29f401e80c10e6a 0xb54032803b004a)) (q (w 0x18c1888355032e 0x1da413f8062807b 0x101c148403d807a 0x1b603680628183) (w 0x18c01280f30175 0x18c40798062832f 0xd2411c4063804a 0xec318819700c6))) (q (q (w 0x114036802500ca 0x9414087dc804b 0xec454803d0f86 0x941aa82d500ca) (w 0x13201ec5f5004b 0x2641618165049a 0x24e40378bc1030e 0x19c1118296809b)) (q (w 0xa3a031c0890286 0x17cc046827b1142 0xf7c23586690bf6 0xfc000842b00cb) (w 0x25c450183171732 0x11b2033c8b70416 0x55c05e844b0e0e 0xbf418880271452)))))) (q (q (q (q (q (w 0x2a4017406d8eea 0x1b9436b806d0f9e 0x84428180050d82 0x1d1a002c20b014a) (w 0x1f3c55083110c96 0x16240fb81f90602 0xa9400288750d06 0x19c3ba842b000b)) (q (w 0x2e6401f80a5008a 0x280c58788b705c2 0xec45c80dd12e2 0xbe26e80250086) (w 0x192033c67b0075 0x39414683df0472 0x40338b99007e 0x1fcc26e88b30416))) (q (q (w 0x44c5823313e2 0x1cda032c06709ba 0x6ac26f883b00c6 0x18c43e4821507be) (w 0x2eaa036c03f0f6e 0x242432b86690be6 0x1b417d80dd025e 0xfc1aa87b70a0a)) (q (w 0x19448840898002 0xbc26e8b990112 0x18a032c02500ce 0x1cdc038883b015a) (w 0x1edc28281ab09be 0x1940224063807e 0x6f43144065807a 0x233c1ac8357101a)))) (q (q (q (w 0x18c418287e303a2 0x4575833f16be 0xfc0338065008a 0xbc26e80251732) (w 0x4243f44065807a 0x22620889f080e3 0x280c03887cf0fe6 0xbc01281d10086)) (q (w 0x1bc026818e811b 0x137c1a087471272 0x10c21b8c6b0076 0x2e6401f808d009b) (w 0x1fa401280a50eea 0xf40328045005e 0x2e64026803e805f 0x13601280a50eea))) (q (q (w 0x25c406e80050075 0x22e46578b0f1406 0x1343f482e1116e 0x1dd40178b99007e) (w 0x11401e8025014a 0x1365878088800b 0x1fa4026833f0f9d 0x10c501803b0856)) (q (w 0x9401e800503a2 0xbcc40683b8800b 0x4344ba802680cb 0x19410684470d6e) (w 0x744052815305fa 0x2260128b0f1406 0x128c046c46b0089 0x940468066815b))))) (q (q (q (q (w 0x273c06e8170811b 0x9c19f808d0946 0x19c0a98b99007e 0xbc0448025014a) (w 0x14342d24089800a 0x23654e82f7137a 0x10bc31883870f91 0x1ec0de83f70a2e)) (q (w 0xb8c22380650e0a 0x74450182f313e2 0x94056806680cb 0x1944f8806280f7) (w 0xbc5cc8355116e 0x224012800500ce 0x19603d800480c7 0x7e414581510139))) (q (q (w 0x47a03dc5151222 0x140c37280450152 0x1944d4807b060e 0x14033802f007a) (w 0xbe0318089004a 0x134282806d0089 0x19c5cc83550856 0xbc0128a0303a2)) (q (w 0xbe002808900c6 0x7445018bd305e5 0x3bc07187c6807b 0x2940178396809b) (w 0x115c43f4063804a 0x19e27a803a80cb 0xfa036c0a50049 0xa8c4bd407b8732)))) (q (q (q (w 0x20f4232839e8113 0x32c400409d804e 0x2a601287f4814b 0x92021c0430049) (w 0x89c4b740258632 0x2f62e087ba815b 0x124206dc54101b5 0x1b447040e3854a)) (q (w 0x4362b4878c81e7 0x21a08fc2d904bd 0xb6c10d40878b12 0x54631a865e825f) (w 0x8020abc44d078d 0xf9c27441718902 0x63e335803a830f 0xea0cbc6730075))) (q (q (w 0x7d401d41998cce 0x6de2f9803a8357 0xea0dcc5fb0075 0xcbc01d41bd866a) (w 0x7162b6803a837f 0xea0e3c4ff0075 0xd1401d41c9868e 0x74619b803a8397)) (q (w 0xea0edc3390075 0xd0401d41e98686 0x7ce2f1803a83e3 0xea0fac4fd0075) (w 0x1964284403b8cd2 0x23e32c808e83f3 0xd4a100c6590a0d 0x1964285420f8cb2))))))) (q (q (q (q (q (q (w 0x5860b0803e8437 0xfa0b1c163007d 0x60401f415d82ba 0x5960b2803e8303) (w 0xfa10ec4d3007d 0x3dc01f407380e6 0x7860f0803e81ef 0xfa0efc1df007d)) (q (w 0x3e401f41e583ca 0x1be037803e81f3 0xfa0c2c185007d 0x75401f406980d2) (w 0x88e264803e83ab 0xfa112c4cf007d 0x75c01f41e783ce 0x6260c4803e83af))) (q (q (w 0x1d201fc18b007d 0x5cc03c407582e6 0x62e0b984d680f3 0x1f0207ec17301f9) (w 0x224c5aa417383ce 0x8ce2b482708457 0x1c045bc821103fd 0x1cc20ffcba51746)) (q (w 0x26207bc0f901ee 0x17c4cf423583ea 0x79c21e80c28473 0x15403780d30132) (w 0x5940a1816d0e62 0x19a02ac15d02c2 0x88c25080851876 0x8940b9803e810b)))) (q (q (q (w 0xab4042843100e6 0x53a02ac055064e 0x8e2029c05301f2 0x5843984073843a) (w 0x11dc0d78200810b 0x5b40b2832681a7 0x75c16140f984de 0xfa0a1c6210a5e)) (q (w 0x81442d403f80d2 0x2420a7c45f04f2 0x6ac436415d88fe 0xc8c558866082c3) (w 0x107c4ac41738c82 0x79e10e865683af 0x4c33c85d11382 0x43c20181108403))) (q (q (w 0xa5c05a84448223 0x82c10a83df083a 0x8042b482d9070e 0x79a100c0130cf2) (w 0x3114102cb7f141e 0x19e431882010b8a 0x1f0c00c81528403 0x8760098b9d003e)) (q (w 0x214446081e70222 0x19e43188201100a 0x20742e882048223 0x44633c81111302) (w 0x4420f3c5691361 0x7841b541118caa 0x3b402442018626 0x207433c82d901e2))))) (q (q (q (q (w 0x1c45987bc8093 0x22bc10a842c840b 0x1ef43b1802100be 0x8e6009830d0626) (w 0x252211dc1e51235 0x2643b180b71232 0x2ec2122c355122e 0x91404582b5088a)) (q (w 0x8140d1823b0966 0x8e42b4801307ca 0x444411881d0092 0x195a024c6790c62) (w 0xc4c3b4420580be 0x146405f81c106d6 0x26fc0f38427088a 0x128c08780130cf2))) (q (q (w 0x82c2d040bf885a 0x79c22280b5052e 0x19e431880bf10a2 0xdaa05ac10f0026) (w 0x2ed41898585122e 0x2d633c810f016a 0x2d4419821d10a1 0xf9433c8631040a)) (q (w 0x62205ac0490222 0xc9c0f28279154a 0xfc40b2816b0e8a 0x2c4445c87e2817f) (w 0xb642c28201017e 0x19e45cc805f13fe 0x2c428421d8026 0x2d42d583df043a)))) (q (q (q (w 0x12631881110092 0xffa05ac2d90401 0x16dc25b806106ea 0xc4128a8880c3) (w 0x2faa088c01316d6 0x22540c68099035a 0x4441bd856f104a 0x222c1b7836d07c6)) (q (w 0x17440f341118092 0x3411cc433043b 0x15f410e800c8477 0x43a10ec41f0cf2) (w 0x1d1430c82ab04ee 0x342b585c1017a 0x19e410e843f0866 0x180411d400d883e))) (q (q (w 0x19e420f8111001a 0x8e400b400d8092 0x12433c856b0223 0x876024841f04e2) (w 0x159405e8a6f002d 0x442103c41f040e 0x107c10e82070c02 0x52088c0490cf2)) (q (w 0x19e430082078472 0x4440068049083e 0x1d14068810e843b 0x170405e8105012a) (w 0x8742b28a6f05ca 0x444024841f0cf2 0x2544298206812b 0x107c33c8111001a)))))) (q (q (q (q (q (w 0xe3c3ae400d8092 0xf4a04ac5190382 0x252016c3cb005a 0x79c25184270e8a) (w 0x4c08282050cae 0x12420f800d0cf2 0xfdc31e87e0812b 0x30c0d9865d0a2e)) (q (w 0x137428080990136 0x102c00481ad08f2 0x122c1d283cf1792 0x209416c856f0bca) (w 0x254303802d090a 0x18c400683e504e2 0xb60098049083e 0x93c125892110bd))) (q (q (w 0xd3433c82d9005a 0x12420f82710ade 0x245c33c8c24805b 0x107c138856f005a) (w 0xb601683130092 0x2564268a750f89 0xc3e189b50f6d 0x248404c4095812a)) (q (w 0x26205ec43f0c26 0x30e2b7856511ce 0x187c1dd810d0179 0xdac0d1841f0186) (w 0xb4024867905b2 0x68c423820e817b 0xb6430c836b0ade 0x19e405e81050e8a)))) (q (q (q (w 0x25205ec049083e 0x4141028745061a 0x3433c841f0026 0x2f4024802d073a) (w 0x34618680bc8187 0xc9c045814f025d 0x2aa045c2d90e8a 0x26421f805b06c6)) (q (w 0x107c04581690b0a 0xb641f886790c62 0x340098313090a 0x2f4024802d073a) (w 0x1f7a006c0c307be 0x2540588003065a 0xe7420f801306aa 0x340688049005a))) (q (q (w 0xb60d78138801b 0x1262e884390c39 0x12432a82e50465 0x76c40d81d10132) (w 0x12633c800d0356 0x1240e3839f0465 0x74404c81d70076 0x340d581db1036)) (q (w 0x28401d40498cf2 0x14740d8884880b7 0x2392045c5690076 0x2562c6843b0bfe) (w 0x2ae0ed81d10131 0xad404781a700ae 0x88c5078856817b 0x28404540c38946))))) (q (q (q (q (w 0x4160d5808a81a3 0x1b12086c17d0075 0x21d442b857906ee 0x128c59a41119052) (w 0x128c59341398b56 0x18dc026414f8b56 0x6f43e186511166 0x844273848b0446)) (q (w 0x2a40a7854b042a 0x128c09c837706ea 0x128c2d581110b56 0x8640ff41398026) (w 0x26043ea848b0446 0x44420685a30356 0x4e400984a30b56 0x260424d803a829f))) (q (q (w 0x4e4050840d029e 0x53c0e983e8829f 0x16ac0888139103a 0x41209cc0130946) (w 0x416050813911fe 0x34437484dd00b5 0x208c050810d10ba 0x88a02dc10510a2)) (q (w 0x16c2d18c450512 0x4c088810510a2 0x16e20685ab0946 0x4c2cb80c301b5) (w 0x7442cc405b80b6 0x3462c6805a8187 0xe400986530051 0x16c2d584a30122)))) (q (q (q (w 0x2aa045c0a10116 0x34430f808b05ba 0x43402d843b0142 0xc3c06c408b8142) (w 0x2b7c4838481100a 0x10ec050840d0026 0x18242d1860500b6 0x6ec3ba40d18116)) (q (w 0x41625180d910c6 0x4463e186c90ed1 0x30c0de8119020a 0x88c009843b03fa) (w 0x16c068849b02e2 0x30e050808b0372 0x5c406185970405 0x22c0dc80d10936))) (q (q (w 0x22e00980a100b6 0x215a061c06d0579 0x128c0098a0f0ab6 0x346111808b0b56) (w 0x20a2082c3a90115 0x21d422b85ab0016 0x4c068810501b6 0x2b7c2d180948017)) (q (w 0x4c20680d1020a 0x94400400b8016 0x34408280db0016 0x1f22005c0130116) (w 0xca43e7408b905a 0x34617082df0fd2 0x1f3c4db81490fd1 0x64189821503c2)))))))) (q (q (q (q (q (q (q (w 0x2ddc06e80f105e2 0x1b0c1bb8b830eea 0x21d4012880110ae 0x297410d8468820b) (w 0x1dd40f082010626 0x374165899b01e2 0x4e603487448233 0x20a417a811910ad)) (q (w 0x34440082150416 0x78c3ba41199002 0xbcc0bf89a105be 0x9440081050232) (w 0x129c10d410590ea 0x281c3f4822d03b2 0x52c07f88b7119e 0xe04001886308fe))) (q (q (w 0x37416f831300ba 0x46600c87cf115e 0x52e1948acd0f9d 0x1dd450283290fd1) (w 0x4341cf414f8032 0x10a4030416984e2 0x7bc2ff813680c3 0xa3c0188074826f)) (q (w 0x12643e940318526 0x4d203ac299165e 0x4c2e080010ad2 0xf9c3fd80751002) (w 0x4d634e80250ad6 0x4c00187110f71 0x4d403a87f71002 0x2aa03ac0250ff6)))) (q (q (q (w 0x79404c413585ae 0x6b60f288468347 0x110405541af8336 0x21ca0e3c1ab0c3e) (w 0x2240b941d9832e 0x5ce0cc852e8113 0x21ca0ccc81b114d 0x28dc44541e38026)) (q (w 0x604034806f0132 0xa3c14b826d030a 0x1d120c0c10f089e 0x1dba01fc165007e) (w 0x1f22066c0cd1636 0x28e42880cd0146 0xfe01f81e50e89 0x3363b7899b10a1))) (q (q (w 0x59616f82cb0402 0x78c3c880cf0fc5 0xb7c06681650146 0x1f240d68006819b) (w 0x29d44284007819a 0x7c3b780190f92 0x1e0f180a3000e 0x28e18981e10291)) (q (w 0x21ca066c39d0e65 0x78a003c0070cf2 0x1e00387fb005e 0x1c43a83610321) (w 0x21d20a4c7fb05a2 0x21443fd80070802 0x22a0b2c7fb0572 0x22e1aa812b0212))))) (q (q (q (q (w 0x616003828110e9 0x1a4439844102ed 0x1f240e481cb0132 0x5e404587e3030a) (w 0xd54095806d0ede 0x82c0ce408b82ca 0x2644a48ba704d6 0x7543b78b110582)) (q (w 0x12c40a481e103ca 0x1c43a87fb10a2 0x13643f1412b8116 0x22c00388750256) (w 0x4ae3fd81d910a2 0x4ac0038bf910e9 0x2aa095c08b10a2 0xbc045414983ca))) (q (q (w 0x7cc0e3408b8256 0x21d2095c2d90ad2 0x2144045800703a6 0x5960fa81708117) (w 0x21420b8c1f50a5d 0x22c00388750512 0x22e2d5811e800f 0x5de0cb81d70155)) (q (w 0x6160f881e90131 0x15e45cf88190a91 0xe5c3ba419d86ee 0x24e0498164835b) (w 0x262086c1b70219 0x12fc1bc41658392 0x1f1c02689e8838f 0x84410c8b41174a)))) (q (q (q (w 0x125a026c1c70e02 0x90c0b041c78356 0x6ac049822a82c3 0x6ac14f41d78876) (w 0xe7c09f816083b3 0x75e05081d683c3 0x1a0f1c2310f8d 0x6e404a41e5973a)) (q (w 0x7be5ce80b083d3 0x1120f8c9df0fd1 0x32c31941ff8256 0x81603986568407) (w 0x6dc01d81c90885 0xec0d881cc840f 0x6c62fa88008077 0x2a203fc07f0fed))) (q (q (w 0x80a0e6c2030362 0x23aa0e6c1cd000a 0xea107c37f0432 0x2af432b8073036e) (w 0x2e64054403b87be 0xee02282fd0076 0x195c039805f040d 0x323c054405f87be)) (q (w 0x1ee41de846500be 0x17e0228abd0076 0xee101803b0399 0x2a7411780e10275) (w 0x1cc17089b3041e 0x1f4c05484a301e6 0x3863af81090cae 0x1ee40708109015d)))))) (q (q (q (q (q (w 0x71c02f875f0076 0x1c0228abd07be 0x67201dc1cd0406 0xddc0ab86c5095e) (w 0x80c017803a80bf 0x1fe03f87ee8077 0x2e743e788b700e1 0x9a038c215165e)) (q (w 0x3863de81e108ca 0x1c600380710075 0x1f2a079c02f0405 0x72c015413b8392) (w 0x4ec048803b0392 0x582015c31100ba 0xac3f7839f0aea 0x2e743dc83bd08ca))) (q (q (w 0x1c01d80f3042a 0xae07987ff0152 0x69209dc0110ebd 0x5920b0c7d50b56) (w 0x5840d5812f0396 0xe1c3f7813b0f72 0x2a40c7875f042a 0x1c401d80070ffe)) (q (w 0xae101802b01e6 0xf3a01dc95b034d 0x5fa038c3d502ba 0x16d445a40f39732) (w 0x13c40538512825f 0x12e35087170096 0x29e4e681350401 0x82c0dc870d0c31)))) (q (q (q (w 0x65c2c68a5d034e 0x174189801905b2 0x4d602280070056 0x4ee0ed81990155) (w 0x1f0a070cb9d01c1 0x27045ce815d8032 0x4d402280a701c2 0x29e00382030056)) (q (w 0x2d45ce812f0f9d 0x29c0228019032e 0x29e0158203000e 0x3861aa815303dd) (w 0x58417d815f02fd 0x15cc1aa821501c2 0x2e743ad40e1939a 0xac070809f02a6))) (q (q (w 0x1fa2053c0a7000e 0x29c51189df037e 0xdaa053c02b000e 0x12402240e18292) (w 0x526053802b026b 0x2d20afc2d902ed 0x5960158045032e 0x1ef20bfc1ab02bd)) (q (w 0x5dc3b1882901be 0x6ac0de81db1036 0x34417940df8af2 0x85406f8ba302ef) (w 0x29c0158203008a 0x29e0b28149000e 0x37e0d5815f1051 0x1c10a812f02ed))))) (q (q (q (q (w 0x29c0a4802b0406 0x4be0ea81a2814f 0x3840c081b704a5 0x1a405541498596) (w 0x7440df81490812 0x273402283df085a 0x52601580a70596 0x2aa0afc2cb0401)) (q (w 0x1dd44d98219122a 0x5963e782df10ae 0x59406f81ed038d 0xb2c070830d008a) (w 0x37e0af877510ae 0x52406f819710fd 0x37e053802b000e 0x273409e81eb0155))) (q (q (w 0x526053802b0626 0x80c2598bb513d5 0x1da40df80ae82cb 0x37c0a4802b02ca) (w 0x82c52e8044815f 0x23bc1bb89ed1052 0xb2c18984b301e2 0x6d415f804a8293)) (q (w 0xddc108828b0262 0x70407888ef1366 0x12cc16f81330376 0x4c643780448097) (w 0x1c025814f0f9d 0x5243ba82030056 0x1c06f80af10ae 0x12e053802b0406)))) (q (q (q (w 0x3740938b9b0259 0xe6c09483b0815f 0x111c38c86f1076e 0x84408381010a06) (w 0x3ac4578103100e 0xb2c07040df85be 0x3840cb804481c3 0x406189802a81c3)) (q (w 0x40411b81bf0eb9 0x80c025802b000e 0x406053802b01c2 0x12c080804d000d) (w 0x109c05780de809b 0x1efc3eb81d90af2 0x1a440380eb02b6 0x2ac3db88d10136))) (q (q (w 0x43c0cb81bf037a 0xac022823706c6 0x12c0268007014e 0x29c01580e10406) (w 0x1344c382028057 0x4ea015c04b0056 0x78c661404b832e 0x116c317851108c2)) (q (w 0xb7c45780e508b2 0xac2b9820f0a6a 0x2dfc58a404d800e 0x1c4213804d077a) (w 0xdc43f7858d00ba 0x16dc2d7891f0aea 0x1c10a87d50b56 0x2a401580130002))))))) (q (q (q (q (q (q (w 0x13601580251002 0x2d2038c8cf000d 0x14fc03840a78bfe 0x136022804d0032) (w 0xc44462895f18f1 0x7943dc83bd0486 0x1c601580250ad2 0x1c1c381191051)) (q (w 0x1c400688570056 0x1140158007042a 0x29c400404d809a 0xac012804d0026) (w 0x584054404d808a 0x9440081930002 0x54a053c02b000e 0x232057c67902c2))) (q (q (w 0x16bc057877501da 0x15cc10a87d50b6e 0xca417087dc811b 0x794058808d05e6) (w 0xac0128215014e 0x236003804d008a 0x85416f89b310ad 0x156405840a78026)) (q (w 0x4c0d68801014e 0xac0128007011a 0x67a046c04d008a 0x16ac054857f09d6) (w 0x42b480730cae 0x200403a81930f72 0x7c2053c02b004a 0x29c00680b10652)))) (q (q (q (w 0xac012800703ca 0x236046804d008a 0x4c42b8011000d 0x29e2ac87ce8023) (w 0x4c0d688010022 0x94022804d011a 0x24a400340118056 0x1c2008c02b0022)) (q (w 0x1692026c0070ae6 0x3d40d4862709c2 0x186079806105e6 0x1c10a87ff009a) (w 0x13601580250022 0x1c2b9800d10ad 0x1c10a80610056 0x44026802b1732))) (q (q (w 0x7c3ba404d808a 0x13404f8768803f 0x13600880071732 0x440268bb30055) (w 0x1860598044809b 0x1340158025014a 0x1c6003802b1252 0x1340d6809f000d)) (q (w 0xac49480710022 0x7043404011800e 0x219c018404d81d2 0x61c0af813d03d6) (w 0xc621686790be2 0x962038c2af011d 0x15841c9822d11e6 0x11fc1be85e5039e))))) (q (q (q (q (w 0xf7c000805d0b1a 0x4440087ef0fee 0x15cc29a802b004a 0x17c43eb408d800e) (w 0x163401d409f9052 0x23d404f80af80ba 0x27e18982fd0022 0x1b9c55682310111)) (q (w 0x29d44eb897905de 0x14d4046809f0c82 0xc008802511ea 0xb7c003802b0266) (w 0x218c0c688288113 0x1fc189804902b2 0xc01280110112 0x82c2a740498056))) (q (q (w 0xdf403fc65700e6 0xf7c000802102c2 0x1c40087ef0326 0x1d72044c02b0022) (w 0x1d8c2c6838f0242 0x236008802b0eea 0xb7c044809f9336 0x401082048113)) (q (w 0x20040c9807507be 0x22404f802b0022 0x4401288f50092 0x1f4a010c2df0056) (w 0x1cc13989b9136e 0x432b828f0946 0x270416f80111002 0x1c01583870416)))) (q (q (q (w 0x1fa432086fc8093 0x9844038745018e 0xa5c147800100d2 0xc008804902be) (w 0x82c1bb81571382 0x494003802b070e 0x1c2bc805e80e7 0xe3c3a2875c80bf)) (q (w 0x44034802b0eea 0x12403982970d86 0xe1c105805f0b56 0x11400380211382) (w 0x44015802511ea 0x8b4292865c8043 0x21a412e85e50ae6 0x163418884e306fa))) (q (q (w 0xef41ef800100ba 0x4440087ef0f72 0x32024c02b000e 0x643e787bd015e) (w 0x12601580490626 0x1341be807f0b41 0x64c1ef800101da 0x11401588010fde)) (q (w 0x412039c01111ea 0xc2c0d785730002 0x3b402680b1061a 0x1c0248073011a) (w 0xac01288f5008a 0x271a024c0210022 0x20041de800116fe 0x1cc00c80b080e7)))))) (q (q (q (q (q (w 0xddc022805f0b56 0xb1202fc0071382 0x64c1ef800101da 0x4401580071002) (w 0x4361877480e7 0x1cc058830d035e 0x8402489c100be 0xac00380250022)) (q (w 0xf7c0184001808a 0x1f72010c10f0626 0xdf409085e512f2 0xf7c01580250b1a) (w 0x9605486790022 0xc652f80d308e1 0x1f0c0d9830d0335 0xc4426800311ae))) (q (q (w 0x8401280410912 0x10b433c800d0946 0x4400088570152 0xaa000c0450056) (w 0x1a001c00117f2 0x542006c02b06d2 0x1bc04240118bca 0x209a010c12d0312)) (q (w 0x47c0224025808e 0x11e2ac80448063 0x80a010c0f70041 0x343e140038006) (w 0x24b2006c00310ae 0xa643ee404982ce 0x3401580070652 0xc42b40078006)))) (q (q (q (w 0x41014007800e 0xa5a000c0070c8e 0x405440078272 0x2ecc00f40018006) (w 0x362a080008007 0x200fc32d0fd1 0xe14000402b8b16 0x1be318800080bf)) (q (w 0x2039c3330001 0xd2400040758b12 0x2162ab800080ff 0x2044c3eb0001) (w 0xe24000408d8b9a 0x2be2c38000813f 0x2059c2270001 0x103c00040b5843e))) (q (q (w 0x34e2df8000818f 0x206fc4150001 0x47400040e18842 0x3a63a1800081cb) (w 0x2075cad70001 0x291c00040f38442 0x40635e800081eb 0x2081c4250001)) (q (w 0x38c000410588e6 0x2b6056800081c7 0x2083ca6d0001 0x18440004119892a) (w 0x4862bd8000823b 0x2093c8090001 0x192c000412987b6 0x4ce2378000825b))))) (q (q (q (q (w 0x2006c00d0d05 0x21c000413987b2 0x4ee2618000810f 0x2041c0830001) (w 0x16400040bb8176 0x3e007800080b3 0x204ec09d0001 0x2d0c0e1400181b6)) (q (w 0x1d603a804481b7 0x11209ec31d0eb5 0x12a0a4c1390356 0x904093404b8626) (w 0x1cc1b28bfa829f 0x26ac0fc80bb0e8a 0x2d943968121055e 0xb2c09d8297051e))) (q (q (w 0x1ce1f881170176 0x3940a8cb65052d 0x1404016847481cb 0x2ed45d98944805b) (w 0xd341da80de82a7 0x2d940a9803f1356 0x4ec14b828f06e2 0xfc408b80bb0596)) (q (w 0x19745f48b04807f 0x1da0a9c4a109ba 0x2fa0abc13d01b6 0x56600180bf8656) (w 0x17941f6816302a5 0x45c39680ad02de 0x74c06d876882a7 0x1f3c14a87e882bf)))) (q (q (q (w 0xc0a9848902be 0xe01f815702b2 0xfe001807f0089 0x1f3c02680bf003d) (w 0x15a44bf88570eea 0xc2d5803f0826 0x1a001c3f107ca 0xc0c580bb0596)) (q (w 0x36449387dc800f 0x6ec431403f8946 0x1cc09e803f10ae 0xc2518355000e) (w 0x2b40b78216800f 0x11d40a68122807f 0x55c01f804d8912 0x1c001849b02d6))) (q (q (w 0x45c00f87ce807f 0x1e003803f02be 0x1fa4066816b0099 0x40c20988b90ad2) (w 0x1f3c07681bb10c6 0x16ac2ad88570eea 0xc251849b000e 0xe32001c3f107ca)) (q (w 0xb2c189813b025a 0xc1f28083022e 0x4b411e8100800f 0xc4c40b801f822e) (w 0x33c3ee403f82d6 0x1365d98bf90f86 0x1f3c3f48b99019d 0xfc026c04d10ae))))))))) (q (q (q (q (q (q (q (w 0xac45fc8076807f 0xc01f800680e7 0x18d437b8854800f 0x1c03f85ab0206) (w 0xc4c16c801e807f 0xfc209804d02d6 0xf941f88003000e 0xdb413980148007)) (q (w 0x4ec056828f00be 0x1e0b680bb0596 0x2ec16581510275 0x1e0018007002b) (w 0xa3c02f85a70451 0xacc05d82cb0276 0xc291872d0242 0x2012003c015000e))) (q (q (w 0x31c032855b0962 0xc00385ab0112 0x1d2c3ba400380e6 0x1e001815f10ae) (w 0x2ecc17a80dd0145 0x565fc87c305be 0x1d14488822d1189 0x205c0aa401f8626)) (q (w 0x45c189801f0436 0x13400380150f9e 0xdc404240038006 0x2a4002817a800f) (w 0x112001c06f0006 0x4bc20040158232 0x2754093403f8512 0x13616f80450356)))) (q (q (q (w 0x132039c1c5029d 0x74c01f40778006 0x1cc03b87c30f9e 0x17c042403f8006) (w 0xfe09a803e80bf 0x6440ef80b70629 0x249c3e98185059a 0x12c408b80bb0512)) (q (w 0x2a40018801032a 0xfc01787b905be 0xc6018800380de 0x25fc431814b0359) (w 0x2c21d86c708f6 0x1142d581170bfe 0xc6001803100c2 0x25fc43189e70359))) (q (q (w 0x16ac00586c708f6 0x1142ff843b023e 0x21f201fc2df022e 0x35402988e9016a) (w 0x45c189848100ba 0x266c3ad40538572 0xc4468803f0f86 0x152018c00300a6)) (q (w 0x141401482df032a 0x8201fc0a90186 0xfc0bc8249094a 0x86021880103fa) (w 0x843e9824904a1 0xc01880431002 0x840bf80448043 0xfe02685048063))))) (q (q (q (q (w 0x112026c99b04c5 0x84018803f03ae 0x14ac0f340218006 0x25fc42a85ab0bfe) (w 0xfe29f81948063 0xf7420b40318062 0x1d14403865f0136 0x22bc3488213041a)) (q (w 0x6b43e7805381da 0x8400a803110ae 0xc600180610006 0x540ca81830fb9) (w 0x1d2c0d6405591a2 0x84001805510ae 0xc600180610062 0x200402ac2df0329))) (q (q (w 0x2a400a80430f72 0x5a200ac0210062 0x1ee2018c1ab0142 0xc4022405580aa) (w 0xc08b8021002a 0x43c03f8620802b 0x8602285ff0876 0x1f0c0308bb51165)) (q (w 0x1ce00a800315f6 0x1cc0548a750f71 0x2802039c043002a 0x1cc42b880101a2) (w 0x392039c043002a 0x7fc054407780fe 0xa243e1408394ea 0xa2041c0030106)))) (q (q (q (w 0x45c095803103ae 0x540018083008a 0xe00180cb00e6 0xa00ac09710ad) (w 0x3a405c40298262 0x45c18688470252 0xa600180290486 0x200400180110271)) (q (w 0x52008c0c30052 0x52400140159732 0x17409940118022 0x12ac51f4029813a) (w 0xc01480108063 0x91c42d400380de 0x2ec195874501f2 0x46001802b0596))) (q (q (w 0x2ec015808900bd 0x1da406d80108053 0x124190405f90ae 0x8c40fd8969140e) (w 0x8c25a800d0832 0x249c5768b431472 0x1f744c6863b1172 0x36c3e182df00be)) (q (w 0x3600188570ed2 0x24d439a40238652 0xc34056811d17f6 0x82c2d5802b0596) (w 0x8c3ee88b7113e 0x215c3b480db001a 0x461948010801b 0x3b4457821304cd)))))) (q (q (q (q (q (w 0x1dd43e7800305be 0xca4008800d02be 0x249c0a3875c8023 0x8e16583550962) (w 0x9ec06f82af01f5 0x41403f828f080e 0x11400180bb0056 0xf14016404987e2)) (q (w 0x218c25180df0132 0x118c203826900d2 0xdc4147829711fa 0xc05d810500fe) (w 0x3b41658049008a 0xf0430d8044805b 0x2142d3840701be 0xb40328adf051e))) (q (q (w 0x2ec01480230eea 0x34001802b0596 0x22243ba40238022 0x3401181d3005b) (w 0x2fec42340238022 0x8c01580bb061a 0x34016800d03a6 0xb6401d400d8022)) (q (w 0xc057831300ba 0x360068019008a 0x47a008c02b0041 0x25fc033402180fe) (w 0x34c046852f100a 0x10ec2ff85ab0016 0xae40228023823e 0x340238011007e)))) (q (q (q (w 0x19c15a808e8023 0x2c07a80d30a5e 0x10ec2ff811f012a 0x4415c887f0006) (w 0x4600a800d801a 0x1144f882d90235 0x561898bf902ba 0x4400a804b0089)) (q (w 0x215c0788752802b 0x4400a8019001a 0x44045897e8023 0xae40d8754802b) (w 0x2aa00ac0150089 0x7cc23d817d0102 0x1664011403b8022 0x8e008885503d2))) (q (q (w 0x1e4297815b0469 0x47c0758599011a 0x840f9800d03d2 0xd5406c80110876) (w 0xc011803b0122 0xaa00ac045002a 0x10ec2ff81dd0016 0x44240804505d2)) (q (w 0x4dc24d8a7e8043 0xba421d80af14b6 0x2440088481001a 0x22cc05340218042) (w 0x34008877501ce 0x8400a887f002a 0x1bc00a887f0006 0x4601a80fc801b))))) (q (q (q (q (w 0x244411681a104ad 0x1d418983550162 0x1da00ac04505b2 0x8605d804500ea) (w 0x57a011c00d0596 0x215c5d98023002a 0x36c010401580de 0x11416c88570ed2)) (q (w 0x1bc00a800d0032 0x1dd429f899a802b 0x5401181d31732 0x74c194802c8057) (w 0xae01580150046 0x1fc12b8b650181 0x1d416c80bb020a 0xc0068313008a))) (q (q (w 0x7a016c02b0032 0x2e6406787e900ea 0x645fc887f0f9e 0x1bc0158015005a) (w 0x1d7406480d6802b 0x6fc5a180db00fa 0x14fc17982f50426 0x134011801510ae)) (q (w 0x1f200fc0230a7e 0x2d0c5bc8a3301de 0x1b243e7402b8972 0x7c015802d8eea) (w 0x540de401f8046 0x6dc05e401f803e 0xc4c03a82d900d6 0x1140018197001a)))) (q (q (q (w 0x7c00c801f002a 0x16ac542401580de 0x2c200cc63512fe 0x22e43f4855900a6) (w 0x643ba885701da 0x1d42ff801306aa 0x8c00a804505b2 0x542ff8018803f)) (q (w 0x156400a8013005a 0x7c00a807505b2 0x6600a8061008a 0x3c30f805b02e5) (w 0x7cc00680ab0882 0x11415c800d85b2 0xa24088400f80ea 0x6f400a8019001e))) (q (q (w 0x1d4006400f8032 0x1bc00c82b910fe 0x1d4a006c015001e 0x6b407380450026) (w 0x360068015001e 0x18400680190379 0xc4592400d802a 0x340368800801f)) (q (w 0x5615281468027 0x52009c06f0025 0x1ea009c01301b6 0xa940c8828f04d6) (w 0x3403f80a50176 0x2bec0e988b90fa6 0x30c0768013014a 0x11400681930152))))))) (q (q (q (q (q (w 0x50c0fa82c28027 0x1fc057843b0eaa 0xf2451840158142 0x2a43af80ed1166) (w 0x312a00cc00d0026 0x185c1118225036e 0x1fc21d8015015e 0x82009c0130142)) (q (w 0x98c1fd8013054a 0x18c002806d0152 0x6b4144800d0032 0x2a40368063000a) (w 0x494002c00d0032 0x317c109801c8027 0x2a2009c013075e 0xbc0d84015801a))) (q (q (w 0x96200cc015001a 0x2ec02880330182 0x16200ec0050006 0xfc41c6808f00ba) (w 0x7e001800507ca 0xe3414883e700e1 0x5a010c00316ca 0x7c010802901e6)) (q (w 0x504071861b0142 0x41400c801d06da 0x1fc03a80bb054a 0xdb200bc06f008a) (w 0x414188808704fa 0x660028075054a 0x1eaa00bc045002e 0x140288481013e)))) (q (q (q (w 0x14a40be8090803b 0x28421d84810072 0x5a00fc0050006 0x200400a800d00aa) (w 0x744744021801a 0x76002848100ba 0x14b2011c1d30029 0x11f40be810d009e)) (q (w 0xa600281790142 0xdc424581070109 0x218c1ca8013001e 0x1c6450c869f0052) (w 0x27c4106803d1406 0x29d416f801b0166 0x943e787470aee 0x10c022801d0046))) (q (q (w 0x6e001801500ea 0x7c449800b0ea9 0x2e00280a10126 0x122c0098001000d) (w 0x1c6450c84ef0d3e 0x112c1ca810b07c2 0x84c431803d1406 0x15dc53a89f10052)) (q (w 0x8c3e7802505be 0x6c0fb80b50016 0xc021804500ea 0x5c010802f002a) (w 0x4b40e48892800f 0xc440438bf90e62 0x2004003804500ea 0x6e00a800d000a))))) (q (q (q (q (w 0xb1c44983ad02e9 0x21c3988051025a 0x3400280750622 0x7600380450036) (w 0x51402880230e8d 0x72c51f83ad01fe 0x21c005813f072a 0xbc02180270622)) (q (w 0x740018015000a 0x1bc00b8045000e 0x184c1d68170802f 0x21411f88930142) (w 0xdc596812d1476 0x3dc39884bd0022 0x11403a8311010e 0x6c40081fd002e))) (q (q (w 0x3400a80050042 0x1c00c80448023 0x74c45c87e88033 0x10c00dc0150212) (w 0x37400880070032 0x6c2003c06f002e 0x20ba008c015001a 0xa94070819100ae)) (q (w 0x5e00a80050622 0xa940c8828902f1 0x11402a8015000a 0x5a00cc00d002a) (w 0x4400c81130046 0x144008007008a 0x504071400d801a 0x11f408a4011820a)))) (q (q (q (w 0x2840084017800a 0x1c00480450086 0x212004c00d005e 0x3c1b8848b0002) (w 0x111c34f87170026 0x82c10682131432 0xb7c2bb839505e6 0x5c3e7802510c6)) (q (w 0x1d400580410046 0x5402180c5008a 0xbc00380090006 0x8240a24001801a) (w 0x3c40e581790392 0x1400d831101ba 0x44c0048043002a 0x1c006802f0002))) (w 0x6f000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h94 h95 h106 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z825 1),(R u101 Z1932 101),Z2856⟩,⟨⟨(R u7 Z315 7),(R Z4164 u56 56),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1080,Z2267,(R Z3312 u124 124)⟩,⟨Z496,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2421,Z3670⟩,⟨Z687,(R Z1734 u33 33),Z2679,Z3967⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u101 (R u71 Z1997 71) 101),Z2911⟩,⟨(R u7 Z338 7),(R u7 Z1141 7),(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨Z538,(R (R Z1472 u30 30) u157 157),Z2472,Z3810⟩,⟨(R u71 Z736 71),Z1814,(R Z2722 u181 181),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z950 84),Z2057,(R u57 Z3118 57)⟩,⟨(R u71 Z370 71),Z1210,Z2351,Z3445⟩,⟨Z591,(R u95 Z1594 95),Z2541,Z3916⟩,⟨Z771,Z1857,Z2781,Z4040⟩⟩,⟨⟨⟨Z267,(R Z4143 u56 56),Z267,Z267⟩,Z1023,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z444,(R u57 (R u26 Z1242 26) 57),Z2385,Z3525⟩,⟨Z631,(R u95 Z1637 95),(R (R Z2616 u59 59) u179 179),Z3947⟩,⟨Z796,(R u101 Z1889 101),Z2803,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z859 u89 89) u113 113),(R u101 Z1937 101),Z2889⟩,⟨(R u71 Z320 71),Z1105,(R (R Z2275 u106 106) u124 124),Z3317⟩,⟨Z509,(R u95 Z1384 95),Z2434,Z3701⟩,⟨(R Z701 u94 94),Z1754,(R u84 Z2686 84),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,Z2022,(R u57 Z2926 57)⟩,⟨(R u7 Z342 7),(R u71 Z1165 71),Z2335,Z3384⟩,⟨Z551,(R u95 Z1580 95),Z2482,Z3824⟩,⟨(R u95 (R u71 Z745 71) 95),Z1831,(R (R Z2748 u113 113) u125 125),Z4009⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4130,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z997 84),Z2061,Z3166⟩,⟨(R u1 Z392 1),Z1217,Z2359,Z3472⟩,⟨Z595,(R u95 Z1600 95),(R (R Z2562 u58 58) u178 178),Z3924⟩,⟨Z776,Z1862,Z2788,Z4044⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,Z1050,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z453,(R u57 Z1250 57),Z2394,Z3551⟩,⟨Z641,(R u95 Z1642 95),(R (R Z2642 u113 113) u123 123),(R Z3951 u106 106)⟩,⟨Z800,(R u101 Z1895 101),Z2821,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z873 26),(R u101 Z1941 101),Z2899⟩,⟨(R u71 Z328 71),Z1125,(R u37 Z2284 37),Z3321⟩,⟨(R Z519 u3 3),(R u84 Z1428 84),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨Z705,(R Z1763 u106 106),Z2700,Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R Z2035 u56 56),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u71 Z361 71),(R u95 (R u71 Z1172 71) 95),Z2341,Z3390⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u95 Z1584 95),Z2486,Z3868⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z1843 u44 44) u164 164),Z2762,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4134 u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1009 84),(R u57 Z2076 57),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u1 Z401 1),Z1222,Z2371,Z3500⟩,⟨Z599,(R u95 Z1604 95),(R u122 Z2582 122),(R Z3932 u56 56)⟩,⟨Z780,Z1868,Z2793,Z4049⟩⟩,⟨⟨⟨Z291,Z4153,Z291,Z291⟩,Z1056,(R (R Z2217 u105 105) u123 123),Z3298⟩,⟨(R u26 Z459 26),(R u26 Z1296 26),Z2408,Z3644⟩,⟨(R Z651 u69 69),Z1712,Z2647,Z3955⟩,⟨Z804,(R u101 Z1901 101),Z2833,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4103,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z884 26),(R u37 (R u7 Z1971 7) 37),Z2907⟩,⟨(R u71 (R Z333 u69 69) 71),Z1129,(R u37 Z2291 37),Z3325⟩,⟨Z529,(R (R (R Z1468 u30 30) u31 31) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u7 Z716 7),(R (R Z1788 u3 3) u33 33),(R u37 Z2710 37),Z4000⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z944 84),Z2053,(R u57 Z3111 57)⟩,⟨(R u71 Z366 71),Z1184,Z2345,Z3425⟩,⟨Z581,(R u95 Z1589 95),(R u57 Z2497 57),Z3906⟩,⟨Z764,Z1850,Z2773,Z4035⟩⟩,⟨⟨⟨Z185,(R Z4139 u106 106),Z185,Z185⟩,(R u84 Z1019 84),Z2126,Z3211⟩,⟨(R u65 Z424 65),(R u84 Z1226 84),(R Z2380 u106 106),Z3506⟩,⟨(R Z625 u5 5),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2594,Z3941⟩,⟨Z790,(R u37 Z1879 37),Z2797,Z4054⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4158 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),(R (R Z2222 u105 105) u123 123),Z3305⟩,⟨Z477,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2414,Z3663⟩,⟨Z665,Z1727,(R u60 Z2661 60),Z3961⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z2839,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4078,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),(R u101 Z1933 101),Z2858⟩,⟨⟨(R u7 Z316 7),Z4167,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1083,(R (R Z2270 u106 106) u124 124),(R Z3313 u124 124)⟩,⟨Z499,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2424,Z3689⟩,⟨Z693,(R Z1735 u33 33),(R u84 Z2680 84),Z3968⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z902 84),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨(R u7 Z339 7),(R u7 Z1145 7),Z2329,Z3359⟩,⟨Z540,(R (R Z1473 u31 31) u157 157),Z2473,Z3820⟩,⟨(R u95 (R u71 Z739 71) 95),Z1817,(R u101 Z2729 101),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4125 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z952 84),Z2058,(R u57 Z3123 57)⟩,⟨Z386,Z1212,Z2353,Z3446⟩,⟨Z592,(R u95 Z1595 95),Z2548,Z3919⟩,⟨Z772,Z1858,Z2783,(R Z4041 u106 106)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4145,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1244 26) 57),Z2388,Z3545⟩,⟨Z632,(R u95 Z1638 95),(R (R Z2618 u59 59) u179 179),Z3948⟩,⟨Z797,(R u101 Z1890 101),Z2804,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,(R u101 Z1938 101),Z2892⟩,⟨(R u71 Z321 71),Z1121,Z2276,Z3318⟩,⟨Z512,(R (R Z1391 u89 89) u123 123),Z2435,Z3704⟩,⟨(R Z702 u94 94),(R Z1759 u106 106),(R u84 Z2689 84),Z3972⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z915 u90 90),Z2026,(R u57 Z2927 57)⟩,⟨(R u7 Z343 7),(R u71 Z1167 71),Z2336,Z3385⟩,⟨Z557,(R u95 Z1581 95),Z2483,Z3825⟩,⟨(R u71 Z746 71),(R (R Z1839 u44 44) u164 164),Z2753,Z4010⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4131,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z999 84),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z395 1),(R u84 Z1219 84),Z2365,Z3488⟩,⟨Z596,(R u95 Z1601 95),(R (R Z2563 u58 58) u178 178),Z3926⟩,⟨Z777,Z1865,Z2790,Z4045⟩⟩,⟨⟨⟨Z288,(R Z4149 u56 56),Z288,Z288⟩,Z1051,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3292⟩,⟨(R u26 Z454 26),(R u57 Z1251 57),Z2401,Z3613⟩,⟨Z644,(R Z1658 u94 94),(R Z2643 u113 113),Z3952⟩,⟨Z801,(R u101 Z1896 101),Z2824,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4096 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z881 26),Z1957,Z2901⟩,⟨(R u71 Z330 71),(R Z1126 u94 94),(R u37 Z2285 37),Z3322⟩,⟨Z522,(R u84 Z1437 84),(R (R Z2457 u44 44) u176 176),Z3746⟩,⟨(R u7 Z707 7),Z1765,(R u37 Z2703 37),(R Z3976 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,Z2049,(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124)⟩,⟨(R u71 Z362 71),(R u71 Z1174 71),Z2342,Z3412⟩,⟨Z576,(R u95 Z1585 95),Z2487,Z3896⟩,⟨Z758,(R (R Z1844 u44 44) u164 164),Z2770,Z4015⟩⟩,⟨⟨⟨Z182,(R Z4135 u106 106),Z182,Z182⟩,(R u84 Z1011 84),(R u57 Z2080 57),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z402 1),Z1223,Z2375,Z3501⟩,⟨Z602,(R u95 Z1605 95),Z2586,Z3936⟩,⟨Z785,Z1869,Z2794,Z4050⟩⟩,⟨⟨⟨Z293,(R Z4154 u56 56),Z293,Z293⟩,Z1058,(R Z2218 u105 105),Z3299⟩,⟨(R u26 Z460 26),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2409,Z3645⟩,⟨Z652,Z1723,(R u60 Z2649 60),(R Z3956 u56 56)⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),Z2834,Z4069⟩⟩⟩,⟨⟨⟨⟨Z35,Z4104,Z35,Z35⟩,(R Z887 u20 20),(R u37 (R u7 Z1973 7) 37),Z2908⟩,⟨Z334,(R u7 Z1132 7),(R u101 Z2304 101),Z3327⟩,⟨Z531,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2462,Z3754⟩,⟨(R u7 Z720 7),(R (R Z1791 u3 3) u33 33),(R u37 Z2712 37),Z4001⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,(R u84 Z945 84),Z2054,(R u57 Z3112 57)⟩,⟨(R u71 Z367 71),Z1196,Z2346,Z3427⟩,⟨Z585,(R u95 Z1590 95),(R u57 Z2499 57),Z3908⟩,⟨Z765,Z1851,(R Z2776 u56 56),Z4037⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4140,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1020 84),Z2135,Z3225⟩,⟨(R (R Z436 u89 89) u105 105),(R u84 Z1227 84),(R Z2381 u106 106),Z3521⟩,⟨Z626,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2607,Z3943⟩,⟨Z791,(R u37 Z1880 37),Z2798,Z4055⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4160,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1075 u69 69),Z2254,Z3306⟩,⟨(R (R Z490 u90 90) u106 106),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2415,Z3665⟩,⟨(R (R Z673 u30 30) u142 142),Z1728,Z2674,Z3963⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),Z2841,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4080,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z843 65),(R u101 Z1934 101),Z2886⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1089,(R (R Z2272 u106 106) u124 124),(R Z3315 u124 124)⟩,⟨Z500,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2430,Z3690⟩,⟨Z696,Z1750,(R u84 Z2683 84),Z3969⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4109,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z903 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨(R u7 Z340 7),(R u7 Z1148 7),Z2330,Z3372⟩,⟨Z546,(R u95 Z1487 95),Z2478,Z3821⟩,⟨(R u71 Z740 71),Z1818,(R u101 Z2736 101),Z4007⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,Z961,Z2059,(R u57 Z3124 57)⟩,⟨Z387,(R u84 Z1213 84),Z2354,Z3449⟩,⟨Z593,(R u95 Z1597 95),Z2551,Z3920⟩,⟨Z774,Z1859,Z2784,Z4042⟩⟩,⟨⟨⟨Z284,Z4146,Z284,Z284⟩,Z1028,Z2170,(R u95 Z3246 95)⟩,⟨(R u26 Z450 26),(R u57 (R u26 Z1245 26) 57),Z2389,Z3547⟩,⟨Z635,(R u95 Z1639 95),Z2639,Z3949⟩,⟨Z798,(R u101 Z1891 101),Z2806,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z869 26),(R u101 Z1939 101),Z2897⟩,⟨(R u71 Z322 71),(R Z1123 u94 94),(R u37 Z2278 37),Z3319⟩,⟨(R Z514 u3 3),(R u84 Z1425 84),Z2437,Z3742⟩,⟨(R Z703 u94 94),(R Z1760 u106 106),(R u84 Z2692 84),Z3973⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4114 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z2029,(R u57 Z2928 57)⟩,⟨(R u7 Z344 7),(R u95 (R u71 Z1169 71) 95),Z2339,Z3386⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u95 Z1582 95),Z2484,Z3854⟩,⟨(R u95 (R u71 Z748 71) 95),(R (R Z1840 u44 44) u164 164),Z2758,Z4011⟩⟩,⟨⟨⟨Z178,(R Z4132 u106 106),Z178,Z178⟩,(R u84 Z1000 84),(R u57 Z2070 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),(R u84 Z1220 84),Z2369,Z3491⟩,⟨Z597,(R u95 Z1602 95),(R (R Z2565 u58 58) u178 178),Z3928⟩,⟨Z778,Z1866,Z2791,(R Z4046 u56 56)⟩⟩,⟨⟨⟨Z289,Z4151,Z289,Z289⟩,Z1053,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3293⟩,⟨(R u26 Z456 26),(R u57 Z1253 57),Z2404,Z3632⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u123 123),Z3953⟩,⟨Z802,(R u101 Z1898 101),(R Z2829 u56 56),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z882 26),Z1958,Z2903⟩,⟨(R u71 Z331 71),(R Z1127 u94 94),(R u37 Z2287 37),Z3323⟩,⟨Z523,(R (R Z1443 u90 90) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3750⟩,⟨(R u7 Z710 7),Z1773,(R u37 Z2706 37),Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z938 u3 3) u20 20),Z2051,(R u57 Z3106 57)⟩,⟨(R u71 Z364 71),(R u95 (R u71 Z1175 71) 95),Z2343,Z3415⟩,⟨Z579,(R u95 Z1586 95),(R u57 Z2490 57),Z3898⟩,⟨Z759,Z1848,Z2771,Z4016⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4136 u56 56) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1017 84),(R Z2086 u33 33),(R u122 Z3201 122)⟩,⟨(R u65 Z415 65),Z1224,(R Z2376 u106 106),Z3503⟩,⟨Z605,Z1606,(R u122 Z2587 122),Z3938⟩,⟨Z787,Z1870,Z2795,Z4052⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4156,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1067,(R (R Z2219 u105 105) u123 123),Z3300⟩,⟨Z462,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2411,Z3647⟩,⟨Z653,Z1724,Z2650,Z3958⟩,⟨Z808,(R u37 Z1906 37),Z2836,(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4105 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z891 84),(R u37 (R u7 Z1974 7) 37),Z2909⟩,⟨(R u7 Z336 7),(R u7 Z1135 7),(R u101 Z2311 101),Z3328⟩,⟨Z532,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2463,Z3756⟩,⟨(R u7 Z723 7),Z1799,(R u37 Z2714 37),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4122,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z947 84),Z2055,(R u57 Z3116 57)⟩,⟨(R u71 Z368 71),(R (R Z1205 u20 20) u56 56),Z2348,Z3430⟩,⟨Z586,(R u95 Z1591 95),(R u57 Z2503 57),Z3910⟩,⟨Z768,Z1852,(R Z2777 u56 56),Z4038⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4141,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1021 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z440,Z1228,Z2382,Z3522⟩,⟨Z628,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2613,Z3944⟩,⟨Z794,(R u37 Z1885 37),Z2799,(R Z4056 u106 106)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4161,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,Z2256,Z3310⟩,⟨(R (R Z491 u90 90) u106 106),Z1341,Z2418,Z3666⟩,⟨Z683,Z1729,Z2676,Z3964⟩,⟨(R u1 Z821 1),(R u37 Z1913 37),Z2847,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),(R u101 Z1936 101),Z2888⟩,⟨(R u71 Z319 71),(R (R Z1100 u30 30) u150 150),(R (R Z2273 u106 106) u124 124),(R Z3316 u124 124)⟩,⟨Z503,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2432,Z3696⟩,⟨(R Z699 u94 94),Z1751,Z2685,Z3970⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4110 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z906 84),Z2011,(R u57 Z2925 57)⟩,⟨(R u7 Z341 7),(R u95 (R u71 Z1163 71) 95),Z2332,Z3382⟩,⟨Z547,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2479,Z3823⟩,⟨(R u71 Z742 71),Z1819,(R u101 Z2742 101),(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z156,Z4129,Z156,Z156⟩,Z969,Z2060,Z3158⟩,⟨(R u1 Z389 1),(R u84 Z1215 84),Z2358,Z3469⟩,⟨Z594,(R u95 Z1598 95),Z2560,(R Z3922 u106 106)⟩,⟨Z775,Z1861,Z2786,Z4043⟩⟩,⟨⟨⟨Z285,Z4147,Z285,Z285⟩,(R Z1046 u5 5),Z2188,(R u95 Z3257 95)⟩,⟨(R u26 Z452 26),(R u57 Z1248 57),Z2392,Z3548⟩,⟨Z637,(R u95 Z1641 95),(R (R Z2641 u113 113) u123 123),Z3950⟩,⟨Z799,(R u101 Z1892 101),Z2817,(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,(R u101 Z1940 101),Z2898⟩,⟨(R u71 Z327 71),(R Z1124 u94 94),(R u37 Z2281 37),Z3320⟩,⟨(R Z515 u3 3),Z1426,Z2439,Z3743⟩,⟨(R Z704 u94 94),(R Z1762 u106 106),(R Z2694 u124 124),Z3974⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4115 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R Z2034 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z360 u136 136),(R u71 Z1171 71),Z2340,Z3388⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u95 Z1583 95),Z2485,Z3866⟩,⟨(R u71 Z749 71),(R (R Z1842 u44 44) u164 164),Z2760,Z4012⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4133 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1004 84),(R u57 Z2074 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z398 1),(R u84 Z1221 84),Z2370,Z3495⟩,⟨Z598,(R u95 Z1603 95),(R (R Z2567 u58 58) u178 178),Z3930⟩,⟨Z779,Z1867,Z2792,Z4048⟩⟩,⟨⟨⟨Z290,Z4152,Z290,Z290⟩,Z1054,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3294⟩,⟨(R u26 Z457 26),(R u57 Z1254 57),Z2406,Z3641⟩,⟨(R Z649 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123),Z3954⟩,⟨Z803,(R u101 Z1899 101),(R Z2830 u56 56),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,Z883,(R u37 (R u7 Z1962 7) 37),Z2906⟩,⟨(R u71 Z332 71),(R Z1128 u94 94),(R u37 Z2290 37),Z3324⟩,⟨Z525,Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u7 Z714 7),(R (R Z1787 u3 3) u33 33),(R u37 Z2708 37),Z3979⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z940 u3 3) u20 20),Z2052,(R u57 Z3110 57)⟩,⟨(R u71 Z365 71),Z1182,Z2344,Z3424⟩,⟨Z580,(R u95 Z1588 95),(R u57 Z2493 57),Z3902⟩,⟨Z761,Z1849,Z2772,Z4034⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4138 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1018 84),Z2124,(R (R Z3208 u94 94) u125 125)⟩,⟨(R u65 Z418 65),(R u84 Z1225 84),(R Z2378 u106 106),Z3505⟩,⟨(R Z621 u5 5),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z2590 u113 113),Z3939⟩,⟨Z788,(R u37 Z1873 37),Z2796,Z4053⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4157,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1070 u69 69),(R (R Z2220 u105 105) u123 123),Z3304⟩,⟨Z467,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2412,Z3661⟩,⟨Z656,Z1726,(R u60 Z2655 60),Z3959⟩,⟨Z811,(R u37 Z1907 37),Z2837,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z894 84),(R u101 (R u71 Z1988 71) 101),Z2910⟩,⟨(R u7 Z337 7),(R u7 Z1139 7),(R u101 Z2317 101),Z3351⟩,⟨Z535,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2468,Z3757⟩,⟨(R u71 Z733 71),Z1813,(R u37 Z2716 37),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4123,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z948 84),Z2056,(R u57 Z3117 57)⟩,⟨(R u71 Z369 71),(R u84 Z1209 84),Z2349,Z3443⟩,⟨Z588,(R u95 Z1592 95),(R u57 Z2506 57),Z3914⟩,⟨Z770,Z1855,Z2780,Z4039⟩⟩,⟨⟨⟨Z189,Z4142,Z189,Z189⟩,(R u84 Z1022 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1239 26) 57),Z2383,Z3524⟩,⟨Z629,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3945⟩,⟨Z795,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2800,Z4057⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4163 u56 56),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1077,Z2258,(R Z3311 u124 124)⟩,⟨Z493,Z1355,Z2420,Z3668⟩,⟨Z685,Z1732,(R u84 Z2677 84),Z3965⟩,⟨(R u1 Z823 1),(R Z1931 u166 166),Z2850,(R Z4075 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
