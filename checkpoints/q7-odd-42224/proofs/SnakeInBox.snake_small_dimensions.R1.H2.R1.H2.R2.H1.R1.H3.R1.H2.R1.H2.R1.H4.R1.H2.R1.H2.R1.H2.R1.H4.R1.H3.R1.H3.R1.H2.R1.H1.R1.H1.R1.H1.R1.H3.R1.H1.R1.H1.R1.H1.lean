import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (lf 1351139265060642828) (lf 123709622509781) (lf 132507057856721)) (node (node (lf 10403111059) (lf 139649252048936) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 139103053652125) (lf 17114816699)) (node (node (lf 1319069) (lf 136354475212896) (lf 1319069) (lf 1319069)) (lf 140200686117023) (lf 195720318328930) (lf 3244315)) (node (lf 1859747) (lf 100344827939109294114897932) (lf 68726792429613) (lf 3260747))) (node (node (node (lf 9740061028098951421956) (lf 3375485) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11745452199) (lf 6241869907) (lf 2007251)) (node (node (lf 47832447049751) (lf 1736788) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530070) (lf 12913288357382577635358) (lf 210015244730478)) (node (lf 12819095707) (lf 12953575609) (lf 128108608413863) (lf 3375401)) (node (lf 30239724216359) (lf 7583965201) (lf 139104396091565) (lf 3359063))) (node (node (node (lf 148437157003280) (lf 116558433779736) (lf 148437157003280) (lf 148437157003280)) (lf 62126769446957) (lf 53332555817045) (lf 2039929)) (node (node (lf 1261025489527685128) (lf 105565599039546) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1116998273120665752) (lf 53332689952801) (lf 3285391)) (node (lf 53328528777233) (lf 11953940565911115702276) (lf 136905372803241) (lf 3309873)) (node (lf 819750800968704162) (lf 12470404365078758055954) (lf 69826572574767) (lf 3440993))) (node (node (node (lf 11879456905) (lf 136349911810076) (lf 11879456905) (lf 11879456905)) (lf 132504104607917) (lf 105180088500219139439820828) (lf 2056315)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 12953428125) (lf 1013431976446263456) (lf 3260687)) (node (lf 106113677893777) (lf 180325276237832) (lf 16040943787) (lf 3506497)) (node (lf 15637815465) (lf 14564368581) (lf 1974385) (lf 3539303)))) (node (node (node (node (lf 4630585349) (lf 3473779) (lf 4630585349) (lf 4630585349)) (lf 1417357) (lf 123709622509721) (lf 1085498367919390896)) (node (node (lf 14295474323) (lf 116559775957036) (lf 14295474323) (lf 14295474323)) (lf 30239992635415) (lf 9298154428528259072156) (lf 1711436586065690716)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 130307766132933) (lf 3522845)) (node (lf 11611218083) (lf 14832738501) (lf 110016824881924623630434348) (lf 3457357))) (node (node (node (lf 11275534473) (lf 3473789) (lf 11275534473) (lf 11275534473)) (lf 16040583343) (lf 6107586587) (lf 2056371)) (node (node (lf 118207768879251) (lf 1884262) (lf 118207768879251) (lf 118207768879251)) (lf 106115288719529) (lf 140202833862871) (lf 140204578824415)) (node (lf 8191210140627843104918) (lf 106115691389089) (lf 1044962122311188646) (lf 3506473)) (node (lf 56628540137507) (lf 123709085556881) (lf 130307497500845) (lf 3490135))) (node (node (node (lf 11678236816) (lf 92369446043676) (lf 11678236816) (lf 11678236816)) (lf 62125695639569) (lf 51133398294557) (lf 3080313)) (node (node (lf 153933775577096) (lf 131953878499386) (lf 153933775577096) (lf 153933775577096)) (lf 1414197357163397146) (lf 12986944728738600452128) (lf 3416479)) (node (lf 53330676293657) (lf 1630279) (lf 1117024664621465768) (lf 3473719)) (node (lf 162730942472230) (lf 14698602707) (lf 13503584177088541573166) (lf 3539297))) (node (node (node (lf 14027202705) (lf 1376296) (lf 14027202705) (lf 14027202705)) (lf 132503030800529) (lf 139103322218715) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565599924380) (lf 7181475939) (lf 3358995)) (node (lf 123705863905425) (lf 1925325) (lf 68727060930667) (lf 3211591)) (node (lf 58826892337187) (lf 1540282755446358086) (lf 62129722499121) (lf 3178861)))) (node (node (node (node (lf 22541129293829) (lf 3408249) (lf 22541129293829) (lf 22541129293829)) (lf 7449485359) (lf 136903762026649) (lf 1007699)) (node (node (lf 14228357272) (lf 126455380754476) (lf 14228357272) (lf 14228357272)) (lf 170427993604118) (lf 69825498701915) (lf 208915598770268)) (node (node (lf 2080595991) (lf 136355548954736) (lf 2080595991) (lf 2080595991)) (lf 9371810785588751483038) (lf 61029808365607) (lf 3211553)) (node (lf 11544101026) (lf 8707854109071898083468) (lf 132507057873069) (lf 3227987))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (lf 62125695688749) (lf 14832853203) (lf 1126034062429536434)) (node (node (lf 100615985488019) (lf 2080894) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 140202699612319) (lf 140204511707326)) (node (lf 53328528793629) (lf 1613893) (lf 136904835916005) (lf 3326251)) (node (lf 100616656707747) (lf 123159329734800) (lf 9298226494919463764140) (lf 3277149))) (node (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (lf 106114751783085) (lf 53332555767837) (lf 136905641107641)) (node (node (lf 14563877015) (lf 125357211287616) (lf 14563877015) (lf 14563877015)) (lf 12819325083) (lf 123710025212113) (lf 3522821)) (node (lf 106113677910173) (lf 1884359) (lf 7315742763) (lf 3391803)) (node (lf 162730942472200) (lf 1531274456545771588) (lf 140203907735783) (lf 3457381))) (node (node (node (lf 3422740499) (lf 116559507521576) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 123709890928845) (lf 8255266875)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405495) (lf 15504023779) (lf 3326231)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 68726792478765) (lf 3408201)) (node (lf 129205167038635) (lf 122610110881991) (lf 13577312605488510795824) (lf 3309935)))) (node (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (lf 11142328842871013457958) (lf 1117012018962530456) (lf 679987)) (node (node (lf 30238650343447) (lf 139649520484396) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 69825364451415) (lf 1139548161054703836)) (node (lf 10805829783) (lf 21475368992) (lf 1612345298024710182) (lf 3227943)) (node (lf 1368103) (lf 62128917192781) (lf 139104396091621) (lf 3424597))) (node (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 14698569883) (lf 16980549861)) (node (node (lf 963857191877664914) (lf 125356540198966) (lf 963857191877664914) (lf 963857191877664914)) (lf 136902151184537) (lf 1144036915530088606) (lf 3187075)) (node (lf 18143888220177) (lf 5704818693) (lf 136904835915945) (lf 3440943)) (node (lf 127005875314855) (lf 6107603027) (lf 69826572574827) (lf 3318163))) (node (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (lf 132504104607919) (lf 68725718556749) (lf 136905573990584)) (node (node (lf 12416458905) (lf 138551351017536) (lf 12416458905) (lf 12416458905)) (lf 16980123835) (lf 123709622460577) (lf 3178765)) (node (lf 123708011454623) (lf 5436383241) (lf 109412288176133265261609002) (lf 3375425)) (node (lf 15637749927) (lf 121510330785989) (lf 140203773452463) (lf 3408231))) (node (node (node (lf 1237139) (lf 126455112319016) (lf 1237139) (lf 1237139)) (lf 3959840803) (lf 123709890863261) (lf 16980599003)) (node (node (lf 51129505521691) (lf 139652339056726) (lf 51129505521691) (lf 51129505521691)) (lf 106115691372719) (lf 15504007331) (lf 3473689)) (node (lf 10699552943005631823907) (lf 7315497029) (lf 68727060930637) (lf 3539273)) (node (lf 59926672416811) (lf 999917878962176150) (lf 132507192107217) (lf 3441009))))) (node (node (node (node (node (lf 141839281831940) (lf 3359091) (lf 141839281831940) (lf 141839281831940)) (lf 1417387) (lf 136903762043093) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 1409068) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 8265136760400524181660) (lf 16846250171)) (node (node (lf 1286285) (lf 138553498501216) (lf 1286285) (lf 1286285)) (lf 105015911309487) (lf 195719848542276) (lf 3277083)) (node (lf 11476983971) (lf 14027432133) (lf 59930162339885) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 12819226795) (lf 6241869851) (lf 2007219)) (node (node (lf 10256777031044749778962) (lf 1753174) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 828762948696850582) (lf 123710025195735) (lf 210015244730462)) (node (lf 12819095703) (lf 12953575601) (lf 131407143526599) (lf 3408169)) (node (lf 56628003282983) (lf 62128917192721) (lf 132507057627309) (lf 3408215))) (node (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 62125695672337) (lf 68725987057755) (lf 3080313)) (node (node (lf 153933775577110) (lf 116560715481146) (lf 153933775577110) (lf 153933775577110)) (lf 1414162721943142426) (lf 1585320401457348688) (lf 3326211)) (node (lf 53330676293661) (lf 125908377247941) (lf 1117024664621465828) (lf 3359031)) (node (lf 1035923583082487970) (lf 14430150867) (lf 69826438324327) (lf 3473761))) (node (node (node (lf 14026940553) (lf 138548935098396) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 105181121531399715726917660) (lf 8523849851)) (node (node (lf 32437673631771) (lf 126458065109076) (lf 32437673631771) (lf 32437673631771)) (lf 16980123821) (lf 1013430876934635680) (lf 3293455)) (node (lf 123705863938193) (lf 180325276221448) (lf 9224444023324234498218) (lf 3522881)) (node (lf 8560118009301034123400) (lf 9003002018649834406084) (lf 62129856946257) (lf 3359083)))) (node (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (lf 1941677) (lf 136903762043033) (lf 1085498367650955440)) (node (node (lf 14295474329) (lf 117659287601196) (lf 14295474329) (lf 14295474329)) (lf 170427993702438) (lf 9298167940976408625308) (lf 208915598884972)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (lf 140200551833775) (lf 15906709733) (lf 3440927)) (node (lf 15369314467) (lf 15906480325) (lf 110016824868412175078228012) (lf 3178833))) (node (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (lf 1450033) (lf 8255135771) (lf 1859795)) (node (node (lf 100615985504407) (lf 1966192) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 123710025162911) (lf 140204578824383)) (node (lf 1318945) (lf 12953526449) (lf 1071984270166769830) (lf 3522857)) (node (lf 56628540203047) (lf 132505178579089) (lf 139104127393965) (lf 3539287))) (node (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 68725718605853) (lf 3080313)) (node (node (lf 10805780631) (lf 116561118134336) (lf 10805780631) (lf 10805780631)) (lf 11585104749883086422042) (lf 1585320401457250336) (lf 3449251)) (node (lf 53330676293649) (lf 6912925767) (lf 1925227) (lf 3506487)) (node (lf 1333091880732508168) (lf 14430134419) (lf 13503584176538450182190) (lf 3375461))) (node (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 123709890977949) (lf 8523833451)) (node (node (lf 10404369013426366930962) (lf 139652204838996) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 138551351525532) (lf 6778806307) (lf 3211543)) (node (lf 123708011454617) (lf 1925339) (lf 62129722712109) (lf 3227975)) (node (lf 58827831877675) (lf 1540282755446358038) (lf 1657386792662171728) (lf 3309933)))) (node (node (node (node (lf 22541666164741) (lf 3424633) (lf 22541666164741) (lf 22541666164741)) (lf 3154468903) (lf 136904298930329) (lf 1007667)) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 69825498701911) (lf 16980599021)) (node (node (lf 6375596059) (lf 138554572243056) (lf 6375596059) (lf 6375596059)) (lf 1581121) (lf 61029808136231) (lf 3277089)) (node (lf 15302197410) (lf 1712209) (lf 139104127639781) (lf 3277139))) (node (node (node (lf 9887797112474236461060) (lf 3408255) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416622121) (lf 16846135515) (lf 16980582645)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 140202699579551) (lf 140204511576254)) (node (lf 35736342749209) (lf 5704884293) (lf 128108608659625) (lf 3391789)) (node (lf 127004935774371) (lf 131955422757008) (lf 9298240007367613317292) (lf 3211615))) (node (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (lf 132503030849709) (lf 68725987057741) (lf 136904835801273)) (node (node (lf 101715631349911) (lf 126456722931776) (lf 101715631349911) (lf 101715631349911)) (lf 9224227823600260169882) (lf 123710025179297) (lf 3547567)) (node (lf 123705863954589) (lf 5436399685) (lf 7449960547) (lf 3440955)) (node (lf 11879653543) (lf 186923151433810) (lf 132507192058031) (lf 3506533))) (node (node (node (lf 5570224147) (lf 117659019165736) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 139103322218709) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691405487) (lf 15772459235) (lf 3375385)) (node (lf 1335331) (lf 6241787981) (lf 68727060930661) (lf 3424585)) (node (lf 837765199746654370) (lf 122610110881943) (lf 1657386792661942320) (lf 3342703)))) (node (node (node (node (lf 1677860873) (lf 3539321) (lf 1677860873) (lf 1677860873)) (lf 11879702695) (lf 1117015867454570648) (lf 1666398938913718322)) (node (node (lf 47830836387863) (lf 1490998) (lf 47830836387863) (lf 47830836387863)) (lf 105015642742935) (lf 69825364418591) (lf 2089087)) (node (lf 12819112095) (lf 175926222913568) (lf 1612349146650951718) (lf 3260711)) (node (lf 25841275035683) (lf 53331750395921) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 94568470151309) (lf 3539327) (lf 94568470151309) (lf 94568470151309)) (lf 26941055115281) (lf 16846119067) (lf 16980549845)) (node (node (lf 963870386419851410) (lf 126456051843126) (lf 963870386419851410) (lf 963870386419851410)) (lf 136901614182553) (lf 1843297) (lf 3195139)) (node (lf 35736342732825) (lf 6778560517) (lf 136905372803301) (lf 3457327)) (node (lf 100617059360931) (lf 5704933395) (lf 62129856929839) (lf 3342687))) (node (node (node (lf 5436088337) (lf 125354795368476) (lf 5436088337) (lf 5436088337)) (lf 106114751766697) (lf 51132995575837) (lf 1121530463204868280)) (node (node (lf 14563877001) (lf 139650862661696) (lf 14563877001) (lf 14563877001)) (lf 12550774941) (lf 1013431976714764496) (lf 3162383)) (node (lf 88521223381137) (lf 180325276237892) (lf 16040960235) (lf 3408193)) (node (lf 101716705222823) (lf 14832804051) (lf 1080995317913796782) (lf 3424615))) (node (node (node (lf 1269907) (lf 131952670539816) (lf 1269907) (lf 1269907)) (lf 3959840787) (lf 139103322218653) (lf 16980598971)) (node (node (lf 1279072873855819802) (lf 125359358771296) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 106115691372703) (lf 15772442787) (lf 3490073)) (node (lf 1368227) (lf 5167947789) (lf 68727060930605) (lf 3162443)) (node (lf 59926672416781) (lf 972895731106496662) (lf 132507192074449) (lf 3457393))))) (node (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 1450157) (lf 119311441764505) (lf 1085498367919587504)) (node (node (lf 10537345171) (lf 100067101294636) (lf 10537345171) (lf 10537345171)) (lf 12550824083) (lf 9298167940976811344028) (lf 16846119099)) (node (node (lf 1810589) (lf 131956697071716) (lf 1810589) (lf 1810589)) (lf 140200551866551) (lf 1603340847750594628) (lf 3326235)) (node (lf 12013854883) (lf 14832771277) (lf 68726792233005) (lf 3342667))) (node (node (node (lf 10201727113) (lf 3416479) (lf 10201727113) (lf 10201727113)) (lf 12819226791) (lf 6376087635) (lf 2056419)) (node (node (lf 10256777044239291965458) (lf 1835104) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 855785096552431766) (lf 140202833862875) (lf 210015244632158)) (node (lf 14966579351) (lf 12953575585) (lf 1071984270166999238) (lf 3424553)) (node (lf 56628540153895) (lf 12396716473473078755344) (lf 139104127590605) (lf 3424599))) (node (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 35737416572945) (lf 53332555816989) (lf 3080313)) (node (node (lf 153933305790472) (lf 117660227125306) (lf 153933305790472) (lf 153933305790472)) (lf 1414197357163462698) (lf 12986944728738600452128) (lf 3350935)) (node (lf 35736342700049) (lf 14228750533) (lf 1080992019110461608) (lf 3408183)) (node (lf 1035927981531652258) (lf 14698586323) (lf 69826438291503) (lf 3490145))) (node (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 106114751733905) (lf 105181121517887267174711324) (lf 8389615723)) (node (node (lf 32437539397651) (lf 131955623329876) (lf 32437539397651) (lf 32437539397651)) (lf 16980123805) (lf 1859683) (lf 3326223)) (node (lf 123708011454621) (lf 181426532859980) (lf 1941613) (lf 3547567)) (node (lf 32438747504683) (lf 1761367) (lf 62129856946225) (lf 3441003)))) (node (node (node (node (lf 1170973287317045253) (lf 3252619) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 3288719403) (lf 136904298930389) (lf 1085497268139327664)) (node (node (lf 10470228114) (lf 123156845821996) (lf 10470228114) (lf 10470228114)) (lf 170427993702422) (lf 1826911) (lf 208915598884956)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 140200551833759) (lf 9003074085041039229124) (lf 3522847)) (node (lf 15369347235) (lf 15906611405) (lf 132507057873125) (lf 3211601))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (lf 26941189365801) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 118208171548823) (lf 2031736) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184567) (lf 140202833862815) (lf 140203773386943)) (node (lf 18144022470681) (lf 12953526433) (lf 1071983720075411622) (lf 3244331)) (node (lf 10846928735012546469922) (lf 132506252353681) (lf 9298240007368016167084) (lf 3359067))) (node (node (node (lf 2214731789) (lf 1277980) (lf 2214731789) (lf 2214731789)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 136905641238745)) (node (node (lf 10268893321) (lf 117660629778496) (lf 10268893321) (lf 10268893321)) (lf 12819325107) (lf 1585320401323032608) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 179227241136199) (lf 7449976939) (lf 3522871)) (node (lf 162730472685576) (lf 14698569875) (lf 132507192090855) (lf 3391845))) (node (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 139103053766869) (lf 8523833435)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 138550948757660) (lf 7181492323) (lf 3227927)) (node (lf 123708011454609) (lf 15705260236) (lf 68726792478821) (lf 3342663)) (node (lf 58827831861283) (lf 1540278906820018198) (lf 1657386792662171696) (lf 3211631)))) (node (node (node (node (lf 1677795333) (lf 3449251) (lf 1677795333) (lf 1677795333)) (lf 7449468971) (lf 1117015867454570708) (lf 811091)) (node (node (lf 30238247673875) (lf 136350985551916) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 53332690001951) (lf 16980549869)) (node (node (lf 6375596055) (lf 138555109113976) (lf 6375596055) (lf 6375596055)) (lf 175926222913568) (lf 1612349146651181126) (lf 3359011)) (node (lf 15302230178) (lf 6510223437) (lf 130307900350637) (lf 3375445))) (node (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 14967070931) (lf 16712114405)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 106115288604825) (lf 1008928926708973726) (lf 140203706269886)) (node (lf 53328528793625) (lf 6778626117) (lf 136905372803303) (lf 3457325)) (node (lf 100617059377319) (lf 1728595) (lf 1957999) (lf 3244383))) (node (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 53332555702301) (lf 136905574121688)) (node (node (lf 119307817394327) (lf 131954281152576) (lf 119307817394327) (lf 119307817394327)) (lf 12953542829) (lf 123710025113761) (lf 3383707)) (node (lf 106113677910169) (lf 4765294601) (lf 7449960491) (lf 3506491)) (node (lf 12416524455) (lf 186922681647172) (lf 140203907735727) (lf 3539301))) (node (node (node (lf 5570256915) (lf 123156577386536) (lf 5570256915) (lf 5570256915)) (lf 3691405347) (lf 123709890928797) (lf 17114833147)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 15369789603) (lf 3408153)) (node (lf 2886000675) (lf 7315529805) (lf 62129722662989) (lf 3457353)) (node (lf 1053937981860438178) (lf 119311441649815) (lf 1657386792527724592) (lf 3375473)))) (node (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 1794139) (lf 2056437)) (node (node (lf 47832447000599) (lf 1523770) (lf 47832447000599) (lf 47832447000599)) (lf 7010591510958326464662) (lf 12913153249393756520478) (lf 69827243663455)) (node (lf 14966595743) (lf 175926222913568) (lf 131407277777095) (lf 3309863)) (node (lf 30239321546787) (lf 7584096337) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 112161730035853) (lf 94568200896536) (lf 112161730035853) (lf 112161730035853)) (lf 62125695672361) (lf 9224371956933029675162) (lf 16443547861)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (lf 864792845495894168) (lf 53332690051153) (lf 3227907)) (node (lf 53328528777241) (lf 55531042086981) (lf 132506789388457) (lf 3178801)) (node (lf 127005875298467) (lf 6107619411) (lf 69826572574823) (lf 3375457))) (node (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (lf 132503030833321) (lf 68725718556701) (lf 136904768684216)) (node (node (lf 14564139161) (lf 117661971955796) (lf 14564139161) (lf 14564139161)) (lf 16980074669) (lf 1013431976714764448) (lf 3211535)) (node (lf 106113677893785) (lf 1477224662940811272) (lf 16846266603) (lf 3440961)) (node (lf 12416589993) (lf 121510599237829) (lf 1144046262788374702) (lf 3457383))) (node (node (node (lf 1466515) (lf 136350717116456) (lf 1466515) (lf 1466515)) (lf 12550856883) (lf 139103053717709) (lf 17114816747)) (node (node (lf 1279072873855819788) (lf 126458870415456) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 140200686117047) (lf 1876069) (lf 3522841)) (node (lf 1400995) (lf 7315628109) (lf 62129722466349) (lf 3195211)) (node (lf 1351106279510458380) (lf 999917878962077846) (lf 132507192074417) (lf 3482023))))) (node (node (node (node (node (lf 1327250) (lf 3424627) (lf 1327250) (lf 1327250)) (lf 11879686285) (lf 136904298930391) (lf 8892402629997261095088)) (node (node (lf 14295441555) (lf 102266124582956) (lf 14295441555) (lf 14295441555)) (lf 1499191) (lf 9298167940976811278492) (lf 2072701)) (node (node (lf 14832345229) (lf 136354743648356) (lf 14832345229) (lf 14832345229)) (lf 140200551866543) (lf 195720318328900) (lf 3391773)) (node (lf 12013887651) (lf 15906513101) (lf 110016382146554406048989228) (lf 3440973))) (node (node (node (lf 11275468937) (lf 3441021) (lf 11275468937) (lf 11275468937)) (lf 16040452263) (lf 6376087579) (lf 2056403)) (node (node (lf 100615582834835) (lf 1867876) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 123710025195679) (lf 1720444884832075870)) (node (lf 14966841503) (lf 106115691389105) (lf 1071984270166999206) (lf 3457321)) (node (lf 30239724199971) (lf 132506252353741) (lf 139104127590573) (lf 3473751))) (node (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 68725718605909) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 125356808634426) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414197357163462682) (lf 1585320401457348640) (lf 3391749)) (node (lf 53328528744465) (lf 15302492357) (lf 1117020816129425576) (lf 3424567)) (node (lf 1384489) (lf 14295916691) (lf 13503521126143666995246) (lf 3514795))) (node (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 132504104607913) (lf 123709890978005) (lf 8389615707)) (node (node (lf 50031738724379) (lf 136353669906516) (lf 50031738724379) (lf 50031738724379)) (lf 16979959965) (lf 6913040483) (lf 3457297)) (node (lf 106113677861009) (lf 1794253) (lf 62129722712165) (lf 3227973)) (node (lf 32438613270563) (lf 52232641372183) (lf 62129856716849) (lf 3457387)))) (node (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 123709622493337) (lf 1007715)) (node (node (lf 14228357266) (lf 125355869110316) (lf 14228357266) (lf 14228357266)) (lf 1396146124410372118) (lf 53332690034775) (lf 1711436586065690716)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 7084410014100092207262) (lf 1892455) (lf 3178785)) (node (lf 15369347241) (lf 14832738445) (lf 139104396091627) (lf 3195219))) (node (node (node (lf 24740957888517) (lf 3359103) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 14967087323) (lf 1728691)) (node (node (lf 118209782161559) (lf 2064508) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 140202699612375) (lf 140204511707358)) (node (lf 35736342749213) (lf 869299194036617376) (lf 132506789404901) (lf 3309867)) (node (lf 10847144907794660253730) (lf 131956429430988) (lf 8855504637150434525356) (lf 3178845))) (node (node (node (lf 3288473613) (lf 100066027552796) (lf 3288473613) (lf 3288473613)) (lf 91882494649641645491191824) (lf 68725987057749) (lf 136905641238713)) (node (node (lf 12416393367) (lf 123158187999296) (lf 12416393367) (lf 12416393367)) (lf 12819325099) (lf 123710025212121) (lf 3514795)) (node (lf 87046201075363972919820304) (lf 1753287) (lf 7315742819) (lf 3359035)) (node (lf 1333091880732508168) (lf 1744981) (lf 140203907735787) (lf 3424613))) (node (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 139103053766813) (lf 8523833403)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 138551351410844) (lf 6913024035) (lf 3277079)) (node (lf 7084274890716363292816) (lf 1679437) (lf 59930565189677) (lf 3375433)) (node (lf 10994736874783114616866) (lf 1540282755446259734) (lf 13577312605488510795824) (lf 3285391)))) (node (node (node (node (lf 2751537157) (lf 3473785) (lf 2751537157) (lf 2751537157)) (lf 7449468967) (lf 1008925627905638552) (lf 811059)) (node (node (lf 47830433718291) (lf 138550008840236) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091735) (lf 69825498701855) (lf 16980484317)) (node (node (lf 10551960966121102983190) (lf 139654620758136) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 21475369008) (lf 1612349146651181094) (lf 3522851)) (node (lf 15302230184) (lf 7583965261) (lf 139104127639725) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 3473791) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 16846151899) (lf 16712114389)) (node (node (lf 819742003801809042) (lf 123157516910646) (lf 819742003801809042) (lf 819742003801809042)) (lf 136902151184553) (lf 1144037465621479582) (lf 1148555359906676926)) (node (lf 53330676293663) (lf 6778691653) (lf 132506789404841) (lf 3522861)) (node (lf 127005338443943) (lf 5839167571) (lf 62129856929895) (lf 3277151))) (node (node (node (lf 5435957257) (lf 117658213859356) (lf 5435957257) (lf 5435957257)) (lf 132503030849705) (lf 68725987057693) (lf 136905574121656)) (node (node (lf 119307280507017) (lf 136352327729216) (lf 119307280507017) (lf 119307280507017)) (lf 12953542813) (lf 123709890961617) (lf 3178761)) (node (lf 123705863954585) (lf 5436399625) (lf 7181459499) (lf 3350935)) (node (lf 11342766217) (lf 186923151433796) (lf 140203773485287) (lf 3359079))) (node (node (node (lf 10109185075051814371347) (lf 125355600674856) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 3691405331) (lf 139103322218701) (lf 16980599019)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 140200686117051) (lf 15772475619) (lf 3424537)) (node (lf 3422871587) (lf 6241755205) (lf 62129722662957) (lf 3490121)) (node (lf 1417261) (lf 999917878962176198) (lf 132507192107241) (lf 3408241)))) (node (node (node (node (lf 2751668233) (lf 3219847) (lf 2751668233) (lf 2751668233)) (lf 16040468655) (lf 6376104027) (lf 2007267)) (node (node (lf 47832446984211) (lf 1572928) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530086) (lf 12913288357932669026334) (lf 1720444884832075870)) (node (lf 10671579287) (lf 175926222913568) (lf 131407277777063) (lf 3326247)) (node (lf 56627600613411) (lf 6510223377) (lf 139104396091597) (lf 3539285))) (node (node (node (lf 253969) (lf 1245208) (lf 253969) (lf 253969)) (lf 35737416605713) (lf 1810525) (lf 1135043461982748884)) (node (node (lf 18143619768329) (lf 138550679928886) (lf 18143619768329) (lf 18143619768329)) (lf 1116994424628641944) (lf 53332690051105) (lf 3252619)) (node (lf 35736342732817) (lf 55531042021381) (lf 136904835899561) (lf 3260721)) (node (lf 127005875364007) (lf 5839151123) (lf 62129856897071) (lf 3408225))) (node (node (node (lf 82209907429036952849055752) (lf 131951865233436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 68725718491165) (lf 1121530463204868280)) (node (node (lf 7969822190145161576584) (lf 123159530176596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980074653) (lf 1013431976714698912) (lf 3244303)) (node (lf 123705863938201) (lf 180324605132808) (lf 16846282987) (lf 3473729)) (node (lf 11879653513) (lf 14832836821) (lf 1144045712696983726) (lf 3506535))) (node (node (node (lf 1728659) (lf 138549740404776) (lf 1728659) (lf 1728659)) (lf 12282388643) (lf 139103053717661) (lf 17114816731)) (node (node (lf 10805813403) (lf 131956428636256) (lf 10805813403) (lf 10805813403)) (lf 140200686117039) (lf 1603340847750594628) (lf 3195163)) (node (lf 1466531) (lf 7315496973) (lf 68726792429645) (lf 3244363)) (node (lf 1351139265060642858) (lf 999917328870719638) (lf 132507191877809) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf62b9868a8def205437b46d38da61bf258ac24114591b7636e804093b327641464b1387061832588c34b161f139c28a4b0d857225b2585c2bb12d92c2611c8a2c960f0cc41af4b058c4e1874271838307c528ce3ae874715611c9e51987268d9b1b343934b0392d21922580c80f0c912bfe0dc829e95fb050c5164afb8c3a195a57cc3b70c9227c41e94af792b20742392c8150e4925664ac872495eb007c0e84af3873a1332578c199069214a2577c50315db28641ea4aeb81660a8a3bfc77f06c92ba609d831895cf091c00f81d101921c9c3fe86f8931f263c3cb4ae5940a1c8a571c4e709fd2b8605783fa95bf0cdc2834add8332072256dc33715b3140c30a83d495af11445684ad58cea22c2569c33712fd2b4619b83d6959f102c32c4acd827a2b2e00f80c895930acc2098658958f06c414f47818f621b061b286c10f012b1600f864b15872afc0624ac18c96030c55fc819157b1f1c37d494b8c721894279894b0d312aee06183151573256437b4ab78c6a102c4f24ab5873a0d82559c0af05452ac60d2828a955f19a43458aad92e60c5a555c5010c1e1a2a554c1a503912a9e30989e6954b14c42934aa3834a0732550c6350a76195a54fc149139e1a2a3d0c8310f412a760b38265056a0cba54dc11d00ca012254cc62715310d0e1a183e295330f8c33b8679152f0d0c1b64a958b9e163c3014a9389460f241fb4a9181560122547c3c507c52a364af88209517095c0244a898b1a13cc2864a87837214a2542c6250d612a0e135825900912a0601e806a94ff1a243bdc61107a51ae635c877b06c929f640f86ba94f70e8c2fa4a798cc61a2a53bc54d14eb154c27f4a73876e0faa538c35f00ae0d6a537c61907a929b633782c494d7184c3514a69904e1e6640a879894cf184c3464a65844a078a531c5bd0bd529863be836494bf09cc16346c98d921e5c1ea4a5d860e0c240244a5b89521aca52cc2db1105295e37883650d8b1b143c242f58aee229a179c2f305e9295624986a2905f0c1415046d58daa20bc351429d836a0c0c14e4a538cee19e41b64a5185ca22ba527c2ff06020122526c17b03c5276e22784cc8faf276c3eb4a4b85e20a82524c1b50091291e3198654948b13c42864707904a1c1a521c565087e1a62520c25d0b42183251fc30d054128f61c583890d3128ee209865e947319d434c4a3785ba232251ac6350cb528ce36688169463198c2c0868a945f259428c4a2d8ec60c7a515c6690d1928a6308868c944f063c453473584021cd43454a258ffa20a2511c1b104fe0a8a510c4e70a05287e17e86b0943b139c2818a1b925e190a17ac2f50091197e319865e94331f443fe879a942f06d417c82a4942b06c413f829c94271f1c4154a11843a283e08d8048941b09540da81e28e131b4c384473590521ff439a492f925e1f32505c255009128262fa8507140f1fdc502c8250f99280e0438a018316001a4ffc1e302f606524fec4cd0d971b2c3e049fb8cc61a824bfc3b707a91d8e3b1897f0c8927e637586ff903e1bfa399c8250e6527de26689c7938e1e5a4fac9f10c9125de4bb87cc93e7001404749f1929a20424f7c18f110527b615a889e93d70aec45647cf902a1f3a4f4c2670c091c6e3f7871a93cf26fc18b49e58a6219524f1c69f13c326d43de49df92be1c824eec4030cb1276e41887f493b3030c3a1c74310621bca4ebc04106ca1b7440f877c93ab0a7c15181230171274e29d865493a314c432b49cf92e60c7a4e6c7610f8b1f1c3e249cb8822196a4e4c4c71047208c4e3c8250f7d27161e183fa938725c43fb49c1936a1fd24dfc6a1132f265c41749a38ec6268c35149bd87d61e8436a86f3018526ee39081c88fb720543ed474d8da61d324dcc4510286131a4dbc143063526d6418882e93671f6c40a88349363205440949af8fae145a4d6c4f10a66149a4d5c963101d26a608f8081016d269e09d831e934b123434f49a38da620ea4d0c4f10a4d267e41a8747902a1d1a4cec3eb133720d44ccc8150f49265e4188758932b11e44c9c46b06d926461e183f6931f209437a48038c361a3440188311041263622e868c927f0bf449f498b9006186a4c4c22b0391261e1338155065d261628b8617051d260e21f86888edb1db4372c0410d8a1b924c0c457098d25fe369881a927f0ad418082670092008c49f479d82920c62367c6cf0f3925f6233897b88e20db24bcc973063125de412875a92eb052418c868d12e71d6c4b8c825104525be159896d882218dc32c496b875a137a4b4c95f101d259e1e6863092cb1f2c4b1c8310fad25863ac895f90621d0a4aec5410cad256e18c881312b320543ae495781fa03ec01780e501c6255600180410d76207c36e46bf80061af635f86bc92a71ff43e849518da61d8a4a7c47d06d925364128796929711a423b836c9293010c022830e928f139c280494580060d9435e880d0efd250e239869889130dac24449419022191a49fc1e302f6071249ec6690d1524ee1d682690c1524e627389378c8a204436487cd0a0124d634589338c8a24c6411892f904a204239ec041049a1b6c40e873c925b19f4495c67f06d924a60b181530091249e29b81b903c524960d285171247185c14549218142125448fc3eb0c320a3248ec39908aa133248dc445091e131a48cc241062d) (ReplayFast.packedGroup 6 0x2fb609d8beb95d21d745f3c6f715952ad600f8ab48d8700bc19c80170d852cf60d08b3c903f2274426881f17cd205600f881497d312343594be79146101c452801f027a114406486f30dea1be44af87070d9a03f401688090fce255a5f2c14916652d1e0f28954967b06745974a618c6622ba49fc33907ad20c63a5878907d9000e001881f813a207c3798825803e031240fc27312be2c7240ec6b311611db6228813d159a0e7437b8b3c8007007c3b6813d025a04e445284e30006205606286f312be2f8a405c23d0be9000e1c980031015203639287f89017007c390876f10120d8c19c8b2f034208b40e74003803e09cc4af874f0fce2ac421583610ef21dc4395894d1012000c017833900191db600f80c90de61bd437c86f712be1d3c4a686cd0f821db44528451099a0f5c1cf83391012000c5f14809833a07323b6c01f01921be4379895f0dee138c26e8393091a20243b680e30db5202600f80990edb09cc3f38ab10eea0d84215823b005a017a215c76d06990b0e12085f4800702541398003165e079416182c50856184433883d308b61e12403cab90191201631987fd8a6a19523fdc04304dd1f9e13981a105151f961d684e28fc708dc2b489d68fbb0eb430647c78dca1eea3dcc5d709ee158a3d6c68508791ea631e84f30c611e4e1428283000d1e4627487ee8f1f0bfc49f47578cf22d1a001c75700051c7e3ab871e8e0b1d5c38246f18eae1bc21b2c7b906c901063dc8040878320341e04719901a1c62376c80d0dd91dae406876a8dd3207c3744765903e298235dc81f0d751b4640e86d082f31d940bc41178eca045a006c76500191cae3b2872a8e6f1d9439b4739902a1ce23b9c8150ee51c5e41287168d8720943614751904a1d423c4c7c70f511dde3e387768e1b1ff438646e78ffa1b9a371c7fd0dc5017e3fe805e8f0f1ff43fd47838ffa1f723bac7fd0ee91c564188714885b20c421646df90621b7a03bc83100ed186e404861a8e77202c30d4739900e186a38bc8050c3515663f285588e2b1f8c2ac470d8fce1562216c7ad08590f063c883c08e171e4c1e046e98f1e0f021c0c78707011b9e3c4838086cb1e0c1b242198e720862371c73b043105e638b81788dbf1c540bc41178e1a045a36dc70b022d01de374807680bf1b9c02f40418dc60102368c6db00811b1e36f8040801b1b4400646c38d8e0032001c6c300052ce61998b38974f0abc5d34b0588e22c124c3c2b5130d2d1e1e28b46853b09f414e4be384e60a32506c2a914192dde29b8b76964b0adc59249e58c6a27924eec63713b9274631a89d097c30bf41974bdf8b7a2f76273851697b712a426e4bd9876e2f5e04e83ea8dc31b840204a7d800629f437546bb8d76000a5eac751104a20ca5e9c33706bd2f4619b835a8e9f20c43a74a1180ca28425e7c6250a4d262e24686d48fdf20c44c5477d84c6094c02442cb81d20b2a35ec0e900061af4380473f86ca171c3be881f0fd91cc64da880e8e271cfc3f787128d8b07bc1b286c50e612f3605a82a0979718a43594433886610bc3594b97972e1acc0da8bc98c520a7a5e3c5d50c112f1605783fc9787198c32289310d112f061c2838d0c1106160c28630977f126c24c89d6977b1744302470f8e1e01025ddc4c306a60fa2387c6db103a1c3a5dcc5d70d612ede2da85f2976b06942de851a8dc31fbc3704bb387ce1462542c5d1150a2d825d8c5a30c112ebe21f8b80932b265442849af906226ba5d6c093051d2eae331868c975302a41fc4813812629ca3cbc6431026204440a8825104e1e5c3bd868c974f0a8414f80ab14912e965c7838f00792e8e0da829e96532ca43464ba18b6a1a82218c431085e0fda5cfc09307d52e761db83d297370bec17c804897332a0c3044a0b84ca282a5cbc6b50d6618a42af829f0372176a5cac30b061a01225c9c7a1101d2e464998690971f008c035448986d212225c6c8131022205441288270f2e2e2e3468b898c220f425c3c3b707d92e161ce85f4970706dc2ec8526891713c4292448589160d9c2424b818cc62dfe499868c96fb024c1fc4b7b89e22d825bcc093091a0fe25bbc61f036e174c2934a878c3e2a1a5bac3bd091e0fa25b9c6630d451f364098811102a209441387cd15552dc630a83e88ecf20343b34b6f813a03125b3c82516cd2db640988150ff12dae414869096d3024c1f64b678f2e2cd25b2c81116c720943e6850696c317442924b5f86960d6c1f487a10edd1e9626386cb8d961e925aec59f0d31285e1548a1696b70fec1fe83c9096d2d6658e8743018d2d5e4b1872096ab150432e4b5392a20c625a8c669169f115c34647858f0a0d924b0cb1d12c20c625a6c2bd0cb92d2e2738aa915ca14025a4c2b70cbd2d1e236843c968b0e7c1b04a0f85460a841128a0e968715cc49a4b4192b6191a59fcb3514d21a324fec39d0c9627f44094b3d8f82133259dc3b7066e0f5450c84fe96730ce459b85190a2a06a42db8944966f13b42778944966b113c1e94b3384e60c54598c96116392cbe04c809512a92cb63cb835f104a1dc2595c19905452b8e19b8ae2965329a41e94b27880e1962592c61d12b92c8e3458b21938617d258fc1b113a92c7604e828c96370d2c28c4b1984be09440244b178fa213fa512c13d0999284e34487d1944a1f4237dca130df5)) (q (ReplayFast.packedGroup 6 0x19f43574ced8efe33ae27586be85971d3c370870305961fbc13d80e905910b2e30c83bb059533a6502894d067e2b62673c54d13ad339622e8ce391060b84426474184e62ac2127c741049d161e2c387eb86ca1faa670c3b907a1337e1228145063d337611585ec99b704d404c80c68f03007c1af44618f02118266cc2fd0541335e08882c699ab11642bc868899a713ac2804003800621a2668c24110cd333e00d80c8999b06740e44b3d85162cf41464cc18c2219c433987af0f09000e00188ae997b15540f74add95ba149a001c00311412e6624686a2800720fc0018b99113932e631c85990d312e6665c8cc10c8e206c3698951101e26d43378641115632f44268ae9113e33244538cc30c721a645298acd114a0e9c26f84e3091a106434f84ab0b6a2e62665c3a709bd3326323881115b725345028ada998f006409c80c8998b16941b64cc3915616644534ca18b423282660ccb915aa192c408894d140a330434c8639197d330632588ab102228144a68599197f2b6c453488f912616644474cbd85ca0b9c44f8cbb97ea220a65cc64b10361cac656889f05c6220c65bc23d15e932d65ec88a29967220c2d5859706d91b6e59786dd092e04d436d4cb18032051406443998bea0e641d186dc995f050c18c4cad848e32ae3228ca99036329e4a8831688c71ebc2314ca5803e0732651c441098d32862d38904993f085c2f94c91802607423d7c3d306ee0f52231c6c10f62118a224cc910da21b843d787b7093a0edc4bf83d306ee118a216c3b901ce1124648842c993b091c5164c9b82660c6264cc233062d32363378c8b191a030a64bc84d192b0b9c4414c93826604540614c918772107c1e94c8f8da60b94566884c94fb0edc1dd8a7d0149323633781150d45322e08786a299131c3c0a74c878cde30a624b86a2873317d42f683991851321633785c10d41320e1ea833f0d75000e0018868990316d42934c7f906e1e0c28a471b8cde09cc18c875912be1d3c4da8be3051629b41638c470d461a8404a8099042e05d421380e9035e1c6c3814c7d87aa0ccc3b24003800622ba63dc24702922f9c18f4c2b827a11441ce8c2a8007000c4564c798b7a1a7a63bc4e90a0131d604980c298e70ee422083d298e316e42b385ec98df0384246843c98db27042f640038006228262ac48d07d5313e1568656987b025c35f426d989e0fea060c3490b6a1492001c003107e18cc060889d113622ac136889f055a2a8417286590cae229c42685351152007c19b84e70a061f4c3bb86cf06be0f5c1a584511146279e20388a484db22ac13688a3076e279c29d8535114e22a400f833706960d7c364877093cf18cc45589e7114e30f4441823911460edc00f833703a21b243914c3d85ce2fba4f3c5990d32189433086770cf22b54286836d0706180c30685b50456279a136c63304da14ec453801f187a220c2d082e70d32213433b867906fe0db445283a718a909b63198655080e22940a4801f04da229c1bf884d05ce220c61ec23915ee0c5a1bfc45106fe2b32136c3130b321a6431286610cee19e456a850d06da0dbc1c183190c0618343ac85b50456081410f874f136a2a9c352888304da0b1424b8491009607940f589d6981b0d7c2818aed940a1dc252bc7d50a050dfe37a82f5929a2b42060c003107e18cc636889b113e227460682ad1106196432b823d05ca213406088a3076e105c00f837f115214c417a8a57114d0dfe1db834b06fe2bb42f685f30aca0e4c34c84df0cc230f456a4aed8b6a16f44588ad5143d03061f284070182229252bc33715da2b7a1bfc34b0fea1fe43d0877307d230c41b040c1827a114400f839d099a1f243e187090da61e1c07d80fd018217d42f9806f01c6039c1bf80a50a9a295a636c83f18d7091c6308c698eba1c9457a4c6785ce2132632c5a50b260db2631c28104fe001a630c247062d317e04980c498bb156c2ed4c5b83320a7c151812318b301e405c4c57829204ec42c4c55880e138a629c94d07ad31463698aca940f281c2f64c4f816a12dc1fb4c2b985617ca626c7c50ffd312e22883d2989319bc52a49a393460c5a623c66f18490a66294829907f5311652a88b49887149429482270bb931062928227187f05ec0e04c3d891a30ee34f899b07d1282611e8577073a282261cc21f0bb530de220844d0f0930d63378c33862e265c6124c31891a30be1c984de985b0e7c1ca8c1498571ffc3e284cc985316e43b24c2789e21dd43c385f50be615942da850d0a4a0cc41a4835a984b16f43504003800622ba611c7730ff130860d28c1f89ce146260ec7731069000e001889c98370e4c2fa4003800622b260cc639120d305e1718894982b124424b89d697e300640a380c8898313042fa400397e2000c41f4c1383ce13bc36f423b847600b4100481f87760f4a001cc0d113e220c45082e5109a207c0014c1185ca2132607c72b0ef13036171889e9817267c3504c0986421ac25f8c8ad17e222ba603c57715bd301631286ae980701043f885c697f31dd437c4bf197f20b9c5f84c018732275a5ffc34907f92fe6530889d107e09cc5fc888317ea1d643ae895f0dee2c74451840717f622925fec5350cad2fee0a48aca97cf1d740a48be697f30c4c1438bf7857a19625fac239062d2fce55889df03912fc641f8bef909a) (ReplayFast.packedGroup 6 0x308c1b14e718b22168c1b64e6f8e560732700ce0116c139b64b887229cd718dc4e54aed89fe2bb41ad4e4b8cce2dd4725868c9cd31a4430a8b169ccf254c7164e658a7e28d2731c44f0d19398622784c29cbf110c72ec6670d19396e346868b06fa110c3bf4e598bea395e65388009cab1f64531c94d07a1270e33186891386298a729c72b039136f62988dbc9ca314c451a4de3848a378a727c53b0cb938462de8e109c9b28cc2de8247154d392e4b887a29c1338242614e49892a123c4eb4e478f061e6a6a0c963091a3502722c60f09fd390e11e8b209c83007c57b4e3f8562257271ec47509b938ee17e8a830bfa287c35a8e398c52049451f4bcb823204745e54e378c6a0ac471ac53f0cad2c8659086909c6715ec3484e31856214e45438db89c5f183c3444e2d866e2882715c7cf104e29e2714c33707a9389e36783d29c4b16fc2f94e218ad23882711c2370fc6275c710c6650d15387e2e085b913ad38763e28df0939327243464ab986322ae40634e1b873a298a70cc13d1301385e29c852a9a3334641b14da99b521efa411c8230d21385621f83e29bff15cc6ff4e13803a0e847068c230be5384661289b30a35383e1a585bf1b6d2cfe1db844f167d38361a583609c171a2441184c29c131b2c1f44b118b7a2c42703c97914f12f2e5e582a09c0b09fc0de82a69c0736041f74e018c3e19526ffc83312e229e26fec3fb1bfa0fda4e0c6a5138236b26fec1251bf701e405b4df9984a183c28a43998eba1f043fc8835063a1a9452a8137029617042dc866d13ae0e641d1837d098537de3a587470f1220d46e049cd939a132a5adc3fd07f62d6c3178127179926761518093133a1a926fac4f10c660da42c98df3868a1432019c6d10db200ca6f8c39d099537be3ac831c9bdb0c746ba85f09bd7201c18e4d1b8b8208dc68d86a4938f271c1e84b2b84e22caa6eec66b1bb937a61db83e89bcf063c4434de586b614544b1876e9bc7052c18f4de187860f8a6efc5bd184a1a943358c149bbb19b44eb4ddb89263054215833506b5376604983fc9baf368c4194dd587d2374e30a85149ba313dc3184c0198c60a8a1d1c3a31801373e04e8b1d0c320faa6e6c6150a09372e4b185149b9314ec28683831b8f1834301821f0bbd37163ce87591b871e844da8dc187d6184452a4dbf8c322cf26dec4f1188331042944da589ce36926ddc34b0a2936e629c86569b6f369c2f94db58d5e12342658db3939a0c726d8c48d0d5d36be2da8dad873a17ca6d5c5770bd936a64a683d29b4f1f5c28a4da58f46368e50285029a7714543ef87db0f1220d41f486111a7536862f285009b3f11446cec3b707a60fa46cdc94d0f45366650c83d09b2f14241c583469b2b136c6c9c11d0971364609d83d31b1f263c0614a33848e28cc18b4d8d881a19626c5cd750bd9362613f829e9b0f257c5584d8590361b4c5664d83827a030a5d8c34b176136063c487de8f871dd43e14d7f848e2bd26becd75063d35066a086ae9af713c42944af795ee0c7a6bccad5197135de09b83189aeb1e1c3af4d73880626426b8c225044e1ac26b7ca190a0d07d611081f49a3b2c7468e8bd883eb060c0fa4a8b84d22a2a6b6c6550a6a0d426b5c2ad0cb12b664a68a0515b135a620384a907ee0ff4310862707962c9c52d82b1024602da6b3c33709ce0d2c59d897f0f2a1e6c4b187750a2a178c1ad4d6582762b9a618c3b706962e741b083e9087e30c2525c27d1495358e28785449ac3123409584dc9abf02740614d5d8f061d226adc34707c5004e00980c89ab3184c3504d5785562e6c548c29f054206fc5484c778ade31da6aac3bd077e25126a9c281000d354604d809712a9353e13a82770d752ec65d886170c2a2ac468e83e89763069428c87e10fbe1d343c48ab10c320fa2131c26307562ec26a6c4a91321273e4e786909a971acc31383f69a931a7c4e085ea96d7254c5b54d4794f2270c2f64d45834a073a6a1c34b06be0d8419883930a1a180c2728d418b6a145269fcd330b0234f64a988290d1534ee249869e953f15cc54f4d39889e1a34413879915a134de1568c4f0c460a8269ac01f154534ce2c085009a6314a42928227038134be20386549a5b0f544c780c49a5713fc30a83d09a530b1c0378d27858a0b1c2a880e90e0a1e12692c13b1595348e1dc844719fe1a32690c40717b5347e2bd823d164534763c4874a9a3727042f949e393c6130a681cd030d1134663ba879a9a2f091c4d349db8746051c4ed4d1581c604b407d4d138d120d8c688c773104d343e2b983370d1634364138d0b8f9e141a684c44f12e9341e1398ab1133e311a54fc669048e2a7a682c45d1701340e413879907ad3406398864699ff209c3cc83d099fb113c5bf401980322272165c48d16e5006641f88a100060b2c189864b102225c4388884d0a9e192c40889710cd21a3422c8447089e1a2c38885710031153e170888285972284334864b101e206c408895112e21c44346868b113e111c22c8cdf1932326c4eb854f0aa20b2a67dc7310d45053e0868115098d042e08583188033192c40d86d30e562b2c0a7805900320742679c21704220722388c6691319042e08582c6829f1d94565871119e6053a67cc2110e7d33de27484fe99eb09cc04c828c99e72b140868aca99e3185428c4cef8b9e))) (q (q (ReplayFast.packedGroup 6 0x3eb61a883fe9f570cdc6e64fa9889e0f5a39ac5810e693e9e4d886428fe301043f84fa58b023e8e19b8f2697530f2c5d44fa18dc21bbc0524f9f8afe114c3484f9d8cc63b8453c868d0afe3e6e22189d69f33115c0a1849313c13e5e22e83b716513e5629585250c4a13e450f8ec903813e4e2cd858d06d93e4615582a08e1f1c3c0a647438e860a327c7c1d10aee3e365728ade9f17139c0d285190fc21f6c3a688351f1329ac5584f878ba20d427bdc01f0e562a8a640c199190107c60f885910b9a158a3d6c41305762d52076c0ed0f593bc631a8c4e9dd72b54712c63b08da1a62709c2491c2537262cd8dc89777006c7bd482b8a7238922d9c44f0cc61a3441087a1076e124c413879907a220ac3e28bba8b5b16b41b485b28733124c1cc4e238496388a506c6351419372631a8dc8885b19cc2164e2585623bc25e5c2351c490c361868bca9a47199c6914c1384f2304a75fc2b11dd52a1e1588a869c0314d47004ca18b323afa447cca1111d1ee633e87b89f0b2c7439dc74d0e75364622e8d909f0701e406f4f8195de242a7bfc4e7076e0d2c19b85191c8f391c1ea4aef876e139c19b8aee9efb298c3b84f7b873e051c1b08bf997f2031a7bcc08914012d2629f8b489b0702746c14f77873a0d6a546c66915193dd60d28e909ee709240e44f718086008c7b7c0bb01bd3db63dd849e9ed734ec4514f6987060eca6e9c7a112c6374c1f64f67837235227b2c1b1000d2b1e0dc829f158e354a7b1c2f104fa0a7a7b0c43f0985305e60b89149ebf06240034f5d8112001a7adc5731c1715dc6edcf4d115d35ee2288c109a9314cc6bd4829873a198c2b986891c16209c414882b092e1dcc3c387c50bd613342dc85c1028e376a621c6630ae6114c2218e1f1a912836278852518860da42ad8df2804b01140128a0c979b2e6c5e68048860709f40da8303053d3d6612089ee9eaf01e40034f5591063d4e0c680069a3334641e84f5188ae338a7a7c4931be13d3617188829e9715dc4a34f498af627ba69dc5bd1a7527de09e845113ee2b5a7a3c4f90366149a58fc005163d1c560f587149e8b0f2c05983fe9d6718dc7594ef183723bc4293861f0cb53d0e1cf814b09991b2e36583ee9e83139c58d4f3f9dc2396a79ec39f06c53cee19a833b12893ce62498a550c220fa2718c2a302460a7a1fac3f51c613cde331869e9e6b0c1435845598b6e07ac2ac4f33866e0e7468c8ad09e631e243e94f2f87de36c62da8db09e5b0d2c04e8e030a293cae14080b89e530e7478f4f278d1e209c3cc87cf1a553c965b085d1069e3c8e1f886ae9e4311ac21e4da79b4e17aa5b5c44f16d62b8a71ac6351c69208e22b814310452e2e4a6897117153c7e09e84571047208c2664f1d836a0c2c14f4f099b020fb269ec5731a7a3c2258fc27f163d2b1e13f8ac699e333c41f647d78fae17b278dc6570c3a1aca78cc2df1099047e2bd8a788103020408f4f178b8a1a8278ac2df11390fd60dc83f49b53050c2288da89e272334120888a9c5715cc7158f089e230b5c44e4f0f8c66195a786c2ff1e1717543584f098ae6251a783cc290db936a66d484c69e0b15943064eff8ae6198c77f4f0392e21c42058c28101613bfe77f868881632e6c05880489e030124527832f023a1aca77fc5bd1042258c5ee4efd84e60a4a058c0b105413bee31b88a0823f047c05c4ef9894a19fc3594ef789ee17342964a8d84e62ac4546868c9deb09fc0de82a29de7009c06f4eef88ba2e720c9c00503252a1e6dc86230a7206e4543865d07eb0a8c1fa834e8a47148c77749c98286198c22b89c8969f198c5a74dc589263712575c28115d53bc60dc85391c2e149c1fa862d05453bbe0dc85390a523bb627c8006938f271c2614eeb8a722a1c32d4d3b8696124c69d860f1877185461d4cfb99f6191a774c3c3080218ec2398d5a9dcf167c2c7836c9dcb1a141b64ee3879a01ec21e4ee18cca15b43454dcd9b9a0f5276fc617126d3b762228491098d3b6e1ce84c299db13a46764ed9856a095613282551736012476bc0ab05493b5605784051389260624689809cbb112c72e4ed38c261a2a768c4450922130a767c1c90e4e1922766c573126319144988a789d9715dc4434ec98bb20bfc3584ec7855e02ac06f4ec582560c7a761c7190d8d250e31d89429d83084410785169d7f14bc75ec4f11d7718e42864eb982c205440244b7b8a5e2dea722ce450d153ade25486ae9d6b174435781270d61015e02b805309953ace201865a9d6309743024eaf8cca15c43454ead82920c7a755c4071ad23aa632a8ea78a720d426c6c6371b193a96095832e966b15cc53c4a2992e225342278a2916693a8e5b98ea1932e1e7274fc45313ad1f8e12585790fc53a7629c8e9b86a239ea74cc7b3093d3a5e37980c49d2b06840ce8954816f049405b4e938e460732748c09d06963a441f686190c2a0a3c6ae85189d231eac3d3874d0f060a3c747c6170a313a3629a8e7e9d1712a41fb83fd0c4e0f2c05b81230d653a2619b8da51ced39be73787e09d0f1bd44a68b9c9d0705247414e85878637f2741c44f098d3a06369883a9cff17445428b610a5613e411281c09cfb18641f649e18d4627842634e7b8786100c6fe4e798d42267c1484e77813a39d61a58b8698db31b43504e73839e277c1484c238bea) (ReplayFast.packedGroup 6 0x22bc323880f136a437446d88a2a1bb22bc20290db99fa228265dccbb113d43662288af8997732ec452501990321f1440d8951063a4064119834b0e7d0e6612383989977192c40d895119760b9c86bccaf1099435611488d4a02f08e418f48c1a1a62c04466849303721e844da8a550c2219bc1f59017118118b631688a4a18f37c46e0cfa70f8118b631690c7055e06e445890d31146124c6e050d3855e06e40578aeb1dea001a6e0c6431b82203a80ac4930f4226d45398c490126405444e50c7913e431c45250d1825e04fc3634de9892637a2863d0c70c5a433e42690cd82862d02865c3891201431e31690c72196433416d88b110d222bc44186470cc62e044078b09097e1b52866c8b1113a2284864c647080a4322865d0830c594326451880f136a3122863c62d210622c4862ccfd115d420e1738cbb8c8e206c4a88cbb10d13e6625b83fe99fb198c67e4901868a328243bc6631f3118b643b81b9055e148c48088d7122e420c20288f5069e124c3168911011621840a18df10f7a37063d089b51892227480a80931b8118b615781b90a6e14a431682a31c62035c84b50838a460abc0dc90830829148e15781b91f7614e42914877941e22b4159841110ee229444f88b11146228442684930286114426387bd0f9226d44a888db115e42f4861cfc506353fee3318f9690c723dc4748ffb10c521de2088fbb056622944588869114622842d988af05ce42f444188ab141a2824453486790e621c443f82e705be42f4433889d10f6283462488771066281460350c183ee064285fc33714c528362988a0ca17b18cc5fe4d29a11a06424cbccaf132e3122507c40b1159056e0ad8a0e99af335c6944dd18cee3742846c4f9211940f631d903ca16f42dc35950bb803a0d8285cc4b30d693b660dc8ed8977319f45dc50b78966012285ac3ab04d61832859c1b91db2078a858c087000d42be0b38155009142b635783f10a493ac629b8eb0a15719fc25786aea1531dc41ad50a7836e0122852c2bb0816197258bc573162d428e11b8316a14318d44e9509f830e158a067c0cf138902b6056830ea13b16d4842509b8cea1ac284cc1b92129425e5458926a12b0abc60050938c0642460348604a11f022c473508d837a14a25d3cb95174d422e3d48a96a113123435a5087869e2dea548cb95152142161238daca10702bc60045238a5214ac31682a3014e148a7e4c54d19f114867e4852115c142060428006a0ff14d432e507d881641f43118658a0fb102c0578fc90cba14845ad507b9dc233e283cc0af06a22d6a83bcef906d941d633a86ae979f174429b8bcea0e714dc2e8852a979f2f3c75b50718bae13dc29649f9822227e2837c4f118c618c2836c37706b541ae2008a971bc141a662f83fea0c718e423b9062a0cf0e4c30450658c7a11f4831c5a5147141862e7836ca0bf174475b482f84fa20ba44bc4a90786100423983f909ba01e444b505d80f2023282dc2470e4d41663698bfaa073101c81c5057972a1acc35884b320ab17540245053880e12a41a883f6a0a314d41a78b60a09f17dc50f5049887e4122826c0830879412e19086b2a093159451c504784823ab2822c5d10a4d410e00f81cea0830a5c4e2503f8dea031281ec473205d07560ea8d48901b20340e7503b87ba1434279836ca07312a41fb5037878a0db24e6c149139a0c6281aca850ba20a54295503390ce0b9c42445098a121a6205bc0b707ed40c6266841f094140be1f18a3d068d40b64a984fea0570b7444250298c6634ba813c6330cb14096031806903c53afe1a78ebea04714e48095021886e18c20f8c4f70d0607c2076c46b079203b24fcc06f01d227e4052501f8c6a14ec697501d95ca140a44bc1010119223e44788970b3a244a80dc4f703e1406626383730995405e049901584fa0a8a1fac2b11b72197431183f4939714e415d89ca9bef124c6fb50138562196a7facff506393d2e5028f4aa0230ccc1e8500f86963dda386c5b90e1940364b88baa93870e7422789c29a8f09042bd8d46a0170d2c1f44d3d8cd234f2804c5790d21401e7818810a00b15e4801c45f0d210a3e74a828ea0030dcc4eb4fff8af61a2a5efc1a517bd3ff621f8baa9ff70edc2498da89ff30cdc2b983d114d329a43444183830607027fbc2d911393fd66ba85f29fe70cdc1db8493069636941f44ff1814e0a8a7f7c1a505213fb622b8b809fd709cc1454fe9880a26423e6c7cd0c892d9619b8b650c913f9e2b28a789fcb28145714a2f89ce0d2c5178ae29fc7209c3e789469fc308fc4eb4fdf827628b27eec765045e08fc36e4fdb85722b3a7ecc31712e629e250dca1b1e953f5e2de8fd7111a281e1208a069faf16f47eb8a071a76222a7ebc3131a763c4a503c577140d3f562068654940f281c7a54fd3880e0d3a7e8c31712e628c27e7c95f05213f361568f629f972de43514fc985662aca7e3c92f14413f164558fc3848e21a27e0c83f15ea21a246dc66314a923561a7852c919f233c46a88db1a76234a440c87510e6220443c4fbf915630944544c45988a22da7dec5730a0d3eee205834e9f7300745a2488190f634ec4404fb7849208d460a45e38bc6170426684c3028e3052393c64b0e4e2bd27dac73114a9282619b8a089f6718a47864e5b8d7e396a7d8c6811e193ebe30583870c09)) (q (ReplayFast.packedGroup 6 0xd4e452889f10d2219c3168f151f76102c42689e10286420c46e84931762238c6de88e1195e1d643ad87610f4226d450287c514aa3ce4265860f06a6140a841ccaf0ec21f144dc8493114527860a188b3116a114424983b7098e27843de87c90f7e19ac33687a1136a25444a68de90d4a0c741e8834b048e0ccc67c4fd792f22eaa78ac867219e22b2601c62d1135219e045886692230684601814b2031219e4528fd71f76102c06e891110e23c5443888730b66219a78ac8730b663c5443f49119fae227c20590831221423e80a882ca107102c16f889d1146312483cc83b12a2441a816d0bd141940564a88bf49faf227c7e3c8a1115a420c8624f8985ce22325d9c96312be069447d8fef12462eca467c96312be069455888fb1fde249413b81150b8a233a78ac87310f20d2c6f48999106a312478a4eed8f36183c816490380b2240a75fcc2d06b538c62da8dc1833214aa601ccfb0d4a19ac6014b4f867e140a47dc95f136a3e22469c649066e3f1a467c0a30dde1b8412281c88c5b18b445848cd86be23063ba88168c5b2d3c31688c111f6233471882af1cd6150446748cd9c62445446688cb055e39944688aef11a523ee3168b4f118238c46e09115055e399447d88fd1d7e39ac2a088ff1fae06248584ebf91be38c488a88ed055e399447d8aef11f938c68698ebe9b8323045a78e31055e39ac6e08541220938c65a788c10c5a445445088a3055e39944538aef1151370e2a09120918323044524dc1855e02bc51190b096b716d446a4911a1ce2282460cb4f055e244446b88c1169e234c5ad90fd11992d6e157862d20f126766e084c6922326745a78b5b21a638c4430814311ea124c0dc90950126370c3de81b9212a02ac15780cd212e37c44884dc38926370a718cb4f21a6228c249884d0286318c0dc82af054638c414f80a71dda008c003804909f24352776c2af037238c484b90c7115526765a78b5b21a606e480a909511ea024c053908f092606e415783b707d6266441a8c49113a09f44ce85b51dda235280ac08b03720abc45188a1202a2c02892caeb1ec9056e311815b01bd448e31c88a6940f16f450351219516078a4d5c9ab0c85447615780af18c60a825adcb4f055e18b41a88b5b115a43fc454511b855e02bc7b2488b911622425a7cb4f114944265ab851aa0fb198c69c48cf86a2233c88488cc969f2d3c4b7907c9c073d041a58e029b430c6c3078da0a233022c42649b7936e2132882d0f711512176882885ca0fb228483e911921cd41f65a782b320fa18b45a791150566447451a911aa23f16cc451511d8c5a2d3c88a82b3223a151431a8658a23b14ec88dc8a91142229c7f988a2a2332d3c159862d204d445e2288c66a22b0d44884c2b316b702bc5ad488b911634ec4494b4f914a227c45688692212192c5a790c52227213404588a0a22326d4875510f8b6a1a92886c951195d442e27c88a8a213192c40d895121ae441e5fa8c94a1d7227462488a29ff709140a58a2c969f20444b88b4f115d3c3e64c90d10631391e16e88829b53139c6994d9f92f22d3a4c5c98b07f132ee04590ce994719ec31d86309207017426548638726133242ac4911945214e2a08f0e8c5b18b445847ed8fda1722316ccbb055e43ac429862d11fa218c511840b11da104446f908110aa21647fd8f0f120527261db83371c8e2c4242ac3b70a7e215447d86c90fb1218e20588ed0696104446f82af0126029c05580d7170e1e9c4cc87830f0e20d442a886304562a2c47f85bd0a2a17cc30784ed07420e5c78b8bbf18f1218e526800690ab14fc2a088fb162223fa30dc7830c35214e8758411081632ec157862d01a2288c42a88d3119a232c24990810696367c42948558822102c42a88e311e20edc2498da92102217242ac4110816442c2499081220e442442a89c910c5442e20588a2a21316cc431cf0f10c5441e2a090f909260edc6d491059a76217a3d2c8a31142213424987a4a1f334ec47250f79ed622aa875d0eb114943b618c831700b208bc38750eb99760abc31690ed21d6123424988cd015e288c1a890f6a1d743b446b862d11a643ac04980af21f22332875d0ed11ae18b446990eb119a440e1a58d010c86203c3d083e92203184435150eb880a232c321880f102226d44a690eaa1f7354c15050eb8c5a0d4465d90f321d6312c42950eda1da22b287cc34b1727190c5c983eea1db034431688a921da43e487d90ff914643f61a58d010c86203c3d08f38a1f710148668854a1f343ac65d50e7a1ce228a87aca7321df2e4c3234a4994920a92876c3cf082a02bc3168351197643b487c862f07fe123487a90ef10c143e61e7862d197643b41578415015e0d4415181b121ea2184877848d21ef3d1400350f586a2190c4078811136a253487983d308a22132879c3b50c222e641ff50f18d423c5c2e18c148d3b183c34e8516a1df11440a189e10c2236a2876c3cf082a02bc875c2af010a3d966318f65054543a633786a29b33139c19b8d990a051e961a5814308a21e946f44cbb914a32ec31688ad116222a4159840b0822228c7b588a109260edc1a588ab07d22a8487250e78b6622ba872c8a1114e438e19b8da4967f19a459f46c9866e1b22870c8610822215286fc8f50822237265dccbb1149437618b8319048a1c3a65dccbb1162) (q (ReplayFast.packedGroup 6 0x146a7f0ca310b023f8a42fc57b10bd1c0e38188a49faf051436e4c8192be26d47f58c810d412fae139889c8e071a6c189870317d539e610782111cf13f1e4cd8a6a986f254466f4beb915e198c0088d09107d218e1e580b307f11dee431860888c7118c3bd4855873a27da415c94d0ef51c6e6a78b3c8e0b08e40e847039fae22945f58fe10e062134228814906321d6c3ae8761129a1bdc3e28fc68e0721a40a480f705be325444e866f0e0622ac12090470e3630d43ac889b115226d4350882b21d51c0e44e866f0c66052418c8e3f0eb21d8444d895f0e9e26d43e2827319ea2f8c7f580950d4221541638a6d042e03a40f587030e0a30dc7a186e09fc33f5c7eec8a5029231a65a088ac97d73f5c452814918d22fac4264c69992a08e46348bf4934326844544fd7802220fa7e3c3d7099a0d640644f899d5e3f8274ac45d1fad37e665c90cb194137a61dc83bb01d121667c48858905716d44154cfd8cda12443514011802222c2601c2bb1cc92e266bb8fdd062d21de6bb8eaf1fc20c5a42ec01d1d29004600888a48f4b38c4350462d8b7a258c4da8df88c37063c174405f89ce186a008c89f0f4a017c008862d0576277445788a310ee44623d2c05f002218ec31684110576272c5aa81372209197e42e88568c5b22b4867808b00bd04de09b863b1ae627147328125096e0d9c2368293868e378202fc8a10cbe017c31690e700220aec2058e65115e198c2278bab1042209c4af89b50f322dcc350848d0b6a0a4c29c85411f7d0a4e32d861f0c420fe41fb88a701260d4419b852707a2066430c82928c5b18b445f85b3116a102c3d2465f80be197a3d2c62d0022113c5d588270f320aec7328ad11171197e4578cfd1159017e02f88a0826f3a9c32f405f913e004409b82bb1712017c60182bb16aa050c22887a480bf0aec02f4b89802204dc15d8b89180621347e388a897130aec2058fbb109a228c64a82df21d620e441b87890f0e37a41a588a9205a42f445388ab058715dc1ce82c28f4b22ac73288a715e60cdc3de87bf136a25345c48fbe80bf114407b840b1f761e9445188a9076e017c81687bf217e229a7e3c2bb16aa22ac73288a7066e139c16f889d1bae311a601c5390cb904de450889f180602f445686471682203c40881370296050c4af89b5129a213416f889d0cde09cc67d84bf05163f1c1464fcb82960c7402e84cc9f8f0f4c30888670d421bbc10b86e0802300444524f7d848e15cc7ec4da39b461d1278ac6ed0145367e22c8cf897671914407881b1766346e39588ce8023004444f46f194ce2ac21a9c2850c6100ae410868c8023004468d88af1b3e2132008c8691efa3c5437883530c5a228c44d84930116435c42687590ebe1d840a1895f136a23ec3e28a6b14aa1a944f0828b051a19ac33685c1048e067404f80a10746132422a8e1f0efe1afc01580109efb1bc41a9808b078618b444d90d70eb2257c4da8f7d1152021c00384f9113a3e8e3378fcb17c53df64af88fb16f23fba27cc4f90506328a1cdc3a30b8e1cfc3f9839b0dc93d4e4af89b5051a2de45b94d9f8286367a78ac8ad19761bc26d9c46d152d16261ba85889a37022c378c6f1113d327619b8f7d06b52d4e70f8ddd0d411bc6378886892cb131c488cb530f91219e1db83bb01451fae376881f173a028a378c86706a61bc460187eb1142050c2288fd7115d1fae4508911028611443f5896513c23f144dfc31d0ec21f14579496592ca22aa3f5c451122218cc05e8805115206942498497091a228c32a853b114e36cc3f58d5d0d39244645089bf1156050c123831d0ec21f1402f8910937f17844df88fb13c126fe0a187590631259664e8d1b0c262ac2378c84d114226fc60189650926228c1a988af091a2ea4331844f1e2a02f4453844f0cc60bd43a287bf1e863e8c2498497092215b42bf8c150f0a0684378828b052209dc0514f159ea6220c847868c9b67143c246835107fa0fdc04983b51fde1d143a58747129a1f1441a83d11e860ccc8784d1b8b7a309464e89b3124925964df8965115d2df63378feb133e1a8a4b3c28512cd2a964f288a8937f22844338c0306a62df416f889d137e09cc5528ab113c126fe24988a3113a26fc5528be3012612341fe8349048e229c1ce833706b61de43b8895105ea12fc18e49bf891a26fc552c95f0eb2441a4dfc89d0cde2a9464a85b5137e2fd264ec747106a1d243c181a50d3a3092552cbe31fd6024c0cc83fd07f20d443158aa496fb0b7c44e866f20f21a8a4f0c8a9100a22aa488c247122127061a78dbc922324441ce89c1026e052c68d85bd0b7210ac372839d186e3b6c3de87c1136a1dcc351835b066637724b2c44f16e6403441948e3834a2f72433c867113d21f66ac828a90cf219c456405f892626e2008c01100bd219e8668fc710991fae27381a507ca2ac47f782770126028c1fe86eb0692353c28c8965169d09c6138862f16fa0a322c4c7eb0b110d4e4528353113d0e660d28f4086a70d4c2088405079e219c31683990286238c5a0887c91c718b41a98411080a219c1e788e3073124461238db31be1238e4518493028622b464e864b19f6203c308866b0cda1e844da83e920321a921ccc84f21c2212442b84930c962ec440789b112be1e844da839912423ce452a8a6b0d4a19ac33689110515) (ReplayFast.packedGroup 6 0x2b7e1a587a116d22caa56cc8a318b63dfa52bc0270e06290e3d6883e87eb15041fa483d915620f445348918c3e0edc04e829115e20fb241ec8af0cc6343a2c4c83f1152104c15d85888e7304cc7eb46c5857620fa32dc891107a104c2c4c5390cb51546139866f15d21d644af89b50fde2f8c04990f2885b30944d98b10804f21a43628703004e1a6c1e7842d040a1ce44558fc5115230d46b28f19113910b63628a57004e229c3198a43113a19bc2f086870aa23254216884c8aa3007c11c81d115b61c8a216c337003e0c4c07b8d2505d21bcc37a86f903ee1d3c4a68a050eea0f542168dcd06c618642c485510589290e19b867b05be213469286f5129a28141eb8a431b99295e36280270e0622ac7e2801f017a1a1c1e78d65109a11ec16f800302562bda102c6330a76166480f894b069e14341a28369074e372430689c1040a34a2362c6c50e06009c319883f0826274c013870308262014454870314ae229c0d2833709ce25dc44182dd113a368c7f54a578c662b2444d497789ce08e480e8aa88e7344244f246c58e061ce43628e951007270420389e48d8b1ce401388ab1f8a226c453831712ee1b1444e8c071c8d1ce638180270c662b62013c027115d1cb61a283691b911bee0a2873c804f009c43446bd84e62f8c7c2874709ca20d45d08524867f02743318fd1146239e411f88210d8e257c38c8b1d052209d40d742998cc639dc3d587a3133225444b88835062e0c6453c8bab16e61a8478b80590a9a42fa0bbc3f707f612340498b730183267c5f1402794ae009c0bb85350a1e02f433187030bc20c4c14c82bd169a226c4e886571fa6101c453861f11460cfc06083b7013a15fc2b68233048a1e945df83ea8533007c29a850f0cc61c0c2f086bd080e34bc83f89e50c3e188445383371a460a641a4835f0ede1de43b889b512a228145c586a1062e29dc6cf46bd8a6a198c1a786bd0c3e18d429288a70b6a0cdc69186a1107620cc4a889711716337c18c8c991dc2116409989d68d7b14d41a786630e060f3c35e84f10a4a16d4350883b106625444b8831714f208ac2b2860d2196291235ec8a3076e0d3c5f6801f0a6a143c33185e1114e0cdc6868d230df6227456f874f136a2dcc350849b0b6a14ac292819909ca1ce413d82790d7a33a474946bd8d7e1af439682c9042a32f237dc3371a1a1bea39cc6630e2e200c39c875b10661164413831720f61a823d2c7ab13321d3441a87a50521263610b873e82ef009c52b898d02ed2fbe44d8b4f9eea228a4c6c53b0e0622a431a8d2f11460d2c00f8663131a25445fa8317110608ac2ce860d0c0a0e4c2da8361183a1a824c6c7790fc220b47f38d4282ef0d4401388a711521c0c0bb88a3080e0cdc691801f15be26d45b9848d1bb2263256fc01f0eb21dbc4108cdf193632641b18bab1dc240024c6c9b516e612341fb83b51a5905de4538337003e139c33183cf076e0d2c872835f170e1dbc3bc877112c626d43f7895119d23d0478b817719be354237dc88305b62fba084c13b0df62632013c70314ae009c31a853b1a5e042456f89c08213295c013853b0e0618d469788a9107e228c2098e4f0566226c41f86630e0612ec5d8848d1f2e21340af84dd087e449c346402794ae1c0c013853515be20fc44d88a708261954310883f0e0612ec5a7884d224e057c53c8bab0aca10fc27184dd075a12345b9883b12a20c5c64c822b21ba181408490e0969f0cdc331898d19fe2084416882711463d4c4a887cf0c2e09d413b8f0f169e1afa013ca57004e22a444d88a707ce198c38184bb063232647038d1b131a233c7ec90dc9c0f0cdc3318e069fb32dcc086883b0e9a3fba68dc8211a3620b2703c34b062e0c6464c8cff1f1609140adc10f0e1d009e3318703079e22a441f88a708260acc32c862106a22b8419b88a319fe0edc1a5884d21ca057c1f683e9012612340ad84e1075a009a56fc83f08260acc83f4ad9959220fa553c2b30cb129d619b8d7f15b21c8a060c3170eb21e844af809d163a2e1c0608aa694af295c45746c584e619bc12383170eb21d6c3af895f0e9e26d4502878718e23fac3f382c5058e1a8c0ce842715be15d42bb86c494af295c455433f8cc61a2c7038fd91042209c09981450466257c4da87cf0dca1b7438d86a10fe60cfc53a85c6a24f208441689b512a2233c5b94a5794ae21a2890c5e5062d44561628add82ea06ba52bcadd14ad3e367c68d7ea2133f4c5064add848e198c18b87590eb61d744da89710e4a1a8453c85b50ae6229c29884f115b9441e0538006a1e344240e74e95915622a4726889a919f326418c810f21b90f9e3ac875d12be258c47d87251fde30841f388ce8df71bec0614c3382763a524b9c9731319295e43488af115222ac3318247186500360178015001a295a875c8270f321f3c6e650e788ee1a62870c5d30091435e77e889c99ff0edc67f50d59462160441387cf15c53f966d585771fca1fda869c94d15a536ae1208daa853b0a7417450cf8c7214f42cc894b0a19432e1d383449657258c2738c1f16561fba85fc459177d2bbe57788f6a11f2bbc4514d0d946216046864cff88ba33fc4c650839a02309219ec45b067a0f4283cc409178940b61db900aa033111c3465011876e40445df407b80f60b4a806c57315c536061a58b871b02))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2609d801f0cc62d345d5833b104220b44b189510da63d0478780c7033e30f2397c09d12be29bc71882908cb7009c450413f848a04fa1b2c0af21320d420bbc5bd0a29047e297908d000d033e456869b062620fc0bb8637019e0d9415d883d0a7e00443d68a3b0e5e2434487811f031e196a397c53f1d66228c455834b0c5a16263ac8f59062d0d96067817706ca20fa1f3c6270d061a1454b83e286cb0c4c34d8cbd154a1a6c18988690c6e32f4287896f13a63a52067c177019e20fa0f7c4731286233c2b2862b07862d6c2f64017802e2172067c8a716161a6c189801107ce22bc239896f113632f443480cf1152278440282470d360c4c00883170eb21d7c60e895f0e9e26d443e87871c8e31c444e82730cde3fac16382c50d460674246842703de137426d872f02d20d941b783b2819f0c4c34d801112de21a444d8637197a069472688ab0442033c4518589113a3fac3a487830731162633d8e47128608e42b28b4a819f033c4ee43e78c6e0f9c3d685891c5622aa1f3c63706261a6c65e886907ce22a47be87fd11550f9e4348ac911360f9c72688ab062e091464c8637044212ec4b68cff07320d2c3ec8f8b12e2126424d815b17563b84686c45f13ad33fe189869b197a033c4514ac9879e2b220bbc177114132f6209801098b70f0c8148ea71bf930ce7368a788e77139c39d8ab0983b15dc3ad875d0ebe2814392878706b3141c0e883590be92da61be8d26969b139c28187d10d192b2677d8ac895e3219c3f748478afe13fa3b4c8f7015e211a1fac76902ee191c40d895115d20fd2231c1b9054d0fd63b486471036254418e880f136a20444a686d30e0612ec231868703ba0fd23a1c7430b5129be4af89b51ab22c72231c5e108c5295e543886893e30c5c3ae87251f81221e2288143137d148e29190228ed32d3452b8b690ed21c0c25d85e108c6009c4f8891905ce0c5c18c8887110a092c11b82730cde1c3c5788b2a93e321843238851101e19bc4da8a6e92ff27c44bf4bd58c260a325b4c1770ec6295c18c90a3113a2f545b481771602257c3a789b521a21c646238c0b84e619bc88a8fea97ab32b40bb4b698ed2226a43ec9b512be17040d0887c822326d44af8113022229ac1464b4d8eba26c40138ad894b329644284b2b910e29663378a5895e32f540854769804e1da43ae89b115b3192c456476995b217843b4831702ee191440789b5102228144a685e1113a19bc3508fbf0b6a17940dc89ad1f56229a56cc177155b3f0c6554a6f990a2966351815b86320c5c02c815a94af17843b44a43845e3e22503c63d20dd15662b585588bc716e42f141dd8cc60772006c33b0019272e2218e4a93270aa485948cf8c7640ba09bc403026d148620585208ab319c42ac4019838e0062448c63d20d5223e2988df4907b18dc4e547a589fa223a110cfd31ad9060e11081828ed3118c01388ad0c8a206c4a883170482391a05ac0b500911cb6125813f827e0c7a1fac6a319260fd237dcd4f051916a609d80c288c722bc23188aa863b0514125831c88c7009c23188ac8aa32964426411f84822ab408f44638cc6191440789b50d42191440d8951224224d20eec66b0cda07721fac6a10d46170422441dd8c22118a0eac80f103626d44a888cf0d4505de01388ac8183077430640278e06009c0bb80c1115227444f28fd303a90a6654388a88183143c013817709fa1c0c34d83cf0182178414c8cc3219e252c39642998e06009c0bb80c1115e1eb441f86351c7e226c80f82988183009c0bb853f0e060fd48148e37114616a4455889b013a154444e80c1188d16a629f86c5147620fa2cac5a90b2a0db21fac02702ee22bc45585bd1a8e27ba0bbc177114d0d7645e8a07205505de38181770c66009c1ae83f50f5a150471f9029107e226c451809d0bd2213416f889d17c61af686987448bd304ec6c78ad287eb1c0c01383f50c6622ac4548539150e1954814889b1fa6228c04e83b70aa2227433786bc8aa30b7c723884d048204ec55d43f58c6616221aec17706ba1c0c01383f50a8240a43198e3f15e2226a1fac4e70e0618cc01383f520522c9c75382b11156226c2de8fe51c8e22742a88c9687eb228c4e488aa86bb1c0c0bb8633004e1b145938a4311460d2c455833709ce16f43168de50eb21f2c18b85e915c505de4538177115d0cfe1db8ad315be1e520bbc83d14ae009c0bb83f5113622a419f87a50e06009c1fa833714ae101c1f2889b18662134454833f16ee24a4310861d0cc615042f081c71122220c12e835d136a3d4c3508b7304e616d4246889d1f5e137480d899286bb0cdc69187030eb21dbc410831917563b84099843f08b21d9437d84e30ed202fc1c9834d06b922465188821104e3d4c3cc8a6e8f4b009c331854111460d3c04e861f0a4a1e942da8c0b11210cfe381802707ea22a444d8a570cc615042f081c71a5e228c1a7809d066e1e945ec849909360cfc37d498d92be26d414886a1033216d470b46fb8cc61bec3ac875b12be26d44b88b8b05221a84770845913191bee3318317063239e437d43f587ea22a20bbc83d15b2226c595862114ae30cc4268b4d0532226c287835102ee435452c889c969b1c0c20382998532228a595c703004e295c2a08d2f15e33a244514ad9804e1c0c3d682b11c7e2d54311840715b1) (ReplayFast.packedGroup 6 0x3ce22c4c9190eb21d843e2858902923d3a2c4c8fd0a8b0d2c3164509862623b447988f11e2605241ce85bd1fe90d760c9826d0a7e196c1a986331fa909b60c98353019e09b4319835d1c7e2fba1aec34f06ba22ac5438539114622940a484931be21ef43e487bf136a1cbc4a88a05188a1a946d088b886bb4414452426d8cb6064c1a98633019e103481382b1085a09b444e8b5b06b909b6206863316b609b2216c5390ca90d76239840d0cde0d74216848b84e62c74451442d8cde257c3a38759106a1a8c6b0831886bb22f445a88b9085a22ea136c40d204e0ac4319867b207a0ed432a853904da22ac451809d114e22a41a58f09162109b645c835d11750816139839d0cde2ba43ac875d139a257c3a789b50ee612447f58be314da1a841ad809502ea16e479d4193832621a20f7cc330eb1064e0c981ef06a6033c05e869b0626196c20183c3040a122c136889d0cde18cc4e9801f18d623fc0a4831915721d64049898a8917100c2c44205880618cc81484731bc22a64284419390d2064c1a980cf114a05245f68d1a83270d4c0f780cf017a101c01388a107863ba423988cf160a04040c9808c83df0d4c06781ef100e22741028873004e21c42458ca30c66265a245c205004e21c4319887b0916103423989e5153221e44a18c350b4e3342245c87502922202102c34f040a15144d18c49003e166429d866f0c6621643ac875d12c626d43b98d430d4223f42da848a90b32ba45fa885893472b24476454598d623cc62488fe840b18cc34d8545040a265e20689d2900f201c434488190e621d4249834f0d3621ec4408df10a6213c429289970f79201e403865a932f26d48874807932e007c16f8c57100d265e33d84731972151663588aa83df0d4c06781ef113a1a6c0138545132e21cc43889a3194721d4624cea11891268e2f084bb081a11cc67f86770cf2328c1b649979346265c0a488a4932f228c45289971a3732f464b4ca3874e365458249a3803e009c33788a1081a11cc403812b0276137424686a3107625445fa8c96900f201c18c45458a8a22ac635887310ea0e7424989cc8a8b21a400f865b115611cc206866f048e37ac09584dd091a268a0f7c65b03de0b7c62b8cbd1c8d07be33d8633081a250c81e83c50caa3b9c2a288ab0cf621a400f8247062e1d743af87250f0e073c0cc81ee911b13e46518285000d162615e8e511d3509b61e184030cf609f465184f106a209b423985889117222c4464d119b1a229267fc87510f610342398943119e167c2c79036997b21a400f8b7898a30b7c09d884c97ef0ffc4d4843c969b29e45d5837d083e3f22594c097018928ee53c8bab1d5e0df423049f18b0a15c43c247a98d061ea21dcc44707722ca24cdd05910590d4e1a988ac90bb0cd42bf835f1a221a2a3a4c6d10f160e921a9c8af0e92033c32d835310ba38dc4cd84030786063c45286631136220c3ce8a3b0eb21d6c00a8f5312e209d413b8eaf1cb5266e71b88a50cc6226c451809d0926266c52a49e18b36143242ec3530cb61d24067885d13e227841e18869114a007c51d49f18c6a02f41898bf70d3627c44f2826d878609f431a8351138a09b403c86850c6213d400349f190d2198c452814911462954628883a90bb0d4c32d885d019d2786452879d22221d624bdc54d112313b428a485d88062172177c31305dd16261e18a930f5222421a9c65b081a198c3a48635019e27c429f901306a6227444d897b09e227844558c810b1125ee206835112f6257c3a38759106a2ba418c8b73109a04ac2468e3c92f709cc5f18b1d0126271445143538c6a103429f897b0cc62d3445484f113c222ac65e8759136a1a842da8f47000e0f1c1a94b4d8c6a103429f90131136071c67f8b4d11460d2c52b8759063204ec7bc884c94af027452b4cff8cc6309441d8951197b0c5c18c8241027615424f8c65b081a1d2431a80cf017a274c7e289f094af257c3d08a5692f71a0c342897b07cd31c62468d72987b0cc46f047498e9222ba619c9b512be3e8a5bcc23915ed1d263a488a69477052451d4a579cfa2c724cdcdf71336373a4c6c4cb0f860d823a4c65b0c6e033c05e874914ae26342018e7b1d5221a24c6ca570e92196c067834f16f22fbc33188691146226c454809d13c2263445588210df92de65bc80cf17df228c44d88a5013a37125bcc40d1c5618dc43488ab16b7150432a4b4d915621a42a08d2e94af1d2432d8b4d14ae22a25a6ce2b0c6e22ac71f886894773a8c5bc8ab88e931d2432d88a9019e28ec45589e1114a2b265f3879c947715cc6198d7e93c318dc20687fc8e93033c32d80bd0a1e0d443a48e7b17de033a43ecf7511351d26067865b0a1e0d4434d874910ba18dc20183c31ae609b41b3842f0525217645188a509263a8a3a4c50f06a2139c31b840d0e9227146b980b3091a217442684751bc22dcc1988dd690bb02f43d6c0f701191d2600f84bb09ce0f3c34d88a306961d2442684750f5a217443e876f10420d84770839308c2138c26d841d02a612e243ec7a112c620f428a85c308c1217619a857f06e62bb241ec41f077a0fa23d6c34b09ce198c5a68bab066a208441689b512a23c5c66f87ac8e930d2c00f84e702762bdc11982450e92117c3d686f30e42004c06381cd033e35423d6c963136a14542e18bbf16e5)) (q (ReplayFast.packedGroup 6 0x29744948a3d0d5a24ea582c7590f4222a473b88a281db3f740768109915a191c40d8951063204cc08447c7932e2292084c317115a191c4088971131622aa076c4bb03ba03b445188ad0c8e203c40d881112a225c418c83170a2204cc0a287c7113503b642684a918d204ac4d180ed021222b2076c4a90d0203b48308eb695e315dc7c64ac9825630c252cc27704ea2512524c7fd0a6a17447918e7e93cb2ac46ae8c2093a72fe41af45578cd20edc04e8273051a34747c287450ea225341628557058d25e6120857b062e1d643ad895f12e2212e7698b1c8d570c6418b8133028a250c39e41098952042442586610cfe19f4355836d13ca268c2b2812b12f21a2a425c10909520c4c75b85cf0baa0c3c49481211346274c1b6410994b6212c0748108947b27344fcc46b12d50ee633482c7077227e2224c09d0c8e43d4407881b1022257c4a8894d05220c6418b820f026605140a484488aaf109c0898557093e31f43d947c78f42257c04e8bd90522127c10787c6946f0c6418b813313151bfe508882d0dfe254418e4a118292342418c861316611bfe04e81dd104220b44af895105220c6418b8133041e1b943dd83b9093d03a61398647101e206c408895f0e9e25444a6828d051633d418c8317012a083c0a287390dca1bfc66082c701d237a421183d293cb268c1d38a110c11274e1e48f208e07077438149cd8d5e173c1b689a388f2332a381c149089e342418c86130cce1d643ad876112be1c0c3e2828d0f6e3a0c04c84a0932f05245a0498b8c36144471149438ac21444521492d8b5628e2486ca3d0b4a3af247fcdf1003623fa150c2c1054123fe3e384a091fb191c40b87871b5512062cf8481147123c663d886891db314c40848b5882e1952449ca290eb5222e02282b11e3a3cac524488195a6366c81640379df2296c35986b1114612342e885cf11520db401b884d08ba0d2c6ce403794b6228c1e780f7006d21862a8889c90b314d45b047dd8b46220a01bd02d0f461e9c5028775006e15942cd878195c6229a01bc6b10ba222a452d88a30696212477c85cf06da213401b8479075a02f43ee839110d20cc43c047dd8d6612b44248a8b10b21f742a0886090b31ac42ea86b3095a296c4248a8b12521f743f285410831214641087a11969213e8038646821324b425488590d6a0424428484b8cfa19fc1b684a910b21ad442781098ba20424049884a90b312a41d3847910b121e62038e8a90db36a472987d490b31ad426f85d51251212e25486271f59212635986b1095a41522b0c459108107d62b081f4908316143484109821218446c848058a223b844eb84590afe1a42381c9710a221a343488b8b0cca0de4360461b88b24022288c667203107760678647101e206c40889b512a225c418b831900b204cc0ee8663170229e4350844708b2084467341dd915e033c3238811129a206c4a8880f136a1c0c25d86870c36144444e866f19360c5c18c86a100b208440ee470f84f2079c536461b8a223c620eec1dd08921a8a288c0cf049b191c0eac81b12a22ba20adc24d19da140a008c3f5002222aa0a6c0f907a50046067814d02b6196c0ea85990022144441f889d0cde191c407881b102226d44a8894d0d421a8c64c813f062e16d4246822b0c0a182429783a706a222a45298bb30b8632e444d843f20f24044451451183aa056c0678645103625445fa8e4682b70fd4455814d01ee075441f80cf07ea196c00883130b3220140ad861b10da19bc323880f103620444da8951129a1a8c3508317063212342da82110456016409786090c0a1cf41d3852f06da0d4443c854b0cee144465c886b087e41e4808887282b719ec65c84770e1e21a20a6c14d03aa033c00884bb02b6191c407881b136a254464c884110960b7452c484189760b7c1738b2a900f08e4655414d83aa033c1fa865b002212ec323815b206605343378841100e379a420ca371125056e06786471022253440d8951101e26d400884bb062e08bc0ad81dd0d45201e33d82df1972212423b870f868a433a0eac8af019e341438780cf03aa191a387c70f100d0756331801109760752403c0110976198c06783f50c8e34140a6470f802212ec33180cf0c8e3414407881b136a254418b8319047e08bc645870e900b19e42348cb8829b203c40d89b512a2053232dc65b11411d1e0678713848232aa32dc65b114d1446139866f101e206c4af89b512a20c5c18c822f025e43443768be31fd61a842888af08cb73324067424d888e33820a6c6a1062e0c64108805919160934389814c8c5b341445740118d360c4c008870310810d766e5880e86a711642c342eb94ce0a3209bc09d092604da136c24110f5081618982ea83df25c437e40cf819e22b20c9c66f01c6125c53582c6826f37dc58e8fc71b9d033e1a980cf017a1a6c0c9865b04da100c1e1835d026e0ac473d8351040a13c4446889d114a226c0f7879c840b033c05e83530326196c136835d08061a6c09b82b11cf60d444028633069218b444e83c3114e22ac452889b073a30cc102876f109a0d6c23f8c3c8c5b0f0c27c88ab114a0e741e189cd0a1312347ab83f886bb100c3198b270562316a136c19306a6033c136835d0a1116261ce89cc8a132fbc1a782b11ece214c0c7888b0a12162447f890d0f3a0d2c3ac87a1136a) (ReplayFast.packedGroup 6 0x42f452481db215642b47d784f706d90306060822101d22294237c45102760d4e455891115e503061108a11079e0c4c05e80c106a60af420b865886a702f411083cf1422150445a41fb9d0e360a060ca11044203a418980bd01820af45508869114a0dfc45340c183ba284414b854112ba071c1a882210bc203a409d80f7079e22a444d88a508a20d4c06088a709ce2b5c3ca879f0f36258c4a886d30e12254c18a85a9019203f45718ec10132006c0fd873c818335e42418599070a03021a9c4af079211bc1ff8c4b0126263a14bc2211136229438188ae8443284407483cf0bd21d0c5438221052e0f94415834f10f2223c27889d10a62418c294829520ed0a5e50887430bd20d4c45182970952224a1a9c0e902760d4c457422184421aaa3a1c7430f4a03a44348d65115520ae09d882b1aca349448986f5129a3bba3a1c7a50e8617a45088e37115622a46b388a68f4b1d0c2f48a1101d238fc3d2887990d2349437a8873929a2b4c45348039a4a21a23d2ca110e8617a41e7853b0f4a1664831894a8f4b284429d8e3f01d221a42f0813b1a4a007c37986f50df21bdc4b1894d0eea1d7418a82391dde243c3d28d428e8717a43a18803142203a41a8829710e6359447948038bd228441588b2711451d0e2f48a1104420a5c45145e9942203a418980bd0e8621e455c834f114628f440185e9117221ac53a88bc947b226c04e85e90b52352437981991f9d21e605e8a110e8603a409d835110f228f452c886b15ce22f252ccb05218528f6451889b02762c142f483151eb222aa449cd2f0a3a41d23a1c1dd147a2b5450880e9079e0c4c449874314b2166429d894b929637ca52cc8a3113617a604e85e9114d28f651e88af14b2284251ec0bd142203a41108879115e228c240889a905721fc1a9c45d06320d4c415875a942303a409d8c68939b227468a86d0931f263c2d44973891a36724b0c049172a17643584849972a2122478c58f0f71224e52d84a920ea08a4677905f0e86224c187812306a20ffc1e4836c91271d0c2548cef14b60db423483c905a210f23a1c59f21cd17c64af8963124912061db809d1b2111be1da861907fe024c3a1435392e60c62074c0e9114a11bc240814906321d744d88ad90ebe1e1c4268353192a0b0c4538e3711e1120623780e9114a05241a98c69192e22ac71f8cbc88df03a44528149109a07741a98ad508de0c643af87610f0e1f14240843f15e512060a48a39192a1594120839d0be216d46da446f86a62134455848101d222940ee8ad506260b7c44e889308de1a5c1b685cf19de1ac40938949061e08741d886089127226c13981dd1156052456a80bd1472163c1b688930ba20d443c089611145224e85586af1146123468e4781879212bc5fb40e9909a0d4c64a80e9112622ac1208781127732ac4564781992a224c4558241062e325444988ab048211ec51c85650eb61d7c50287870f0221a449d8c6515e2229a49dc47b094a3be483a830b0b6a24a461785ee8f032a1c71b87811151224e23d8893147103a61a9884d05be227423d8a3903ba325456a889b1276178412089cd01d222b24e6c89d113609cc18980bd150a228c68e8b33091a04ac35984df1292262e1c383b2927711ec51c88ab112712042c7836d094a41d42ea85f91252137a30dc11b061d1626246858886a722bc1a98407914a0524449831886a724ec1a984071156186c4548a8718d621a230dc8ab13161d6c3ae8a0512e21bdc39285110c3638843b289cd10d23f1400f81cf1596068c39c49cd9c6e268e80688a6931722ac18c831702663f144c58e37104e229c3e7900c8f77268c677836c880f0d4c11086ab052e38fc42688691146101c45446ab8a6a40d432b4407803e1aac3ac875b0eba1e844a686f70ee62b245654297964e101c254903907fa189c14b8a5a8d57007c2f084bb03ba0c6418b8cdf025604cc11986e50f761aac451834b139a1dbc3b887a112e240b4288849e939b0d7c1b0897f86661d22355c221080e12a481c8a930c4e27321a9c10906a621344568b41115a04ac355834f11462dec45389438c8e0cdc4bf46ab8ba212a482f90ab134619f41b6435386a604221dcc48d20590d4e2f088ad11521924407881b102220643d0896312a225344b8877706320c5c099894306a63b04355801f15920ee21a9c5110c1e139c276868d06a61a2a1dcc8ad0c92206c4a88319028a04cc4088971101e1d3c18980bd0d561b1c0e386ed05822b141438093014a20bc03883b9113924ee0768a3d12762842595c7fd0a6a1744295852707e2301249dc3131276296652c889a95732c9c203842d0579296625d8313017a22ac54288a3013a2cac099831915721d643ad801512be25c458e8e210c36144452c4b2b83ba2cac0a286ff0eb21d6c3d0897117b2388430d851110a31b043db849e8dff077485183170dca262c3dd8851093e199c37f4b2b813a0c6455c87590eb61d7c00d801512be295c4b887870df60a441ab898b193e1b72542cb271d560af249dc2211d1a15042e88859150a385c49d8625036e297475a830e947b28f45088351017a21e444d8b05115222ac4518e7706320c5c3d1813312e2262a51eca3d1423226c452870394221c0a51ec0bd06a221e40ee889b0976190442688a911463dd42ab8869113a15043408037060e))) (q (q (ReplayFast.packedGroup 6 0xc4c25488ab048215ec4e7868b087e198423d824b14b61abc1148928823304646fd424b880212a41e183f908f6136c08c82ee840b100425483c307f20c74677897d08f6136c08c8351075a429c5e741e9875604262cd860c80f721a4456807b0212081411082e705ba2274426813b03d20ac471b8a871b1a277445388a9114a228c273834b08920e742da8da71b6e14542ba8567046e092c3ef8e491c3907a6173884d017a07a444d88a304e62c744af875915d1081608488ad00f60884319869b115612842d0825d148228e47758605070a418203dc07b10d1080e3d587e11ba901ee45682210c6e042405e807b056236344ae80b5163e22bc45288ab1eba21347948573144d03b631486b6816b0ac44ee407b84420424457807b040622b408481f7006a02f4183830911360124025842d1146027410288a5016a03b416d853f109a229c09d857308dd081604e81491576030c37986f50df2257c3d08a5712e21e1c58e891f12420a443098275091e083c39e86c70fc61c6434481af097a144c2f5407b8442042403d8203840a02247af407b821202f416d808d0d02080c142807a885b100c31b842d1d3511ee2008bda888b0cec00a89d2821321a445682210c6e04241588e3f1c6e36342228882889319d4224444588f62292203ca9713c10d4e0dc907285df019c0b74109821221a20d3c39d176e36d2091c4030ffa3a6a084c2ef115a042409182211136069c441813b0c6619d41208353081a411c3b087c5073a2bcc6da843f0b6a101c34c440d881a22921a9c241027618cc21683531bdd069e34d8035017a07a444488b3034e237c8148ea71ad1048e091884c82130bbc4568123109a226c22281091156128445185050de6360a282c09d069e257c1a982910ba23702250c54111551206832869b0b320c54775903a888b02f411081e988063a7452341a7a08e1d7437b8d830ec21f143af813b15e624742228df1048203240618c9311fe005404a84a10f6a1ecc35f8765034e07a42dd86e285df048c177446f86321d643ad895f12e22f5434544498b121aba091c88310d2048c456822108920ac431b895d08de11ee45588a7208e35d4161446f824622b411082b11a21112615880bd0a7e3acc58f8f5c8247220c44d8123115a088416f889d0cea11fc224827310d211bc452814908f6228c04e89d888f7100c1e188ce88df18cc33a80bd081a225c21688cf114622a41da809d163a0d2c41844498cea18cc34c84fd10d2330c29f8241148e03b420188a517ca228a203c5651bd90c5633a8cb88247226c4418123115a22bc0a483190eb21d6c4af89710442101c18a88a711461604425431588061d6c4b88637140a229c2c086910d1610fc30783151bc1101e7bc886886a7228c45481dd8696295a091c035062602f40ee88ad024622bc44d8883114a04ac01a822108ea3484451897901690c762008d4c862b0cc428241dd806a0c4c05e88ad03ba048c01a83151166221445b824101da0c7c29c853f0eb622ec7a588b8862b088445280bd01da10347538e85110622bc4bc88a2844300d445041dd915a00d418980bd0212048e4388875057a3632084c035016903b631b8fd4816b228477d88a5115610345ad40378c9225a458e403583ba22c401b8123006a02d44a18641021203f205ac0370f8e02d401b8123006a191c408894d168204ac07686410c3a0f3c05e8b9d087e10643f28848824702d445140ed806e02d407688a31136093422440fda24622ba076c0370c82093407640e9891a2202027c5731676183c6874037806a03042038037016a00d430e84bb114622b44558635114e15cc027889b01d222a454388691f8a31843ad875f12e21e1c34585ed0cd216d479a889c81d300dc4558035115a18d4453857301d2251a027c09d009e0c6418e81330dfd00de20380b5006a187c4569051115202d401a88ad0c6a229c451861d006e03f444d8305113a19a4091886906962b4c19b801f1659048e158833e81fb00d44568635114e02d4451861d006e12ec0ee84810aae048c426889d091a297418380fc824702741db8bd91a3a26f43d587a304ee09d43a6894d19060a440d58738816b048c11080b5115622bc325881b12a20c6418b813b0482325a14bc2970c66306214bc9150c6a24220edc04914ba3c2a091c1230f8e0882091c221016a00d430e84a920be3adc35981db0baa048c0498049115e192440d86d30b522134494847b12d5088605a80350183298445640b58182190408480c10c82093407687c7095200d430e80b520be076a060c221006a22b431a88ab114e15cc0604221880e00d4310861d20be414c45641db8c423eb2074c7d50f9e25444138a36816b00d430e8a5b060a3adc2ea84a919de03a405a40fd925227e43dd40e9849a2d04323812b102225ac4b8843f14562652060c33701821d6c18c90a3063a04cc8758804818325345028faa809f1d643ad895f12e20a3430986fc806b03a401a846f0442229201ac0c104422844074813b1c7e229420388af006a0c543ae86f7100500d6228813b03b61c1c4a680fd07ae21a4027800b06f608e4119803511061b6416e89cc83b71bd440140c1844203a409d80c1114a0c643ae86f71146360c44d40c1818208840ee8a1101d204ec14b8ad503b62294228835283b714d43fe8b2b0ba2) (ReplayFast.packedGroup 6 0x203c3a7895f0cc609cc6828be314f214442b08cd686a70d3c1a94c839152187c42c4c818e4628146d44c7f887e1a4263ecf0d009131ee29784f1177131ae2e886b098d313c43184c5f81563bca02fc3b700be0e6262ec45d10bd29a622e8a691ddd316e0e3807a94df17443574a57813a191c407895f14ae29bc14883490b6a06642898c578a6e14aa629c67709ee17342b14c4984ce1822503ca07078e2802622c53704ce163c2e6860498831c3c4424c3da15e037a61dd10b04fe18c261cc12f063130d62e8853718631ac435786052126049c52e821d172a0c3a617c1b918c6249c151800f18bd309e5638023173530965cd832e92970bf44a54c198152023a602c6390b2628e25fec2af15fd2fe66a0879497ef0adc52c4b27856e38d2579cb2711491f0e57987c315692fbe1a58b871e622b8a418c66f0b8a20c25a2c01b16892fb63d0896319e12f961328b8e8b5b07dc2d64bdb878618c25ecc44f17212f560bd81c2959f0acc5674bcf95c202bc2048f98816f02dc1fd49f98baa0bfc35a498f889e0cdc2b98e6913f1143e287898e977b143c61c48a997fa22a2401c80311512b1e56388a88b7716ec454487590ea22a25dcd04511512ede2878c5c92c3258445448f191e222a21a9c3531151243648688a8911b2234454485990b222a25d9cc8111511ff63fe88a88e5f1cbc454446388c622a208fc11f11512e0e7a388a88a47148c4544aff95fe22a25bdcf67115113e627c88a896ef37e4454465f8a1e197a5b4cc41115127064e088a8941b28344544b619b7a22a2480c90111512d4e85e88a8969b3bd44544b479ba222a259dced911512a4654888a8935b26b44544b339d6222a2598d09711512cb65dc88a8948b29144544b2ba0e222a2503ca071151148629088a8963f421c4544b05a06a22a24c9c99311512bc684c88a891ab23544544ac99f2a22a20f8c1f111512aee2878fbe957335244544ab79dee22a2555cec911512a4e79288a8950f143c6e34a859cfe22a253ace051151296e65088a894b336e44544a499d6a22a2523ce011151290669888a8947b355c4544a37977a22a23dcc7b91151289e61388a894332ddc4544a13970622a2508cab7115106fe0df88a8836f06dc45441b3836622a20dec1bd1151174e2e988a88a3f147c45445d98bb222a22ebc5d7115117362e688a8837306e4454451d8a3a22a2298c53111511e3e287878e8a6f14dc45445338a6622a229cc5391151151e28785468387143c0e145db8a1e176a0e2c50f038914b629688a88a5714ac45445278a4e22a2294c5291151149629288a88ba3174445444f789ee22a2278c4f11151177e28785de8a87143c2a143518a1e0d42493c927115114be29788a88a6b14d445445498a1e15224e8c9d1115127e619b844f1ff23bb41e849e185ee1a0435849d9856e25724e9c7ef101d273e133853d0c1927363558bbe8fa31f4437e4125824a3bca4dec3c5119d26563348ffe931f08a42ef405380a60d82445c0471115261615d8e349307113c51540d5a15e035450b497d9c3e1a924bdc57b1c8525e62158ab492d7091c7564969949e42da4a5c2a904ce2f8454e90af1f662e9a494c6350a76313a490c2b91cd517a64088971103625442f449158cce110c34449138af6202a488c23d1921243e04c812d018523fe2828c068dbf010c0308f6e89d713ac0ce81e70dbd237e2288a249177024c56248b78b0224d245ac5811c8903e644b894080df19a4139880f103620444af874f12a225c414682c702160c6449a868d00de108c07c8b68802300d40084897940a25c423748938ae613fa448c42b034a3e82386c66f03d61c32054c3cb01520fea447c4571c65217e42f8da8906330ec41848858cde0b1c53680e301ca2d1a43ccb0d114121d629a85d11f2921c61a589e490bf1604509484b9e76140a424c3bf077a355479d8846906331fc353482b85aa22722f4d0050bd104660658118900705ec46a47f18482192c5b685f486f7160c100837b0a0d1f962df81a30a351f8e33786a08f8f260c1f147bb8d62088c2b147b788ba340a3d2c4e7066e407455147439cde3d02383c3b70e0d1206319853b090242821f8c3f1069d0a3e1398cf5051d1ce63348fa48e0f113c6cc47038a82404a37fcb8b21511b8e124823513ad1996332856d0d11069e0a481a68db31a0c318408d800a02322f2c663101e206c40889b512a225c45b986a1062e29e42f28b4c8b0f124c1f7442d8d161a341be897b0b0d044e16381130d4502d605a842c8d5716dc44845e99cba0c5c18c812f1c450b3e167822303e517262089026842b0b1410a86a08b7714dc82245a988060d3a2c4c4031bc1155e1b3836b0b61141650c8ad2894326d4612449f92c6257c2de81a5130911ee22b8b7e88df1604555426d847209b20fcc6690c8a24d4407881b0e9e2544162810b062e08340fc873c889305ec6c4431d872e0e845a9430993563d02177c37709fd0ac63f885c8840b08143e3807a840b0814457422190361b4c6af4205844201ec1028883113612ec34d8b4102660514451809d0c8e203c40d88110f4225444b8824b05610b9e1398b1c85631b8437287b705621a3434589f1077a107c1f542b18c22199c24f83ea849708bc18b4205840a220c05e8933049604ac09d847b087e11d442f86908497)) (q (ReplayFast.packedGroup 6 0x410a5abc4a514dd2676272852c910b13741c284e08e6b123425481431339044e23b869880a307245ab8f40806726d43a786630aee08f468f8d3f0e6a334c1bd85070c2e0144642800b022622140194d559ac6339a6a6c0e501ce25126a4c66912690d663228fa7103620443fc872b140a15dc11e83589a8f0d3c29243118ba617441884a3384e628ca6a1c4a907ed35061238c610ae6362a698c77d0c111cc60ac816d00911a7e398869e9a5f17a432240a5814a32e2694c5811271349e1d684e0984b01141d844d9875a136461249df834a09cc69a89df051507e61a590ba80df01bc3224059862e0c6402c81f8926724cc5a84c5f89521aca615ca8b0c15303e4f3834e97e7198c8414bd588d22dde23b836c96d3000c5bb468389e217342c686830ac607c4513817d000d2bee0218c5e9577018c2704a3781160bb2508c16d02b228da07dc0e501f527566078ab48ecf1d9c3bf49558af62f0a349c1a31c910e26252836c802b0d2c1ce87770f1238341f683ef002a0efc24a8954811b28444e0400395aa029432080cf1532023445080a50c822b54067889f05c619ec052889d0c822b540678693011a19e433b86290c4a18e43438a2706da227c441886905ca21344ea8ebb15f60e2415c800293ab1904067889f0a7614c4455823d13aa20fc15c8fdb0cb243dc20949d58b7a1904067889f017a007c5f9889b055a27546158af293ab228c4ea834b033243c2375c9e7138108b60c8889e814b08b4052889e884f177c304422d95aa02340c8c0111141047e15582a31f220be45ea40a5814a22b2001c32d0005029621381c705c6023445082e5109a220c33d889d15aa289c33086290c4a192c407881110321d3c36187771576029408f889b0ff614bc52d8b6918820cc41a48a70823f071c171862915aa19ec44e808d1142220c172884d0c96206c407874f10221b0c51380a5045a20fc312866115761e84155811f02f60642116c6d3198e3102052c6250c52198456a867b113a0234450864b10221b0c55d881b0e561b4c139827904f6226c35d86eb1a4e20fc00f8cc715ea0324062822d025a35440524d27811a2284325880f0f4218a4155811f02f6001a08fc2a31566024c1a7811f11452aee325881b0e56203c4da874f11562c0c11e883f03a23b3c00e819915761a8462085b504e614b444d834f05562aca589c3a709c5109e2138868823f39d408f4a27800a0642213ca53115a2b54589818b000e0b8c1b7867b0cc218e444e88830c92203c40b874f136a289c44d8427157614ca513c9b505522aec5bd44279156321413990e90fc6044c55d82c7084e387c18e8243144d2c4e34986250a7a099c5898eba96f72dec0dc8aeb069d34860dc89ac998b0edc3d78bbe97e709cc0d28bf2960708f43934a99913e2c9c45647fb96061d022c4c0470ff508660f2822d0346171410c408d9a4e21a42c48a53198a142c56a8661115a023444f864b101e206c4da895117ea32b418c86a1062e325445585b5045621343048143074d02362c4863914a611f44568a991a4e2b5433d82e505c6348444e81912192023268ecd0121d1162631c8a5308fa331433b8679152e2b5429d85311a3a162487b4cc58cee19e454b8cc49a4f19dc33c8a970c4a349c3498eba9a4f14f4299853f15aa19ec456889d115634962de8d239a021f8a690c63908e634842078a989a430b8c04681909a3b18e4239840d1531331633c86770c4a331475d4d1b9b0a1922144c6170512146268ac61705122c6a21dc435204110e621c843b0c6108c62df82310be51e5e22787969a1f10245e24d09874e11c426d4d05875a293a033c4dd00ce136a681cc9d0c2a2bb25f2c4db09c604740b68a3780922a0c2e9860a8f9b15cc3e64a358a5e28da45bc663116d08563378214822719bc0894205838e0812203c367080d249e15a892691170c2c44548a5855a2f8215dc2bb146912ee0b38be4882b12ec20a4171897605c2243c4bb090d120e25d8482883712ec20d44178976105a1d8c4bb07610ebe25d83ae896f12ec25b44b5897612d2242c4bb0909138627088a489bf137c45244dd89ba229226dc4db1149138e27188a482d305a4452416d82da22920a9c1531149055e0ab88a482b3056445244a389462292235c46b114911a623488a488cf119c452416b82d62292269c4d31149100620088a48813102445244d789ae229226cc4d911490ea61d488a4875b0eb445244d589aa2292268c4d1114912ae25588a4895b12b445244a7894e2292252c4a5114912a625488a4874f0e9c452447188e2229223cc479114911de23b88a488eb11d4452415f82be22920b1c1631149133e26788a4881f103c452447388e62292209c413114905960b288a499ff091c2f948c1803e0d84460864899e314d46418fbb0cb9339e28f829e99c343bc80545a98c6e16a432a4b05872a114c2664a85960a2a12610caa306aa3082668c4f10a623bc45b44c27869214a2520c5d10a6a187c30e852715261ac4524865d052a0c3a05bca41000a02da493cc27124d332e3cd860f12a6224a660cf0d12d128d629f8411146932f615780a7105d32d61408ff094ff25c44a6845d14fd16ee88581b30b75328e1fb8f870d6924de3078936994316d42964c7b8cd224cc7ff4a3798f628dc64fc21b187d324e323881112e2) (q (ReplayFast.packedGroup 6 0xd9445142098412228c05782af0812318c55981b503720954024812706a22f1212ac02302d2037a104d11d114507860958df083af035444f41d3866e2b5c3cd895314410656840884c82f707dc0ca410789ce15cc33487d109fd035606a80cd03ad035615781d301aa02bc89240d581aa078405380070abe035c0bd810701aa0784053818b079e023c3cb82e515de2422083c0d503a60abc14d8a0b03c6035c320855f02d6041c0c58543129606064328d83097210bc5cd83ad09c5041e06a910703c103560e982af11ce03540e982af0536282c0bd83cf01ae19040bf818903160604104894b082a360c26c8b9b171e1b4401e82e5020e18fc26f843b097108260c581d3055e0a6c50581e301ae157c320854283b30eb42a141d383a606c488341d383a60bc417e82fb055e06d485780df0362035c0bd83cf0c82157c45880072102227403f884d0cde420c455820906a210547a28bcf08f610dc217885b197222ba0e9c1b5215e0abc0e9832e82f707640bd88a084131024104417ba1620abc0bd825514990a6e17d8ed683c30abc14d41d983b2197c40180d703b20784320855f055e001c0bf818903162acc44488e10a8623744a588eb21fa3f840b58d8311d22e6c17283ad113212ea401c0d70abe0abc14080a715d6285c1528cd911ba42bc17888eb01be230c87e866f0412420c472465f810e197c00380d70abe19040c58543129622c232fc55f06a23b5445180870cbe103c0458803000d21960b58d831a4e2e6a401c16b03c2035c320855f055e06240c585431b062e6c1d68769974a138a32fc0d721fa157a2d9cbed1ad2374a14dca171879035e15780d7015e285c0eb90af141e037a06bc8ad0b66029c50082af0b6602ac32f80d501ae0a6c2af8a0b114a104c20880930ed2200c48388578696438c5c3429b9416370c14d832e8ed3197c209855f21be23bc19b84e70a061f4c3e786cf104e2b5c42b82d705ca22744c188f68cbf16cc3b480cb0cbd200e4858d3b12091da606685b28cbf197c5cd88028cbf0abc2d980ab1416029c2af88810ed2001c32f8a4c8ed3219444082af0b6602ac505855f017a3994452892701160b943b488f91f0223aa3b4c8a7122e1da424988f2924f16cc053896f011d245e69d8e2b11ed22061578b551159219615785b30156282c053880305fa0a6c0f18865075a3d7c082c4e3020a2e92432c5b3014e157c15780bd0cbe2c2c7328659011e18cc08284dd091a1da447c88eb1102242a3b4c8a70ed238ac479888111c91da63b4888111d1197e003818b0a8516ce1578a17215e075c06f85b3115908265cd8265142e42bc15784d9171e082408188988b67075c20885b30825075e15781d700462e6c15245b3942e42bc43282af0abe197c13389290a82228442981e3033216cc47c8f7f121516ce4518f7f0b66242232fca17215e21942af865f11ba241e87c88ea90cb0bf445281e11a6d197e1578a231162157c840865f08a2228c1a584931b39197e32f886490b70d448588415120e23843249081101e204442d89b5129a114487983d2920f190c4078811136a25348798e291141226601e86d1871e1b4244ac8ab0a7a229a2dfc34b0e9e1e844b18bed20162c6c28d81150c1e16fc16386e501ce3db2401c2af065e3b1c505455f8abe008c6c4455f9b1201144c9853915e22cec49381b9055e318c5fe8ab305fa362c0c4910b100616d42ee855b0abe225444c8d79146d226631d8b4707b61a6244acb3b124e35e44558907112a245c4758899125f190c4978c06912b2254321880f136a1a8449b866f1d95241e483890b1a46231a6c5c1b9055e239e63191070545225648388f511ce23fc44a4d8998c628f21bcc4010786350a1bac37906ea0d6a6c2c16902ae0122535c3c7000d21ee2048c5f0d5e019c43d84dc942304040b749038d5e1acc43dcb9514ba08a430d47e994ba317a3d8c23f045e1b1a38ec48d09b91b5e25c84de8da30d9c1d384df024e12e2336c3a709bd19ae50884de8aa719ac2a987168b1730fc2954465877e027c1f5439b85ae21320fec2d7113d05d6608889e828314cc297887a80af000c65c404d913a008616c889e802f0b644574001960204dc249895f0f4226d448f8a550d4a29ac050809f0c2219b4335828b0c8e0fa410b88190a261ddc3e2839b0986013436880411bba1b5c38e837706c6005c0108001035d013624989b514aa191c40c87c50cda257c3d086a50cd6247c0508a6b0516085c30883e90a260e6c26184cb102e1e1c3bb881b0e6e027c46d890300ae0504026836306ee1cfc36086b90efe17d43d887e908ca0cdc19c858b0d7e05d40fe421b85562e6c0b58413065e2bec32c80490c46086c14f4d8382d60cba481c493120535161228d449aff180434c4237846e383a64ec3b7069632726bec2471af92b966d48ae51a6935e615481b91ec52f366a786fb051602540ce86ba934314c44d04ba397362e8c5e64d758b021a426b6ca05129a15cc6e64d69842e0ac2695c94d140a34aa3f6c7650fd9359e4138799173935962098e648f0318ec2398698886319fc21887809ac312a44f383f695e32bc46afc0a71401357635883ad17290d76324834b06b935662e78cef095a34c26abc1f705d134fe2de8c790bd612341c984da9a3f058c0244cd38a1a0e0c301495992b2) (ReplayFast.packedGroup 6 0x1d9c1a0490790321ddc40d86d300360d8402d80c6920b1afc05086c687df0d2c80583ef077a026c4eb48fd94a61e0247cc401132110962128421098501c603883ec8dff173c37f8cee91d729242e88605150630c2473ca490ba214dc61a8a0b0c09239614c889a9187100461948998cde0b1c3878d4c87af0cdc1eb8e670f35054e0a98d1e911336142714881a1220ec2432c74f136a1e7a42dd10b037a235242bc24314f521261a78ca0908f226c00088a2905f0b9444f48238cde2eca401c3a10be91fae63989448fb71abc35883010969044609a81108fa3335c5f1479f84e619bc1638c6f21d11da609e89fc8eab115c512473788e20f8a39ac66708862dfa38fc6151091045e2da8cdc822302640888497022d053e01a8fcb029e1fac3634665897e275c2e18f368a871994344857f0f0913d62008542850713d414186308e0726a41fc46ff8d62049c25a416782ce09ac03543bb89520d3a0adc6150776211c0ad46d9834a26ba2ddc0030b751b462da89a509bd1a9650582ae8d3b27e439884de8cbf06645ee81b88b9310046f045bf8b8a068c78b869d0d4916ee31c8c688b6713dc36c45a980962e6a2bac9dd08060f0c1568dfc8acf22a429a85a91509157e0d388010aaf25444b5454d88a23cca2a1c16508ea3784149838309c5148e15b8b5489df071c260c3e51eea270225ec2ad05fa2f8471d8a83095a3c6a21dc34b107a0fb4805876501363a6221cc3c31ac110565b387f687d3438c816848d0d5e16d46f28515097a39520c7c18f20590d960d285730cc62f7c77f89630fb610fc3fa88351a7d00ae1a5844f0dfe0ce4199836500550e8e17e86b30d6a18a433e85db044e0a7a1b2c7a112c62fb45ba8519013e2cda1a9c46d0cf226f218dc46d151d0c0e23988ce85d341245764033966a208441688270e6e1f3c019402f80e602741e0402d805e00b41398c4085870bf450f86b5057719fc25a42af8e620cba14ec0b304d310044e2425586d6176a106cf051e4d07661a585bd0d4e20e441b87890f060fa430a81768363155c25c41ad865e0594176418f891a13820b9c4a709bd041615480ed96f62802068c43908790336252846909bd02162e888d4804f0abc013817301a202141068254810b009c07680cd010a22841db88a7082622b44fa8e2881a3009c0b9804301da033432d88b1010a228445383e5031e22ac1a98a8b075a041404282af01a23dfc5118007033232d2082c1690209063e4418085004e03b445380cd11420cdc15781ad031e22b20d6c413204e013c457418f8aee0f943228811102e28143c384ff1b56139427385b5037223520b9c0ed019a196c4588c63174d03360768027010e022c0038173019606240c781ad03620764066423788e6138a0ecc64103b2103c3b482690a8506c64b788ac819b03b40d6818f019a0abc04380070312220c0d888a703c609a40ebca1b115506b606682af010e001c0b980ab0312220c0d880ed114e02141f282991662442c46a88ad115616d447e418f855e021c003817301560624045804901aa0c0c1744173819a021c003808b004e103c06a82af04aa037c0ab804903120a72066c087000e09fc0b980ed114e02141578287038e003c01180cd174e2d3445884e70696033c3249103101e206424c89630eee307c28a835f0b8a170c19a81ad0e3e1e12076c0ed0316001c043819081db009c04282af1162359445680ed033206c40dc80070502029c65e8a3f174e2274025802302d209540ca840f01ee22841db823711560eb4545818f03ae2a0211bc34b0c8a203c4b18e8f0b7d075e27e88ab112a2a2c08440ed855e32d4500402783ae029c500808501da22c42498027115a075c0498643101e1e844da910107d503b60428027115a190c4088a05101e1e8434d88a703ae024c1f2823711560d4c1a58dd307de16d4246849501da012c2d9854d128d03b65ca80ed174d08de01388ad0c86205c3c388a703ae0b0c441820d814e3d7a013c027079e0abc77d841105761c0c45388ab073a1724457857310464462013c1d7014e001c0c581d7014e001c0d882af015608dc4508027116209fc5d380231b8622ac0258093041a229a11bc1d7014e001c0eb88a1010a22b46af865b1162229c0498189110608dc45588570b7508de32285770482203c40b8b150f421e1c2608a72841b0e7404283b7066e263c530852317de139c5af85670aea08dc72441d783ae0abc50a90fa84133d7442641d7a12a06e40d88085055e071c104882f172a227402581950286075c45083b708a20d9430b860f09de13b420a83d10f2a1e7c3cc874f12a21c243e082f1058a0c6c48d84cd01c608341d189570e79105627388a7031e220c19984ed028610543b0875506360bc411780e701c6275a20ac451076e389a1b2c2af212a06c4104819503ae22842288085105e22740dc819906ca22b420a8b3f115d105642988ab130a0e7464e88a686cb02144d58b1a85e3185c30782c6841300440ebc0870411021615788a3015e288c042835103722bac003408591460bc42058085115900464508011116102161b288a3010a0bc420288a103ae21321b2d11b114508261578f6483af082422881d711460bc42028011015e0d941ff873511610d9645182af015e288c1e5800685e30abc45180af14460bc4054800685e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac2b9816b05aa220c60387cf104e1fe43448913087e26ba08bc573066e183c3318669112622c444e87cf05ee1fe43588117065d041e44d804f113e0ae439c865d1df60cdc32080c10c4214d408381db05aa0b5c4588883109a198c62e41079136197429a852310d206941a8889d0cd209cc02f88a307f6024c77e8745140a38b2027cefb066e190406086210626033c4588223009e22743348273020e22ac11283511ac2228c1db873b10d215041ab42258c3a187c29a8c6b148208945dc41078cd2190408386fd105a254463088690a720d5e4f5865c809f088c32080cf11623bec19b80c10c4218740ed88ab0ae60d5c02788a286af190406788b10952358462f86af06a214743af865c861f2b4c2b98d6e85bb0edc19b83d119963fe20edcefb0c3a187c16d848d095212b4451834f03b60edc42c83ad02d2402c27187a3087e298a16dc61d0d660c1c52e8d851a4d088e32080cf11623bec19b80c10c4218744c7844f11560554092848d14de1abc1a884e70b6a0fdc451834b076e395428a41558c82030477d889d0cd234e2092c64101823bec06788b1131e22ac2278337017a2e2c3ad87bf1372213416d88830b022dac67886c501a72fd4434407585aa220a021c04302aa0492028c0511136229c06987fd044622c432a8b5b0cb221a415c889f05ba22bc187889d0cd209cc3a0873b10e21d141da88a30ea225c465184a9058e34e479f842900ea0f02187c6810d6217ec2ea85cf0d021ac42da88e3034a22bc43688830aa20b6c1878889221a1f82187c6b10b6a238c3ef87890fc22544359848d08660db418788a1195e11c2187c3cf205a121462f88a285bb22c45ad88690caa229c3fe909b0b6a17dc2e788e314721f84219874d06da1d0423e889d1142391c19b89768447190411140d38c82034c111c0cf1215034e45388ab00a2226c05e88b10caa196415c86c5113e21a46b18fc5165a034c4578573155e227434084890d621acc2da85ed0fee25c41118d85095a1294024836d075231fc2714223915e15cc1ce89bc81a722c459680bd0cb21b1443482b9113e426c56a85b50bb21acc24680d3073a42143ff87c51ec20b72069cd85095a1294024836d075211dc2714051817a229c37888af125622c432a8ad5204e0ae4362889f10d201444558d631f8a034c60e831681a722ac44f80d3073a088c16eca390aca395c5c24223887e325418b884d0ec2050c3e284c91b623fd2069c8831c8e2524069822308ee24b2111c3b306da129423484da81a7165c2eb87b90d5e088c256830e80a3226c81382b9113e02f436288690ffa0144451835113822a8c554823911060b742d08c95113a28e442682730e8210fc06989e50e8a1d2c17a814306ae1f144508c71098927061a887210e46257c5028fef1c5a024c4e288a080a306944388273113a0b74441823900a124ae32080cf113e0ae481346f18de2242e44f82b90cb11bc644d88a70c82033c45889c111561ff45ad86590caa0d4443481a50de221b444180d30efa0eb452e889d0cd209cc438873b1216228a3bec4db13ea12b435684a506da168c69840d38efa034a436c23910d91df62fd83a709a21abc677892a81a727d406984ad085e1ab43be8bc106d9034e1a884e101a605a41fe8a5d11462274139887093eb16446ac46f193ea160444189fd151a227416d884d195e1d643ad895f12e21bc24fec44f08ae444a4facb6b1142264c7f18690938315cc3af8658937b17847e28e588ebf178432080cf116202f436288691f8a3184557875b0ebe22744b88787060e1a445c285f5087e36144d7c39309c5264e22b911883df227c32080cf11620c1444e866903de0c5a3ebc6af0b6a35020f7c1ef0eb51f1e5ca829e89130c1c35885b50bb21f5c471421d843a1ac20ddc6270cc21f1a059cefb006a227c1568635114e190406086210c461ce41a88d6107ee0fec32e88b1095602cc6b186631506109c14f82af0376001a213c3370c6618dc17c8b9b0e620eb4271843f13263c9c17085650912109a49bc83f003e3bec31a88a70f4a20fc31a88a71df619040608535134a24dc4d4c6510e72279a4d2c01f066e228c4b5c3b7013a34b249bc287003e071c19b80b706920f545e940b78c42187c05b43d58ee225345028ce902b60f523c7c739056e21a44a5884d057220fc156889b0c82030477d8635114e263c455861d064231ac1708ae511051ce632080c11df618d4453898f115618dc30e861f0e7221a429185410f321e3c49b49578cc6113c7d247398c82030477d844f0e72255c426478f8c82030477d8635114e263c455861d0c3e099c29185410f322a4c786878f153a3c0249bc417126e2a4a3ccc641018222c43318efb0c6a229c4c788ab089e099c4b5883f13260b84426813d0f322b5a4c9cfa511051e6633187950f3226d441387c10d421a2426685b50aca419a4b5c641018222c477d8635114e263c4558541214a447a4abc64101823bec31a88a712ae41f445849578c82030477d8635114e263c455837f107e33c477d8635114e113c1eb494b8c6a229c77d82b906fe20fa49bc635114e3bec4f3844f0e72249e0e9884c8e7318d44538efb01ee0b5c44e873919c5246e4348ae506fe338a48bc5771e990ba61a584e7066e0ba464e490b876a350a461c3c311851d9e02688ae8683) (ReplayFast.packedGroup 6 0x7a606e8aa1114e08ec208841304e222843308d3881bb07a406e883e83d307a444f837b1146194c3288641017a080401a807b057a2284147840d0ace0d2c10183e9968a30dc3bc4203913e0524320807b040200d445085670696007c1f483f10b6a080c213860d07260d843b7877312c61f0428a851b160a13b43494427913e08ac57b42038696416410143f18c06424c1c98b95211226321f4c1d1003e0d2c0a485a30b3a16441b688a70cfe139c1cf83c187821d0c606819f03460cec6a843c1818e1bcc3d08f2f1ba50e7e025839f172a2fa44c641d1803e05240e8437b8806102c1a2c8a1064f00d441f41e98ca2276415c82ad10d220fc44d8295064e229c1bd81e90ba228d48558f9283d319444ec8869057220fc156889b052a0a3c1bd84031142113c19388a70ca60d440f483c10b360d121e0c331034a007c45083c1113a09cc1f48cc10c4a189c6f98cd31a6a1aa439083ff12be2eb21f4c26b212618342da83931a320d8c30a86d90edd0f063408fb112d242d41a241e99512277c44e868105ee3ec43598969095e09ac0f4836c8777361c390437b855a226c15c883f0ca2276443488a306f63dd42b3437b857220fc156889b0ca22764434841705290c9e15c86530ca2071c1bd85d10ace2a1420b83f1215633bc35a836d064e3eba1bdc2b9107e007c156889b1eea228c201831d8f4a228201cc83f00721944206865313ce303c10088a111462a1443480351eea227c156889a807320fc320803910d201ec291889e80730c7441f8039006a0c3c44f435784c2220a18ec7fd0ba2291c30e83bb0d5d0c3e156889b107e0d447ba88a31ac212a4313904a8073007c77d88a10caa1ff427383510872228c7ba834b113635ac44f830f110600e433e867f06da0e9c68485a3095a1aa46984039863a0d5c1b2836d08e20e9c684877d095a1ac42da85d50a2a01243ef80390eee2c1c1c84365894a119c0338b950d650d5e2e78d5d13e90c762fb86af094a39c2187cc810e090a3e4578675051e13f40ed830f114210343c083531dcd0c3e457828f03b6298401a889f055a226c14a87fd0607007c3d24295838e279c60788a31eea21d2147c6750bc2229c661853b2142120418a88a1006a227c190832b05ca1acc219860d099e0e14241423b94c2190411d886913d6257211dc5e1115e19d411d889f04e2229c661853b21422a844758c310826102c15985b51146226c1a581a50a361f844a8874d0e82227472382df047226da138c1c709fa013c0ce841108163eec45088a304e214d45428cf084e30edc19b84e706960fa211dc8af14c22c347ed82b91142228c5508b53076e229c0ce82e5109a11446cc41db915e29841008869003e076c4508035113e2b6c3b88bd3069221d4112ce2d04471f4c3678ad71821080632089d903ff316c44f41db817a22bc33a8a6109fa071c2b3835103b6227c10081ff043711f45ae4201838e159c33a869b06a63bac20188a31eea226c8278c4e83b729840e3856706a2007c05e88af0cea1a6c0a481db03fe3bac2d081d083ff0db42e786ff0d62100c4ee90410245069e434814911563f146be81a683b7190406788b108fa28e42d581d196f2220a005c4fd14c222bc32085e10016227c06788b115aa067441f803518b62284434840d06a611cc68883030f02195415e83c31ac60d3c0e8836d070e138c0958ae683a32cb414a8b2a833b104c027400b8016103445089e711460edc4578e2901af1e6c4a98c071e99002e18984fd14c222bc0278d6b107e226c0ce82d9113a0b8c00580d710d1002e00f827308e6220c4178577047a21340e887210e46257c2758733140a1f9c1bd823b03fe080428381eb00160cc46a68b2f07c60a3c1da8076833b22bc45084fd009e20fc1718883033a21a400f823d1f1d067645780d7856e409a028c04f107e0144434801f0c82033c44f8d6b114e226c2b980d70b8216e40ce822316e6123410d88a3093612640ed831d06c6308c3b7824912be1c6c36e42238ae62d8c419421b8cc6033c44f821b11421edc426816509ba138421f83931a25086e067889f078613d482e83f8833b229c2b983650cc620fc19883371142067445183c30b9210fc23384710d120db4410895f136a30cc5b9889d091a09c42d9419d866a15cc00f809d0436126c24c8bbf0dc60e842fa8e7310021d340ce8b1d04ee3cea10dcb731d022dba0edc01f06763ef43ea87d30e561ddc64885e706c5045e5b788a281af035c4534107847a01d206bc6631bfe1a82028c641019e227c15b8658809f013c553861d009e229c3208051113e033c45880d702aa0c145f4812481af013c028889f114e3bec31080d706a22b8484740d78c82033c45880270566197477d80c10c42188c29a8521152222ac7e288a302d215cc1db82dd087e138c1c985f50d921fda028c04f0566197430e86230c82035c39c816b00a20bf450f84bd1aa9014602782b30e72190406b821b0cba3bec06088a71162198c0288d6304d6109c6c140518c82030433180d710d20acc39c865d1df6188431185350a42076c45588a3113a0b740198ce4809f229c320889b00a218740608efb066e013c44f82b90e7205ac08388ab0ae6045c685857302d60cdc413822311621a3c21f84dd09520c3c4514223906a209c5b98689091a10fc26e41db90d2)) (q (ReplayFast.packedGroup 6 0x220c06e85b505c221340aa82e3115d05562b98755189a17aa099c54d19c5037601c88ab016a017c3c7801517ee21a411e8883003e037420188a1131e153463388ae81bb00e445580b500be1e3c5fb8869047a220c00f822b11460d3c56486530266055444d809d01ba0bdc170889d109a09cc09e8b5881bb1ad415d86b0802b00e427e80b50456017c3c784e701ba228420188a3069600543a587df0a2a3b042da81a710d2358c1cc8c4f1135069e451805f007222ac15b8133113602740d3812b065e07a617b81db97d60a320d3c09d177611140d384950df61b720d3c6cb1be1055618086b5023a0cba099c8a5061a0b0a00ac8a30696017c05e803911561ddc55a8869056e005444d888b0746229418682c304aa12d200ac34b0eee2d14748809d035206ac00a40dd80be00e4455898f0266088c45740b580be1e3c01c88ab073a02f406e8869164e2fdc45384e7016a074445781a7122e228420b85ef066e2b8c2da8aed0f9605544f0851312be226c7f5889c816b017c59388a70f1e2fdc273803911560e7405e87f50fee1fe43d08963140a1dcc09988a1016a228c706834b1e82006c7bb86ab0a2a085c19a8e4907dd04ce4c78e0b15c5037609980dd114e007c01c88ab00be0e740e888af034e22842a68c10834f100c0d341d18ae62e120d3c69b0cea245c2f785b50fb60d9c1b58eeb05c616ba099c8010e562bd206ec0391156071c02f80dd0ff21dcc55a834919a200e445580dd0ff21dcc55a87ff0f8a1fdc4b887f512be017c1ce834b1146100c4508133115e113c261848d02e21acc330868c82e30bf417b889b0e822272099cc8f1001037601c88ab026636bc00f8039115605c44d080dd03320d244ea81ce82e3017c05e841713c2227401c8155113609cc0d283bb208505561568a1f074618a41f98cd88267017c01c88ab0806228c1a78dad0b6a03747ba889b055a287c1618e390745037627885310a49017e01c88ab0c82227c01a8c5b114221a47e2805f06f61034451834f003e0374453813302a9037643480dd1155055627885310a4a14a42da8199101a4212099c39d003e38342ab877880bf00e444f864118b63f14434803511423bec05e88ab0caa196415e805f0a620d440aa8439114604cc313867d0cfe0db454b8736826722ac0aa803511420d940a28133115d0516632878082670d2c00f8035114207a4720812b02760514099884d08ea1374271848d072638343b787730f42258c3fc900b0d5617d41de857913ad055601a88a10292157c313867d0cfe2a5c70a89be80bf190444f8c5b10d200e445588a700be03760d386810cea227454f88ae80bf00e4320889f18b600d477d86551ac6229c05e8659057a22ac7e288a1001615cc0f78b2d00be198433f836d0dfa2c8c238882d0726254476284e280bf00e4320889f18b600d477d86551ac622ac05e8659057a229c7e2800b03de2cb42b9886911421f5c1b286b1095a0db42da85d912c211c41d485ed09c620040a989511a2e213201cc64100be4284027883f0072148c0ff403980be4284027883f10d200e432c865d0c3a188477d8535006a0d4444f878f1e1a358439888a3097a21f201cc0dd00be4284027883f114e00e40aa8efb0f1e00d444f415580be428402780dd114e00e441f886902aa227c15e817103b6114c0e841db913e05240ed889d060a1acc246896483b719a44ba41d180be4284453804f107e007c06e80390ffa055444f814902e2080422181d103d2076a100c04b073e415c1a588a283b7076c4eb41e98466068c4ac8c9883b7266c77041d197ce326a0b8c6610cfa19fc1b6836f17f61bd437b89710eba1a347708c991936378c7cd415580be1ff4850804f114e20fc00f82ad11363dd4451812582460c7206ec05f2142013c41f88af14c2409c5ad828f10d1017e06e8aa1114e049444f805f115e08ec33a8853107e3c3443481db0e620a5425e889a80bf0374092889f02aa2a8445384e700be074441f81711df6228432b895d081a100c43488a31eea0d2c44d8e3b065e0c3416185b50baa145475c87d9109a28144b88da911060b545a8889c82e3074441f805f01ba049444f81551542229c0f488a31352279c32b895d089e080c1978201008a011c78681710cc203dc42f8ce284072a0c2fe90b8840321a41978eb906fe21320f4c3cf03a2017c092889f01ba0f9420b81e910d22c941338f0d055d07a61e781d107ca105c06e8125113e055455088a7066e20fc7ba8da5113640b425e848d13f21cc20e8c0dd1542055445384110816104c45087071145017e06e8aa1024a227c0aa88a705fa0bdc44d889d0cd209cc0e8883f0816104c43c88a30f1e017c4ae886883a3049444f82fd113603740aa81d11df622844ae8403169e21a20e8c125113e0bf444d82f7113a09cc33480dd1542055445381d1114626a44f3895d1235074627383b71f09055645485350c3e1874549412581ba0dec092834f1905049606e837b11462a84453864109ce0d2c0e8886912ba316c30e80c11df620fc1db833708260554227812517f20f420e8c0dd1542229c1bd88a3069607a441f8035114210340ed83e90292007c1a584e7078207447ba889b003e0d2c27386290cc219f433f836d1396217410089630a2a307c2da819904c61f1a100c7591042326464d8ee113ad) (ReplayFast.packedGroup 6 0x1e1c84e86ae81bb19044f58a58811b26144e882b30119035e552804e80bf005441f802b113e00e44558155009e18d44c28aa710d23f1444d805f1466227434080d70d661abc11485b51b0a13841c985f30be21fd206bc48d09522ec4451405f802a20fc02f867502aa013c4c288690c6a2a9c44d81a5005600e444f8fc506a222ac06e895f01ae1d041a5889d114604cc45082df110e21320b8c9251135055601c88ab002a20fc015889f06f6104420988a311420e7402f83b7069618cc33a8155130a21a47e280dd0f42258c8168b750fca1aac24684950d5e16d48428e130fee275c4a687ae82ab228417488a681bb19d43fa80dd20922e1202fc02b113e005441f803911560d4402f8efb114210444b78b0b009e226c4348fc51466069444e86810266228c1a580d7137504ce05483c30506001a02fc03911560e74457802b113e005441f844f131e229c31a898510d23f1402f88a3159e226c51981a5113a1a0406e895f12c6035c09985b5124904ce0d286af091a2ac426186190f92271c3958355039d03761ce87bd0fea130c6d8908481af257c4b189230a31017e457844f11560e741db834b1c12123402f86b30d5e08a42da85db210a384c6db854b0fea1fdc307896312e21f9466a8e4880bf0e741db88af089e0d2c704848f092a1a0433e867f113a0db44c18b2106de2084413856912c61dcc3b287e51f721b72015c015107e00e445582b9161a228402f8b270c6a274443486591fb6104c451839d076e0d2c06b86610cea22bc2278e09091a0e8c44d81a50055035e00a883f0572017c4e886351fb6228c1a58b0d11420edc01c88ab0cb2104c1ce80d7115e113c704848d0d660bdc44e8d671305035e00a883f0572017c4e886351fb6228c1a58659082600e458688a11af6035c06e85db05fe25cc35940dd91460d2c4b986ae81af0da41b58c0505ca120a02fc015107e2c3445080391156229c027819d0816228c4c78337076e22bc6bd80d707a1005601c88ab017a017c00a80dd114605541ce878f0cb20adc434801f037607444508171114e0cdc1b18771140a04ca0b8c05f002a037445181550f1e06ec6b58659056e21a444d8aa51a6a1c84394895f02e207a42468d4a83d302f402f801501ba228c0aa878f037607444508659056e21a401c88ab073a2af43e28acd109a0b9473088ae83a335ac73d41bb802a017c0aa878f0cb20adc434801f0caa35ac44d803911560e7406e88a306920d4455a8aa50a3a1de43b88773114e42ac3698a0512e21fe466d8c090cea19f4457836d131e15cc0e8836f114224542f58249046a06ec4eb833114ed04ce00f8c070265055606e88a3002a017c01c88ab0c8212a40aa88a103d21acc527816d00ce138421f839303de188431a80c11ac2229c1a483370ae6340a0f7c05f01ba228c25481e90d66293c00a816d09c2019c1c282fd0d5e02f432a8659056e21a4187851d0bae10c41b641e981ba228c254801500be1874313867d0cfe195432c8d6106da0d4428e86b5149e0ca41d484e082ab037445184a9002a017c05e86371ae60f0c1a883f9154a13d482e40dd802a017c01c88ab01ba3bec4508d6b0cb2226c15b809d10d2007c7ba8aa5114e05542b981ef03d211d40b284e309ba129481f897104460c8410142238cfa06ec1c1836c83d3007c04e81e90189080e5558b2d0d66080c25684a500920ea41b641e98ae63dd400f809d0de61bd437c895f0f4228144b8877503d2088c1b1833103761acc101848d09a20fac1da83e2844721342b9839307420e5c10186610d0206ec44e833119ea1f9c67b868f0896275a101cb2d15561acc39884a509c60806238836c83df229c0d3c39d0ae63ca46718913112e1fda0aac01500be037477d8d6b1136196415b88691eea2a94453801f013a22841f28039115622bc005867506a60b943ed884d0bae04f41b680c708fa1bcc19088cf0f421acc1da8c5481bb005402f83b7034e226c04e81ef154a229c19b8155056e03744344155802a07bc55288a7034e226c32e853902aa21a20f7c1a71136017c7ba8e7710d21e8c5938872834f005402f8039115619046b582ad05fa188c30e86350182197414f8a1f114e15cc0cc8a2f0a3d005602f80391156005420689e71142228c0d3889b055a07bc31a89d10746123426984cf095a129481688a50f462c644a68971110608044578c6514710806777884d03ff0b5c4ca889c83df017c0d3889b05fa0ab400a89e7114610344508039114e434c3d1877103de21a400f8bd3069607fc35a86b31e3618a467341ff80be069c44d801513ce228c01c88ab081a228445384d3095a229458c88ff110507be14c83b9172d069e00a89e711461034450805f007222ac0f788a70016434c3a281a683df0a1c59384ef10d1069e00a89e711461034450805f007222ac0d38f751cee21a43d18b27140a268a0d3c05f002a279c451809d03d20a1c20688a1181e069c4348b6102aa229a0d3cbf70a720adc30f8f1b142612b43524155866e02741db80dd803e34b205ac39309bd005602f8039115602d400a88a7164e21a411e8ce3007222ac00a88a700be02d45938869047a220c17188af073a04f43aa84570f7e1f0c4b8834901ba0d2c451840311421c4441540dd964e334200ac0b500be1e3c01c88ab073a00545fb8869047a))) (q (q (ReplayFast.packedGroup 6 0x226c4348f751146007c1a883fd0126127c74b4043802a22c42de8641019e227c019802b05720674209816b1fb619746b588a30a7e226c1a58869034a2ed43ef8789161a22846c0902d0126123406f8abb1de500ce2f08015116200cc41f808d21ee102c0278c03006620fc00a88b10bc2023487b840b009e0d44054805f0cc61904067889f057200ac43480b3114235cc1e18ed5138a1234021889b012631e425b8007034a20ec21b874d0506435a059c033107e005445885e1011a43dc20585bd06a2017c331839d089e278c24683f7076a270c2bc85691f6e10546d6408d80be190400a88b1019e227c019883f057227444b688a7131e228202fc641002a22c4067889f006620fc15c802b115e3f6c7b580dd13a225b443488a7114228247a64033802a22c432080cf113e017c4268a51002a22c4046866f00be213401988a10c82033c44f844f01821a244b880331142113c00a88b1011a19bc32080cf113e017c42680b310d2263c45380c10d12208429f82b70fee386c2788bb301da226a060c57b0a9d02ce00a88b1011a19bc01988a1073a178400f80d7089e263c45380eb069228342de89e302660d8c199833901661efc3fb89db1c362f2c06040b3889e0e742de89e30922125c4a68971103e1a242b486e3128a067c0594133889e19bc3b787710ee626d44b887c1190a335434489db018103ae2278ab50f861dc43b9813512e21f043fc8cd50d123b6c2b485e309221b8c6d640d780be213432080151162033c528889e811b023444e40c18ad23052059c44f0cc6007c0e787230e521c944b887c50ff2335434485e31b59023632080151162033c44f839b00bf00cc450801511620e7432080cf0eda27dc4348a99114d00ce00a88b1073a1904067808d1146124c059889d0cde00cc457882f109a04f426586d50f7900ce059889d0056190400a88b1019e227c0468f6b00be226c5fb8869055a2744453882900663d42059c02b0c82005445880cf113e02347b5805f11362fdc43482ad13a2229c16c81a7115d017e02f808d811a0f0c201801511620e740158641019e227c04983f9138a12341a483511ad62fdc552889b10d2229c04c801f156a26343b78773027a051c61987c1109a227476d82df188622ba046c403002a22c40158641019e227c4ee8d6b056e21a400f80c5080602f437c8775156a0d24742405f802a22c409b88a28073213432080151162033c0fe40178072190444e802b002a22c4067889f002e21a459382b705ae2574453884d10aa22aa00bc8250dea2b6c01c88250df21dd44538017038e0a1c5a283491fde2d8200bc015116200e441286f5129a190444e80cf113e017c19c8fa9002d017e00a88b10072209437a894d0dee0a341488dbf179a09dc13a81a10db6312c63986bf0e0203aa01cc641113a00e4451802b002a22c4067889f13ce2bcc32a82b710d2007c06286f30dea2b6c45385312142127c4554039802a22c4143802b0c82033c44f83e5076e0d3c0108e7717ee2d8443488a7003e0cdc69640218c82005445880cf113e1e8c4a68021115e3bbc1cd40218c82005445880cf004100ae015883f002a22c432080c10cc618d44538efb0c3e033c44f8039011a017c43480b31156148c2a089a9181e228c06b884d1dde1e544af813311ca14a404e8199052104ce3d083b71cee2b7c44d40d79df6190400a88b1019e227c02f8869016622ac29189a911460edc015808d107e03043318635114e03dc16b889d19c6160406b889b11ca2b7c3e58ae281af09cc35e8b1c8167017c434808d0c82005445880cf113e00e477d802b107e18d445383370182198c30f85730f6e213416b889d1a7a239429c865d1352303c451852921a602740cc87451df9017e32080151162033c44f80391df600ac41f8635114e0cdc06086630c3e007c059864d1352303c451805f087e1174426816501ae22ac86987d90ee220cc58883630a4a0e4c36840d78072190400a88b1019e227c0608efb00be11744268165087e02cc4d488a30c9a02340158635114e18cc06b832f05c224dc44d82fb09b2137c0d8860c81af0cdc13088830b0202de282850680bf190400a88b1019e227c05989a9114600e4607864d005620fc00f8635114e3bec19b80c10cc6187c099805f02aa0e4c391877111562f4c1a585290332083411581ca816700ac41f801f0c6a229c0e3808d0c82005445880cf113e00e477d80c10cba035c02f877117a602dc4518155115614d405989371135055619b86630ae63fe43448615162d02de77d80151162190406086630c6a229c1db834b0a6a3fe4455408d8c82005445880cf113e00e477d802b107e18d445380c10ca20adc156864f10d2226c00f808d12be035c02f877117a60d244d28621016e0fec0498fee80bf0cdc4a68a0519d2017a099c01f066e34641b18771129a2814674815a81af007c19b843f08ba21340b284e307260f541b1408d803e0cdc3b7808d06c610fc22e8393109a0594271408d866e1e543e5893f00bf056c1e840399df600544588641018218d445380cf113e1e6439c88691296255c671402b8c6a190400a88b1019e227c15c87390339005600a883f0056227c01c88ab00be035c1bd84110826228c45083b7011a229c4c78337115e298406e88691412220c33a839d222e0f444e3879b091a) (ReplayFast.packedGroup 6 0x229c2c0805f103620444a889710496245400b869080bf002c56c40218d0e206c408895112e20082028cbd90c8e16142b8881b0e6a25445c440438c8e1cd440d881112a225c4125803990ee114c4204033805622ac30e848d001622b425488a318d61ac42da835d0c2a3382015c241001624ea010c8af110628c42c0824b0d2222c434584a90cce005e2298876802b09cc536400b8c82005445880cf113e00ac00588ab002e229c01087fd0a6a2fdc4548c4f10d20ae444d883f003e00cc01c88a313ce010c04c809500a22b6c19b87450ee23fac3f38bd31e7a2242028c02b0c82005445880cf113e002c455802117ee21a401988a9002e229c15c883f0ffa00e445189e706fe013e788884c808700ac32080151162033c44f800b115600845fb8869006622a400b88a7057220fc3fe80391146279c1bf884d0a6a313c44d88151e2100e600b88a700660cdc0158641002a22c4067889f001622ac0108bf710d222a415c883f003e14d4627896b113500ce0158641002a22c4067889f001622ac0108bf710d222a415c883f003e14d4627889b0ffa005c45388a1081a100c4518493013a00cc06286f30dea1be43d08a050d9a11941f588090c2a0ef463b884a806700ac00588ab0c82005445880cf113e008429a8c4f113622a415c883f0ffa100c451809d081a124c5fb8869003e00cc06386f312be1e846e74033801622ac01580210ffa103432080151162033c44f88a9057220fc09e8ce28043002c455802b0c82005445880cf113e00842a08869006620fc01c8043114210346b5889b02462d3a021c017114e0cdc019883f0072002c45580210a8221a400f84e70056190400a88b1019e227c606834b1146279c6b587a5113500e600588ab004215044348033107e007c00b88a7002a22c40158641019e227c01c88a300860ab4092889a808700e44518017114e00544588641019e227c4ee88a10086220c17089268087005c4538641002a22c4067889f12ae08944574039806620fc00588ab00421504434801f002e229c273801511621904067889f09263dd41a5889b055a00e48058b750b0e18641df8093013602cc5258f41113a1f843ef88310eee2d141af86e50dba0cec19a87850d7607b40bc4039802a22c432080cf113e00cc41f800b115600842a088691eea226c00b88a70f4e1e0c7a081991f9a22743378999106a2952019c0151162005c453802b0c82033c44f819d1fb6013c20880328043005c4538015116200ac32080cf113e008441f819d1fb62484019c8a31fe62282010c02b001622ac32080151162033c44f8c4f1136005c45380210066228c7ba88690a46103474488a08067279c32a4021817a00ac00588ab0c82005445880cf113e313c44d8017114e0084451812313b222841818868804300ac00588ab0c82005445880cf113e313c44d8017114e139c2498f75013a3cb44348e030b6a0adc13381990c163ebc81283b0802f0054458800b11561904067889f002e0adc015895c802f00544588641019e227c00588ab002e20fc15c8aa0802f21a400b801511621904067889f001622ac494889b0042277c44e8d350e522af4566839a8043008401988a3080622844348641002a22c4067889f001622ac4948017113614ec2788b69115e010c44e8051105a1b4c566803880a30054458800b1156008401988a308062da445786631142398c00b40438cde398c5d988208067190400a88b1019e227c00588ab125221a4260889a8043002c85088aa802f002c45590a10c82005445880cf113e002c4558929113600ac20989e7081a20fc45188a109de02744348bf71cee1eac010874d03b5002e0158641002a22c4067889f0066005c5fb800b13a22a9415686ea801700ac32080151162033c44f8033002e2fdc43488a7033a002c41f86630ae6007c02889e7081a228c45082dd14d20cdc869843f08b2111c42687a30ee220cc0b2836307260e8426f848d14e6026c4be4017806600ac00a88b1002e229c005805113ce103445189c91141005e021883f06a2190400a88b1019e227c019802b002e22842068d6b1136017c4348f750aea228a02fc2b71cc9005e021883f002a22c42de80c11146017c4348e37113639dc04e87ab13321d3441a87e3002d017e00a88b100da03044518043107e017c457834b0cc61904067889f1eea023444d82ad01663842060c06d091a00544588043107e0d4432080cf113e00cc01589e707fa2c9c6b5809310d2226c24f81a51a0e1c848218107113901b602f88af002a22c433185bd0c82033c44f8033005631e441d8839106e1d343c48783205a228c4f38b271ad605c4434405f802a22c40198641019e227c02f89e711460b6444e866f03b2010c41f803300be279c451806d10d23dd444d8641002a22c4067889f055a0b6444e834b0b7a0234059851b0f0620dc62340b381260664600408d803e0d2c2de8dd3170e36043b787a7034638341af878306e20e844e6406d8066017c4f388a30696010c41f8015116216f471b889b1cee02743d187a7133236044a687750f0620d40d581770d56183c0c580070d4e01b424c8cc5167229c202fc641002a22c4067889f169200ac32080151162033c44f8d6b113616f4434805f091a0b6444e866f0e82267c353405f8056190400a88b1019e010c41f889f1ad6)) (q (ReplayFast.packedGroup 6 0x302059c07b0cea02cc1d68a4f0183054c2568c7c816701ec33a878102fa02143988bd500161a7427184a90831021612c8bc680f719d4005808502461e04074847705aa0e9c58980cd0706087454d84a90b6a17446c2860d107e03042a381c709ce227c059835d00f508762ea821d0c11033604286750199048e2cf80e9810a05f433a836d094a11a4066c4dd00ce240a042c0cd094a3b9c04280cd099e28e433a8781197212a424686870016048c074829711c20edc67040e98cea1e04450800b019a12a433a84cf19721e04074812391ea23bc46988dc819b05f433a80cd074e0eb426b81530d5e17e42ea8a3900921884090812282a719d435940cd8cea03343594123887a0db2066c89f056605f40668035107e05a45ea84de819b05f4066812311410336159804502fa167c12e836d019a054c6ab88a105a21d5a159c67502fa2f5448184de82fb19d40be85cf0d5d05f633a858f0b9e002c256838b152a1824545817d11e2158c279854682fb12b42e7858f071619d416186b102fa0aca1c5c4ad0b1e19d426883ad1472012430f87ba8707167c23b86091626087454d437f9136005c457437b819e235a16bca831b05039e3348753104e0b14163868f03ca039c07182d686f32d5c458417b879e03dc27e808f000a05ea1bbcf830dbd057e0af884c815b008c05641cb88d2072a1b9c47510990d9611e857b17090d8e1ce897a82cb05944264347a1d2227219cc2b510d10ca60c382b2863b11c426f431b936a258c2df8c14861f0ddc2304115822a0fb2186c83d08c20dcc8364303a02a206a17dc6710f21045608a885085db04d44eb42eb84523612174c27316790b8e612860685c3099c1548c2e80b7016c1d24109874e042216ec2670a7a0aa401282ae85b7100423384a305261374398899106a228620f1c1e307c50b5e37289f083c70d1c1b383a71a12364c271418182d62bec541818082471a6c775812306d9036606c84e2813302640f142d58c72169423b8a388183238406088d0859f0e2c1c683e283ef165444141ad83ee06b2161cd3111050af60fb8588857707dc51341f183e2220a15ccb3311050ace0fb82ce83eb07dc0fa42ad9ce2220a14ccb1911050a560fb89fe840f081c441425384a6220a128c251110500f60fb803c8523165c441428f83ee16c2138c1f70b5d096e12d8882807707dc01d426f83ee09ba0f9c1f703e5098e2d58882832f07dc0cb426183ee0bb212fc591110509762d0888284ab169c441420b8416220a127c25d1105092e12f888284772ac47f7809317fe0a220f7c1ef0c91089619b8b8d0c91088e1d984e08423102426e420d8452176a0c4c189110508162de81fe8407361458941ff8c8a17c4407401d803a35120fed031099507be7bd881a8083010412741ed857e0cba0f4c649066e23b20edc95f136a3fac3508199194107662bb880a83a326cc32f41cb894613720e2c243100506ee31d831a836314f46f94171903620644a887c5063e08ac0b8405984e61d8c02c41a78b36334a0cec2631105053e0a7828c831b198c49a80ce82ef107c2304171887e1dea0adc59d110505564b8888f13dd04de2fa82110bd504ce233836c810b19d400588ad14de29242e884a9094a228c58f8ee7114e1e0447388a110d20edc324833710362044395894d07a210fc34c861f010a06646b88049075a26243044125804e226a091c63b08fa28e2087c69f0c8503b60768453170103b613986690c8e203c6a4873512be1d3c3e840eb892e3ee437240dd814a296c6d98b6881af002c45640d3819e227a063c18d1105030601a88448167210c01a88dc815b3e0c7b840a18c163ebc04dc3b1204a01140318099949a0712046c57b0bd901b6276855880a72e8469040519056220a021c84d03fe338a00bc00b115a0a1c0fb8687113e005c0218647101e206c408895f0f4225444b8824b0e2622ac5fa831910d2014401c820514ae22c2028c10f021a247a01cc317047e3abc87686e51cba27c480187848067016c0294017913e002c456805f10362544125881112e2005c39a8038802f227c00588ad002e01bc44e805f006622c434088a306a220444b8880f12be12a41bc88a1006a20fc20483fd10f6024c21f82ea806720444b8881b12a2203c4da866312622dcc18b8bab0632322c2c2841f1485005e00b88a700be206c4a8889f050e07dc34385e5116200cc41f820501a5005e44f805f102225c47578a051036254445180170b021a2c348860f0cce10fc27f8331066a0cdc5c485c9114100ce05e889f00be1794458881b12a2203c4af84f109fa2fd418b831910d2090444a88ab17720664148828b021a09dc78a87b0802f227c0158016804309046544017801622b432388ab113e005c30e880f103620444af895112e2008445180510c7a229c2c08a31127a1a4434588b1113a10fc309806d00661aca036ca5d06322c741d6812b107e103c27140519146002c45688a10a221584028848d21ea0284521831680a322844558011001622b42b0851111460edc30e8a6f062e0c64521810f19c1008644f80170c4218741438021114e18f44508011006a12a441f8c5f0d5e10242ea83f905b602b2010c81112e2005c30e800b03ee1a1c27e8581004228c431f893d0d2222c4200889d087e019c3f44017801622b402888a10c7a) (q (ReplayFast.packedGroup 6 0x3fe0c1856281df05fc86040e98c5619bc0ed40e1855602bc5a690b0819b12ac02440cb89461c0c21e40c58c7a11c41a140c1915e22743348b428123001405c8a7480cf128c108403b8ba61812007c03b00ce003c04840a58c9220643bb88a117a2229a01dc2e50075003e06b800f08d20304204800b00ce029407440c18016003c23480a50076019c0b581cb016f03a406b40678016003c23480a500ce030405b80d6818318ec005800f08d202941b38401052502de005800f08d2029433c803b107e0b643c08565083a229c44e88a30c92203c40d881112be1b4c50282e71136141c19a833b016e21a44a382e0816f140400f8b2919d902ce49c88a68103185c13d8279001a1afa03dc66f083a1c3c351848d0eae038416382f1059209ec27f81eb1e7500ee005800f08d219e403d88b106f600ec05983c5113e226c040883f0c8e203c40d874f136a25443cf831918a22272040c00b001e11a405280b300cf103c1a9403b8016003c23480a500f622c4033865b00f622c4005800f08d2029403380c100760dea033c89f00f622c405b840f107e003c33c836711fa15941e2800b08d202941bd8647101e1d3c4da8067019619bc874848d087a03841638edf114d019e007800b00ce02dc040840f01de03fc0624081881e020406684a70ead03fe05b807b1162103c41f800b06f6003c234864710362544033834f06ce23f412e8319062e04ac09d8239109a0b7c4348537037214ac2fc8173062103be00783c50cf218ec61d8d52819b103c62c40cb968204ec42682df1272231a062c463054102de005800f08d202941a980b380f622c4005800f08d20294045c65b113d019e00784a30792019c41f80af08120fe2033c07b00ce022c0078469094619e41e4843d01fe1372033c07b00ce18ec0804067817a003c23484a30cf20f2421e807b0d3209746ab80ef01161374033816e811710040804065866e02da01dccc91195003e03d88b10016003c1bd8ee7019a11cc47e83a7016608ac062812b00ca022c065803b145a20ba01dc06507c20e4401d82068197136c08e8a1081170314059800f1dce03343c0867b011636146ab8252818b01ec0078ee7019a1e04330847311fa0e9c26f848d1162002c67d837a816701ec458800f1dce033423987810cf6198447e83a701660314005837b0c1a182429b85b50a3e14742e98179107e0b040658649101e257c08d84df091a043a08dc11b053e226c451817b85ce227208dc11b062105e62078202819b01ec458800b001e0dec06680c50016029431c859909e214bc23b84731be5031603d800b001e031405284730203004444f40cd914222c466480c0818b01ec458800b001e0dec062836d0b3e0e9c5438547019a22843c08661020220bc323880f103626d44a881790bbe1824115831682f301ec458859f074e095c5d0860882030d44007807b018a0db45ea859f0016033445087810c4e032c33d83a7150e151c6ab824f0c12177c022804702f1032e20089c516260404065905c82f318ec007807b03c6103c0b786d6819b003c03d88b1079e033406040c586d2163c47e80c51141033603d88b1001633241bd40c580f622c42c7836911fa030400588d306f5030632d88d0801f03342c786770f020b9442680d705b23d34007883f02f603140be878104ce01ec45888a1113a229c33784e707ae003421f845b01660304154833f11462e8c1d6816d0c12137c27185b5091a0fcc35381d10545031641f817b1e9a0b64172858f0cee1e04324881b10222534369884d0d0e21a4450889d0ff61b0c00f8acb198e031409688d301fa1a6421f83d3173a207c30c861514fa3e840f3819b02f105ee2c786770f020da44808649102225345028cbf1141003e066800f188a3d342c7867706d21e044808196801f0334172858f0cee1e04007840906a23062007c0cd0b1e19dc3c088a1019a163c33b878105ca035c7a6817b01aa0aac43488a300f606040b583691162178410e8a8305ae12e426c8b9b09be182421f85b5009600f4035800f06962e746ce87950f36126c4b187750a360d7c1b081a312fd087615580d5008e0a6c4f981c282f73d3416c82e5109a163c33b8781043a0a5c43588b302fa05ec45c429780f622c42c786770f020b6410e83130d0e0a5c4348767114619bc13983b702fa229c27389d30c910a5e2c786770f02228210ec89b03931fec44e41b18b1e314c0c18ab682fb163c1b484f30c7206c2066c0d700f622c477380cd16ee0b64195832d06da22741d3866f09be1824091c48d0b6a043a066c0cd1dce0db41b78477074e0b94426812300f622c441f82d901663d3444e866f0c92203c4da817d06460c94368860882fb01ec458864910361cac369817d01820a7c0cc81c90456182411382ae82fb3244009815384563a92091c00b08ee02940b58b130812103c074c8a3114e250c45040cd9dce01ec458800b06da0dbc23b83a705ca02947a682d9109a229c44e886904ce183430485370a1e177c11384e7010a20fc00680b301820aa414f40c191361924139880f0e9e00540f588988167188c3148698810b0ce46c1407b82fa02142cf8389019a01ec34e8d0502a50216060817d17aa01ec04280b30cea002c65c869d095a2a0c02486090c1a17443568a9d0a8d03360be8bd4818301ec1d68a4f0cea) (ReplayFast.packedGroup 6 0x8021e0c27905e90ef602f881b12a22ba41e08c9707790f061de805f1036254401588ab0f3a003a1dfc05f103625444d343bd915e1e4c44e83bb18c6226a1ddc06f01ad03fe171822f01fe14b21d5c52503d20d3a1c6c26b065d09be1b382f5065e0a84137436784c20bd21aac297065d0bfe457865b05fe033c0078645103625446578305a2321e7441f42ff91560bfc3a38c9685ff22ac3a38e47019e22ac322881b12a2203c4da874f12be22746428c4715d22d0418b90d1107e3f141238719004e302c44d42f9a23220fa156ccaf062e003c12088aa852b07042708609085e0bfc12b41f389fa065a0e0c12701ae159421f8bc301b504ce6c1814f007a0bcc1d684ba824f049c2c6838d001e22bc0e081331141070609380d70b1a0e342b2836d0c92204453f830a824f229c007843f0aca035c09381c101ae15943248811140a25c42808565087e38ba0e0c90911d20cdc6958940824f035c007838d0aca119c09381c106da24242ae855b03d223dc49c86490706203c40d881105ee06643d0872b140a12340e685010a0e0d545b841e982e60bda093c467055a035c0078565087e049c5c88908822b04546704127801e0e34147855b0aba035c2b281c110fe24e409341db82e623e20e0c56518fe209c4d8805e836309cc01b418784520c1404c8023030b0b7416a8048824f14dc17b82f509a2049c61540db801e22ba052cb9b05f20c8c1d683050c1501ee14b881c80d7093c117836c805301ec1308ad505ea0b7454182d5009201ac14b829b05ee003c7a681850a6e00a425a80a50c760f0c1b681db030e2d1a052c06b01ba0db42c781b10c120d241c980a501ad01ae2cf83ab0c1100a60c2853700f62b5413082f5064a30447a682dd15060b5402480dd05ee0a5c0078367085e10d4164834f01b6001401e81c10a5a187c34c860100d600a404380d71146436445040db86ce2b54007800b011e233c775841b0c02036c01e8166830b01ec56a826105ea0c847a682dd15060b5402480dd052e0bdc3028faf0c16163c34a806306da10d4164834f0a56061414a81c0815302a4047403b84b200ea0c2d10b0309025668086a080f7003c0f480d701ba0b647a68c11113a229c3378649101e206c408881700f626d43958a051dce07cc434809518ee0eec67d84910d42003c2f085b50c120e4c0188cf30e7d00c62c1845500620cd437343bb845609ac57a8d89107d07ce337853704ce2e8430240dd801e000c06e85990a5e084c2e6813a83d32da400780d71142229c60880eb88a207a204ac00f10321ddc40789b512be204444d80d70bc20f3c0f9800111460b641e1889d04e61f9c5f1866f21d21f8c67e8093091a0ffc1fc8349080a3ee4075883f1e0e1fcc04a86e90aa6171a0f9c811140a203c4af889b0bc22b5413082f505ee0a6c44e8273051606640f98eeb05921594661834f133a14020f9cad504c20bd416a82f7024e0a6c0f5863b001e0db425a8f4d09ee076c5ed8187830e07ca03dc80f136a11b433c863b05b222743a78f4d0d32159402b88a71022281403d43b985522b1a1d8c997019d0ea63c98bda874b3e9c3fc43a39ada20421cfc3c3080205cc1fc439988ba2be21c8c34b06bd0e2e12982f4871316d424682f6870713dc17182f70a5a05cc1a7434386321a62106c2f7041a207219fc34b0f42258c355843a867316d417b416382c60c2c26f425f84be0b0a196c27b05e90cae2da826109ce0d7218fc27b009103de07b8d56863303dc241431581ee121a047c0f7011d00f607b803c81e703dc07940f181ee03c207ac0f701e9058e0b1884c862311e4426430b88d621320a8c1511099040e081884c82c30584426415d82ba2132183c47f10990226044884c860b1a6c2ef43018d36177217fc69b09710bf635b88b085ef1abc45842f58d6222c2178c6b511610b9625688b085c7175c45842e1896222c216fc30711610b7618088b085ab0bfc45842d1861622c2164c4af11610ace25988b085431764458429b85ee22c214bc2fd116109ee2ea88b084f3173c45842618ba222c212bc6ad1161094e18288b0849f19fc458422f8cfa22c210ec681116105c60b8800e816702cc06b421b81aa0b7208fc0d5023d0476338811c828b000c0a240dd80160372109c639121908462b5870c840f33ec06742038d0a259a0f5c63b0435079e31e83e6804b035401241e385560a6a0edc58f18a507461098adc839726ac58841af801e22aa0cdc4a5116106063378cf30d41053e07b8260829718f41b48406802300440bf88af00be206c4a88caf192d004602f881b12a22464450805f103625440c0889d1aee00444088a05101e257c0bf88af006a20fc455814f087e11042268315114e2d040a5819b004e226c18b827317121ec414682fb0dda219a0cdc8a710d2326463b89d6829f227401a883f029e009c4038868829f017c40c87c51022253440d8951101e257c44d831704e608bc0a741839136009c43441819142017c4088181109a11440c182f5114d060e450805f10321f140c0884d08a2050c2668393103625440bf88af09fa391c18f90170456090443488ab19862254306418182fe0b7c457417f8f2e22820becec3035d05de25f817682e712a4458416f8b72023209dc8810c0504762b7871482372e6c19183ad0c19040664f82e3187d))))) (q (q (q (ReplayFast.packedGroup 6 0x191c40d895115d20b7a02cc83f113e03e4092828706fe22bc44f822501ae229c08580f9038e34bc4558059113a05e4322823309ce0d44407881103b6258c4b888a316363b8472e835d03561fb2112d119021505361b6819b05621d5a085c89f044a003c455802b01f2227c4508035107e009c112889f114200d441f814d1c8e042a0a6c89b044a325c44f88a1044a229c00788ab01ae228c321880f076e20444a6833d103625443a790a30e5a391c44e827318720bec5a089d7029a19cc52f4225913e228401a883f044a227c07c8229804e0dfa112c8a701f2089444f416982d2349a112c3451142009c06b88af04521174112422985be226a111c45d1721042e0078ad502e6102408581e9103a11dc114861b1292088a158c473081e021c1fd415984c20ae207cc86901f2227c0ac823981ae191440d895115d220fa0acc8a701ae227c0ac823901b6091c3228359102e1e1c4578ad50f02159465985ed03360ce2122cc9913ad08ce22f857f1721056644f80d7047203e465688ab114e191440d8951102225c4158840f0466226c14f81591b0a0912158cc390561091613c820104890ac67708e5d027e227464c8d0d145508ce322881112e23b8440d8951027e225c1dd889d062e08cc0bc81ff056204be0978b4082f308741bc81f102b20db423881788473227c4508035107e227c07c80b702e6102416980d7115e2b540d781e9103a08a46c283a504710b4e16988a681b7036c45542d39142117411280d683eb087414f825303ea0b4a168c27b05a10bae117827903d1042e56a817303d21374175881c81f321a4453810b01ae03e406d810b01ae0d2645382c186b222aa151d05b1155042e08580d70c82227c64b8383058222bc2f088a7064e228441f83bd0c96203c40d881110321e844a8872b12e21ddc2a88cdf1dc222740378669127a326464d889b16fe15fc2308749083e108400f8361069232940ed819911462e7c1514383992e22bc45380d7115615cc3258337902225c449e886085a30b44178424589c613741d682e502b20122085c10b01b6091406b9113114e0cb649788aa848b042c64b88ae847305cc27081e9072616d467f41b5845e0e0a085c8a7113e042c4348239194e1f54416846e8217444c434889f01ae06d445382df11360cdc46987630c960984407881b10220a7c3a78a0512e222742818ca70cd2326430b82450216201216fc3bb10c10a7e10e838a836b035c45588a7066e0e8c3254159843a0b7c19640b9852e0aa406a81590e6206d450b829f17920a0403d817301710b5e15582d7029e02ac525440d8556360a205c165052e0aa4197826714160b9440e82f10c5208bc5de8afe880f05cc5e2440384ce14dc17740d9870e03621fdc4dd02ae03c20d4c1a918250fe614d82f487e711a40b5806687e30a6c40e43ed8cf238921f4c19b00f50a5614a84e28783095c26f439589be0704304437d8b6a07fc13042f38c8a2db404642ef84c2182c7d783ad07cd05860b0804883eb07d414f42cf801e22bc246805f101e26d45b942198b6a024600788af0122035a0fcc9b513f507364f788688123198c04a408985e2066c1728a8301123ebc1b6822f05e9022617882e5150605cc451819b091a003c00582f50c3a189c10e822f06da0e9c30482cf0b361f7420781ad029e022400381cd012214dc15f41cd80160d2c2a382a902f7226c06b883f013a2e4a04bc06b05e9017606b818505360a5c1d6889d1136137c271827302e6103c4518037107d00fe5b9848d09ba137c200840f075a228c41f8b9b05e605ec44d403988ba059200dc83f007e006c24e836100ba0e4c62488688067017443480d7072a420c45588af0696190c407881b102220644da8951140a25c43bb88db13f61a8c2da85c30b8a123424d8039114e139c1778a7100660cdc450840f1682227c0b58ffd09b900e605e853d00e2227c01c89ee80e33f9c4f4405d81ae017410c88ae80bb035c038883f0c8e203c40d8819136a1cac3bb89fb0d46170c2e284990696230400f839106e22efc3bf805d120e324404b81cc80e301c427e80d7072a22bc321880f136a236c4fd86a30b8617140fc889f0c86206c4a88bf5101e26d43518499102225c44b19083069610b20fcc48d01ae190c40c8777102225c40b58bab14f210fc1be84df177e0e4c0fc439581ae086610c80d7001e420c4554315818e42c2038c8a709ce0c5406b90831156003c457805f101e204440c87a112c626d450289710eee27ec35185c30b8a1264177834b1e8229c40cf833b1e761c7c03887ee85df126c24c8bbf0dca15fc1778542863328ac44e43159f6a017a0efc16b004606140ef832e82e30a5c17a414386d60da418c831502860b6444e80291e9a19dc2a587fb113605c414b83c082e300a43fd889b06a210fc3378171027a20fc76a88a30433124c67d41718c8620644d887c5099a131c10c8c2c82870dac1b48315087e227c0a183e90c9620643e28f43099a0e5421f88190f8a131c407858f0a9603740b8831b04f10fa61b58369062a163c343889f0286017c17f827902e10f661ec8c6321150f9e0c2806b06cd0f8e0b981db05e20d242da8b0f04c1073635f819f03990f8600983d7957e192a018c39500610f564a28d4d0ce60b1a1e9c2e514150f460e085ac879305cc40e420188ce) (ReplayFast.packedGroup 6 0x2b5402e805900d2042c16c889d02da035a032c01700560194453406980f60f4c1aa4065801e22ac7a6857701ae2d94450406380b200ac0078ad5002e20fc06a816b00c6103c3c0847309c60e1c26e817300820eca031c02b002e20fc60880b702e610245d4808e808f03540b5804109ae133c02340598056003c00b8f4d01ae0164071883e80b3005c0158ad500b201ec172817100ba05ac1aa821f009201a405d801700562b5400780630792229c4558f5b1146019445040bb881e08da02cc059002e00ac00781031e99016600b802b15aa018c1e4805d001e20fc0b5832f0176103c3c0847300b2262c27140bb802e0174031802b107e05ac197822b01ae003c4538ad51e9a05ec44d812910d222ac7ad8b4a80c7229c015801705b222747a6805d001e0a5c16e8185064a012c06b80630c92203c40d895f0e5621a444d88ab12220ba2031cad5107e018c1f98173081207a444285b511360db417181ff10d1018e41f81ad081e11cc04384e30176018c06f41ad801e22844558f5b16c905ee015800f002e092c453832d1141017600b802b15aa0c841e482d900ba0ad441f82a9056e22b444e816d913603660d888a280bb00ac007801701b20aac41f805d0207035c071c869160622aa06cc02b15aa038c1e480d900160afa06cc0e30056017456a82f5016e003c207878108e603642ad827080bb00ac7a68016808f05b425d84df071e00f2015c8af0056005c02e804708160aa405c835504b606fc0a7404780ba035c0158017114e0744455826703ca040c157832f008e09ec17884d5035a099c30482f1033607ca081c8a7002e035c01581d111560174081801719c6229c324880f1022258c4a6817b07c6228422e8ad082f705ec0f682f082f7005c20182b5091a228c1a5817a83db229c19588a283cb01d4081c5810205074606b81c18f9a229a0dfc21d02b3282c172881c81830a6c0a7405d837e017400b818502da00ac16e8a0b0536035c06083ad072a137c13c820102b1030600b829b01ae229c06088aa837f017400b818502da00ac16e8a0b0536035c45380c111560eb41ca84df02c609e40cec31106d9017600b829b00ba053c12b819b01ae005c453819d0f9a22aa0cec2dd030a0eb40ce41039272100a02ec017030a00ac16e8a0b04ae05cc0b6829b01ae19040df88ab075a182414a812700ba282c20c8103171d06fe6718c7b1139038e1908016815b093c23383c51dc603c421e409d858a0b1c0f281d101c63b0a020c2b5015900ae4578869114e01042c0802b01ae005c0f6809d05e20704160409d81ae00ac020809d114e005c0f683590b0202f432082e502e622ac541893903aa09841b38625069e14b40df873100920eb430483d1051e022420c8b12813b229c00b81ed0b0202741788349038324e4130409d914e005c0f683590b0212340b9809d12721924130881b05ea0d3c39586250381027645e88f3013a192440788110f4228141f586151a6507b61ac858105ba06140b681ed127222ac1d6826115060e520f6c17304ae160449c8649103620443958a051a6613941a781c18a5a0664652404190d200ac06b8017044a070412f8017008201ec117824f052e0bc432088ab06da09843ee83a704c50706453801701ae00ac112804119c605cc3248811129a22ac4518eef0656228414b8088808302f432080170082070417882390e6207b412fc357115508e62da827b054207fc45e41c1817a1904172819b053207b439884d5038222f413d82c303e7097c3ee836c8383338c0b988a304720e6445040418c82005c16e8185053205b402088bd075a07cc1ca84df04c20704131c5470c1907ce1d6819b04ae06760ce825f06d901060c2816d00960b7414c829b062607cc324880f1036257c395826300822322131c37d075a0e520f9c649101e206c4af87a10e5607cc020c27319ea1f9c0208c911679089606b88a7044a005a0f9c48d02e6373c462402b914e07cc015801704c620fc45f816b052e0aac197824b053209446c481e38156078c0e1827f1f21098e015883f01ae005c4538263044a226c4558357081909be6a4889c84c70a5c44d402b832e00aa0b4c2dd150605a2015c02b115d075611782e305e900ae015886882d305ac16e8169030900ae453801701ae00ac11281d5047322ac1be808883ab0b740c2829902da0752112c6450ae620444b8893d00a100ae06b802b002e07d603a815882d30eb40b4817305290756455837d075a067412f839502f3066c1b641598c8a20444508f03113903ce130829f029d029e0b582ab052e0cbc16b814f057a087413e8a4b03ea0fa405380f282530614137411985ca04a2085c40102e60e7c08c84dc80c308741f8405980c20dda015cce3002f227c08580d7002e2b540078781115615940158059048205641df883e82b3003c4558473081e09043228b15102e04ac3c38c1b09c5016602c8238829b256c02f405995aa1e0413182911c8e0532015c00f115600ac64b4017915e227c02c801701f3075402f4017802e229c08583cf00be05e4408401781ae005c453810b079e03e444d812500be15942b9856d101e204440c88ab0f4225c43bb815906a2076c451834b06560c3414f8318824b0cdc02f4017915e035c44f8059002e04920bcc58112e21a2c3338d751d5e281418788b4824b)) (q (ReplayFast.packedGroup 6 0x36c455883f001a229c018864310321ddc40889710cc601440728ce3046624d472e8ee10aca1d943d980bb11460d2c1848091220616d410b801b177d02ee1a8800d0c86203c4da840107862e641fb40519136191c40780bb00a202fe0ee88a280a30034323880f0062230c02840bb92be00c405d88a305ce014205dc5370062003420088c3017e227416d80ba81cb14dc1dc820b023502fe23883a717c902ce1658f4480ef227c039c8af00623d3202ecce3006300c405980d680b33fac642817c806301cc06b88a700620d644344031801a0bfc44f88af00e6035c45382d9113a19bc018889b01aa0aa46088643101e205c4da80e5190a016445181cb0372003403988a701ae072c32188170f0e204450285770a0e140419a84e511aa16d42f6810f04862efa02cc073001a12840dc8aeb0f5900c6457800d05fe227c01880eb11420b6444e80d700b220fc325880f12be230c2454059806203ac4508473001a035c0b5840f05b2137444e848d1a3900c6039800d01ae190445385770c920e744078819102e26d43bb87c50f0e386c42b81d9026e17ac43485b50b7203ac450863b00ee226c06a81b91af2017444e8c87017e0dbc0188335060e0d6c02c83e5085502fe4eb8ed1182101de039800d01ae0e7445385770c92205c3c385eb0b7204dc42b8e1b10321f143bb881b101e0004451811d107e044421586dd0d8e0d6c1b08335067630546ee89d71a9e132c2618425084602fc3f7807719d5047607588a10786229c0398577001a035c32488170f0e386c1ce85eb10ae20643e2880f136a1d3c88c90b11da200c427c8e1f03262272075c07301ae24bc45340e580e6003445384e90421026622d839707010056139801501ca1f8a039c0d700e622ac453800d001e22dc45740738132035c083807281cb155444c407381ae22ac04c80e500e620fa040cacd10d101ce453800d05fe227c45780290c8a20643e2813d1dba205c40784e705b2227433780eb006243f403985c3023901ce322880f09ce1dfc36080810fde1c2c0398ac081cb229c06b800d05fe227c45588af00520264072889b01d643f41a888a11daa228a072c00d01ae229c17f889f115622bc014864510321ddc40789b50e9e257c04c87670cde09cc00a82151fd643a43f18cfd058e1c3c2aa851301ca3cec75f41079fda003204cc0d7013202ce4538581013b24c40064099801a0bfc0ba88ae8057093c164881c802f02642da81070bd9003604e80d7001a00ac02880b31266005a085c189216102ce457800d1e9a00aa04ec00d19c600aa006c0b3114e035c006802b002e027408580290581027605980d7002e229c04e810b915e160422b8b90813b02cc06b800d0056005c4538ad5005222ac2bb809d107e192c09e8819102e1f143c38102813b00a4455857715aa21a406a82d9113622741398645101e206440b895f0e9e1f143c38857073a040c2f5813702621b943f985cb051619c404e40fb82a20582059c0d7021622bc453858100560e6c1374099843a0fe2011c6291479004e4888b3c801b229c06b809901ae229c01184e70056005c56a800d107e286c32188ab01662874407881b102215942c1856f12c61b4c395894d182204f40098c21113605c42da82790a2e067c07d88a103d60fb41b640fb88a2207c3f5400d81ae229c0eb802b114e005c01180d7182221a441f813d15aa1924407881b12c61b4c0068297055205c42da865f18ea0a92006c01701ae008c453802b182220fc44d80b31fee160c2b2864910222534407813d15aa139c56b88a103d600340d4863b04e6206c384880f0e9e0fb434c836d087e152c07d83d4827718141f6827906d9008e45380d70046026669488ae8047035c4538a1b15aa00ac06b8641002e229c01181c70a8e22ac020889b11a624e41be88a10aca07ac09d404195aa0532011c02b114e0c4c00b88ab182221a44f681d3114205ec0158ad503d600f40b6863b04ce035456a818505aa0c94011804102ce02641ef8d7e82f700ac56a81eb0c760d442028fe9052605b41a982570d2e0db404383db000e13ec84f863082db2b544c38a9d063e0bd20acc259065d05360b8814384f604a61558297215e0e340f180488217304401540b795aa09945058185016d00ae015889e816f0acc40e403594ca0262015c0350056005c06b810b045202da085c10b006a017c40d89510559042e44f8017021620fc092c1490299042e88c88a10193229c66480d6816f265c41f4035913e005c05b803480b3106c6ad4035992e22bc44f8059002e052401588a7021622ac06b805f101e206c408896312a21b4c4b8803509ce3ab47708e5f19363b047cf89d700ab01540644035a19a00d4450853704c22e0c104410b913e005c453857301ae43340924103873a37c41c485ea817707c41b6402b805621a2031c149161100ae0cb80630056228431d889f15aa005c64b80d7017622ac12e83ed0d3211f406fc14306d902ee00b824715f900ae1e7802a80c721a403188ae816f433406b406380b2227c00b88a701ae192c40d881112e2254466f8e5f1dc23e7c64d824480bb18ac1e188d480b3227c015883f002e32ec06b402b802e227c00880d6802f005c0158ad500b2018c02e812b01720c941e480d71136228c110864880cb0564197405d802e00ac032806308e6) (q (ReplayFast.packedGroup 6 0x4b42b486e281a3093c1f440c996a2031600680c704110156006883f0062035c04b88ab10d2192c40b8787102225c440d872b09e2031411e899512aa023444e843f0b6a09f465283650332015446a40c581ae20fc0188097115621a4325881112e2206c369880f136a0c4c0628075113a3214064820915962b14646827f037a322404985a9054d03266428a2b127a397422f856901c9031606b883f012e22ac32588190f8a0e743aa8ce2812f003401884f10a5e052c0628261052e025a062c00d0a5e13c441f886901ae198c323880f103626d43958ca503322e84293409d801a20643bb881b0e5614bc41f84f10c7a056c522801f066232941af8199184d00c6082800c802f22bc018883f002e0dfc04a4071801a13c4297815b04c2052c0808526802f035c04a809d018621a403888ab0af619146a48817113a1e1c00b40c39406003204ec0d70cc60274207816b0c8a203c40889b512e22eac21f80bb8e3a1a8a04ec66301ae11ec88c4095862a0032018c031115d01ce006863d049e066c23383c501a100c6018800d09e218f444f889b06fe0ef41dd889d00ba087431883c71ea9017644f85e500bd00fe4f7800c8063035c018889b007e01cc4558645101e206c369809500ba02ec04e88a28177007c40d86d316dd027600f839f01262b0a02ec01f16de228c006863d08020f0c461805d018a2274233836d0f2616ca04ac4570ed101ce44d81c700e2191c407881b0da63fb400f8b81087e01ca01fc0bd038e0afc01f808b808622aa039c11700bb230c44e879300a9014600f8ab5073a336c0288b6f069a10ac3b581470f6a07f2028c1a1046a073a01fc00d113614bc0388647101e257c4da805d06e6059401f8051065e0d3c10c82590b1501c600684f10a5e052c13083e70a4e011461f405d801a13c4297814b0c7a00044518823113a1a0c1b68685075100c606b803100ba01c4039800d09e218f444d88691e92191c40788110f4225c449e889d043a0a6c3c983c9103a18c4451848d076a2f5a039c00d10d2191c0aa881080e300344348f491261017601880438c8e20444b8804280ab0034278863d0802079c5ed403181ae003445584f10282052c018805504c20f9c135909305de182c2b283931e3d015600688ab02823fb4323881112e20152018c00d115613c40a0814b113600c413083e700d6149484982f7069e1634164836c8063003445581410c8e20444b8803100ab21a410c807080a30dcc20082cf09b900c600688ab09e205040a5800101da228c44e83c3001a18f43c987a91dca18c2017c1cd0019006e27e800d81ae00c400d800d005e3fb417f4031913e00c47a688af005e041c00d402f801a01740698031192e01cc02e80510176022c05d802f050e060c02e8051012a02ec0068663107e191c40789b51e2e229c00d800d0c8e20444b8881b0da625440a48ead1aee01547ce408b801a229c322881b003620444b8895119323fec6bb8f9c805f00c464b80c3001a0174028801b01922284017808b107d00be04e80c300ba014400686471786203c4da889b005e170c4fd40c3914e027402e80510ada15fc061889f0c86203c40d872b1136258c00689b50b7e006c47d801d1829030e06488a105f2229c02e80510ada15cc04e800d0cc6006c0188647101e206c40c89b512a21f1405d8f17113600bc08883171f961cf205dc05d113d0276006805d00a2227c0c6809580ba0144453857f0ada15cc006801b0c8a206c4a8880f136a227c3318317012a33f467c408b93262f0a039c05d013a014600682ff11b100be00d84530886229c273800d0c8e2044502881b0da6203c4da866301921dfc028802f0e2e09d413b86bf06762882017c02f0185014600d800d097e2dca00dc0d7001a006c32d889f00ba014400d88a080a301cc02880310c8a20444b8807500ef1c4444e407380e60146006808b0037003405d80d300364464453801b00ee042c1e7883f0c8a20444b8881b12a2203c4da80310aa23b84028889c821702ec44f401b80ee006c05d800d114e227c32289310466206c408856d12a225c464c813f1cba04bc4eb40e5998e32344eb40cf80b60f8203bc0770177035c00680730c8a203c40889b512e23ff401880bb081e05ac00684dd00ea12341a340bb81ae0174039883f0036191440d86d315962b14663810d0062006c453800d0c8a20444b8881b0e56203c4da8075126222742b6857f1cba06044eb409f813e241203bc00d05fe227a00dc01b001a229c03b82ff1d9a033a03bc07701ae070400dc01b10d102465c08fdf0619014600688a7127a43a45748b810afe05dc5a0401b80a2002c006801b06f6036c04880bb01ca003433180eb8066228a05dc0bb01cb00342f28644817700341a88645101e26d41658fe88123006c44f4051801a006c06d800b06f622ac02880e5012220fc1e780ba81cb00c41e18401001a198c0c4889f0a12081a048c537069e003441f837b0c8e203c451872f11350146006801b00160dec06d88ab012206e4028834f0c8e315c40785b503f10146200800d0cc600c4321880f136a06240288006812320fc1e780910177228c453800d09ce190c40788190eee1e84331889f06960d742e1824d061a2dfa048c00d0c86203c4da835108020b2c4c840519732218a00dc01b0062042a00dc00b115a) (ReplayFast.packedGroup 6 0x27e00180550202044a04cc89d00b221a43f38273005a0614146828b0096027c0cc88a3036a0fcc1b640138c92203c40d895f0e56004a02cc00300aa00040a8815b029a041c097810d06da11a40cd8007079a41340b6402d800620740ea8178802b00040228071001e00b402280710132000402c889b001e304445082d91156191444e880f102226c43a789b510d21b0c00a4059808a01c4000800300aa05440ad814d00b20b64097889b113a0374001811d0c960fcc06540dd88d20472065c34f101e03a44324059808a01c404c883f11360004608800f1156191c40d86d3102e1e1c40789b50e9e257c0ad8003029a054402a812f0aca071c48782d9113a071438780588133003c0008f4d005b228445583f5113d005600a802d066615f404c40ad856a099c084813280e302b40388001114222bc22e8045012a22ac325884f102222744b88e3300ea17a444f40ad80e201f6000862d114101c6038889b115e01f444f837f05bd01f60228ce300fa22ac04ac1410129025e185819c812b025430e815104c2059c035409582a209841d54083864e227a040c8ab19c601fe457807d98f6013a038c07100e70004116407187360004450889b115e22746498ce280c70dfc01f404581ae01140008050808b01146088001011e01f403f816c808b018c02240678542025a031c647102228a445740518022227a022c001114100f6457800121b500a644d8c331139005e040883e8003035c0008c63002e00a41ed816c8053005c0008029004e000c08e86988053000c01383c518760142000c017000205440228029081e0514039819b0106055c056815e8053005c06e803d0052018c44f826d15fa025201ec03d069e052c0d990b10001011600b8045001e00a4077804d91562ab444f4049820e001a022c847007b005c06580010052018c07b91188053005c00080450052103c0b58073028900a6022804d0052005c0318003004e05440388869069e0e7411e864b102e1e1c2fa85650d323bac07f894e8053005c0148063000600040a8815b18220d3c0a68529007a14941d7822709760b8c0c2804906da0b8440e404d802e01140018001004e05445ed80e3009a0404086836d059200ac04391190eae0b74078404d80c6005c001802702a21a64775847d06da0b8c0ea83290ac5011600b80290626000c000811108e6103c3c0816b028a13742718067021a06ec2468f69069e365c02283010a5606640268b7d1135044642380e3000210141e1889b113a30cc58040ef81860002071c2d9002d032e1e181511119025e0db8154812b44640004083804e0f141018175000d01ce0cd846709b9018e04a8001801622b40008017107e01cc031809701062c0c08b409780061e02031c063002d020e001818110d1018e000883f00e6000c0c0808310d2018c44f4083907e00a40714073818e29ac028c007050205b2000c0d70002005c028883f02a2000c3c0811d033601cc40e8757077a0b340908083113e03c46084051907e025c02880cb160621a2065c10714d6001c03e816c812f03744554071805222aa028c03f00e222ac32588190f8a1ddc40d872b0da6226c02888688003035c00b8001012e032c41f889b0222056c0774111801e22ac325880f1036257c4a888a305ce21a4026823d062d032e2398003004e1724065812d021a1e02077c34f0c96203c39788a281970f1420080ca8003005c088809711360004001802702a203bc5ed88a28223005c44d8001020e05440ad8003004e001c4518bdb050a22744118b00812f062c04b8c1706f5025e0bd80030f0220fc01f889b10d20004325880f10362064088872b0eee025c6528af51156083c1248978831b192c00f88cc83171a1c00b409d813a22aa0c4c0c7000d03360a08be509ba0eb406641758d0a05d200bc00b002d00361ec800c81bb03740064145828a00320c1c9cf00190606503800c82130424006417d843600320bdc2550019014e029800c82ef07dc0064175850600320b6c5bb0019006e00d83408007000c0064167834e00320b0caf10019056e299800c82ab26b4006415189e200320a6c2130019052e55c800c828314bc006413f9d76003209bc01b085903f600d80fc825f37cc006412d952e0032063c0c70019015e02b800c823b319400641178036330a087c58d001904362c9800c8217142c006410783160032082c59b001904062d2800c81cb143400640e189e60032064c15b0019027629e800c80bb166400640558c720032013c63d0019005e00b80d7115e015444f805d004e21a4403801700aa22bc006831500bb003444f883f077a017c4088971013a017406488ab0af60c0c34588690cc2281a064c00d09e218f4297814b04c201ac2928bdb069d0276006889f00be20fc06b809713de0a8c4344097813a00ba02ac8af002e015404a8097052e00c415582bb0892001a04bc00d01c200c443484f10cc6025c0438007037a0324455823d0af6212463640c98432216a04bc0e1006221a400688a30926035c33184f1069e192408788170b6a1e1c29283650a5e22aa02ac03110d2035c04b88ab0c96204440b89710f0e0154064823d132a023444e85b5053d03260068055052e20fc01880d7012e22ac434864b102225c440d86d300ea227406481d501a20db4063836f04122b2c49e8e5d0e4e)))) (q (q (ReplayFast.packedGroup 6 0xa5c40e848d0032304441f813d218d008e00c8023115e21a43258811102e25c43c3836500ea22745a88ce28047006400480d50c8a20643e288af107e0e743aa839b113a31ec01f4009804601a4000800d00460064608802505b2227415a839d11363d342f0864b103226c43e2806d00120b540008c110006015406188a108a2130c24682f7041a2edc1b4836b0685002600088190f8a1ddc408894d101e258c3d0839d182200ac451900f1c1a0d2c0048b75007a006c228881f167100f640b878710321f143bb839d06ea24740a985f48057000c05b881d065e12340f040258006015441f864b0ed204f440c8817087e1f143c386990aca040a011c001003222bc44d839d0c96203c40d8819102e257c4b1872b0f8a1e1c01180bd004a005c4348365179606947b9855108ae133409886e10dde2ac47f782771a2a028a012c64b102225c401f8c7b111e013a011c0010032192c40d872b1136003441f8023007e34d44344023800220fc32588170f0e20643e2881112e20e742bd823104de17ac42b8915053608742da85b705fa12346f884c3026a3a7a00cc0d70002008c0068019004a035402088aa804b008c16c801900ee005a00cc023001a304400188ab00ae006441f817100f609e4217805700ba0db41c281831a3621a200cc8ab107e00640118057087e003402e8c11013a099c03981830c0a0c841c2827902760db4033802b1145008e06b800d004a008c000829701aa22bc45586490062050c40c82f1025605743e28980804700940068001004622bc455889b08ae190c407881112be25c4533803d156221a201ec001056a0274133803d014209ec857402382ba22ac011803d80020ad404e8267065e028413c8186804b003401e8001001a016414b8053115e22ac41f864310361b4c395802510d20e6c13785710b0a1cd465281a315962fc4176402585520274133832f004a03ea02cc00d007a014c00688af1136008c000864710321f144088971101e257c455883f07362274137827319ea1cd475785650b0a1d940c187b3072600dc0fe814713ae06ac145405399c6003401ec8af107e190c408881912e21f145a88e19113a1234030400d81ae014c0068645101e26d440b878700e23d32006c00d00a600041a888ab022e304416c8649113a203c33789b500b220fc01e90fd114602bc351848d07fe18bc08f403d807a01de15a807280b3192440c87c511be346c1c9818310d1014e06b90c5001b0034450402980021e844b1900b0c2a36ea006c0d7005201dc006864b102e1e1c434805300b23d32029c003022e22ac608805703d60fb406f400d80020b6444e866f2106000c455809d022e015c02983ed001901de450800100520d4403b8ed5000243fc06b407780ee000406b88af107e21a4324880f103620444da86d30e5625c465281a31756000422984430cc62fc45658c290cc901de01488ad0002041c1a888af21fa1924451880f136a02cc0034073800222ac04e805d00ae099c3068385013501c600085bd073a386c2f982310afa090c6ef402980e200a401ec06901ad00a603880d71142211c325880f136a00f41e188ab013a0b6402b805307ba00a2038c8af01ae198c23d80d7113603b4027403d85b200f444e4059800216f402c406985b2005a033c8a103f6226a02cc39d047a17ca025c04b0001014e001805d03d604fc1f68014809b02e41548068802705ac06a82ab052e029c068835500ea094412582990162004a025c869040a226a022c45d0c8a20444a6897114562274777829b043a0f24451403d988e000201dc1c7004500c60008297055603540ac812880470e6c00b40198002226c41f81ef10d1005e000889b039221a200ac0e106d9000600080d6802703d4055811880030054009801702c20064000889f0022012a00cc013002e005400c816100023d3415d808e802f00041a2889f0026005441f80310032008c324881b0da61cac00b8869196e06ba011cf4d0029006660880158046004c00c8015115e227c0b0800102fe02547e28caa804701cc00ac0190026005401180d500022284457886908ba00ec05380f306c622aa01dc00103e9008e03e8015802600640ae801501020a5c1558367071a008a00ac01900260aac06a8001114222bc43486630c96203c40888170f4225c43c3803d002a22ac66a803b1146338c11e808d132a15ec0e2816f0b8222745df8813149500ee0578b4d03290056325881112e2203c4da866302a2050453c8bab0d46159421f848d023600ec335840d002a17fc6a3401980020064016c08311410066457802d0032004c14b8001114211740228af90c96228c40883c912e2087403b4045802600c41eb80168033004c0168031052e21a402280d103aa0062022c00111420a5c3258811102e25c43c38ce306ca260c455889d043a0d9a00cc165000221a41b6831107360062016c07d00020d1444f803d00260e6c0b28001115e198c323880f136a014c4348baf0031004e00980d6802b1cc420480cc802701140388015002600b4025c00f009900b6033815b007e000400788ab1142027c02a8151025e159444f8083023a3614234819b016a1fc2009c04500e2005416c889b013e00b40c2804b00b230447a68001114206bc434889d047a192c139880f10362044009895f0e561b0c41f8ccd0131) (ReplayFast.packedGroup 6 0x20643d089710eee3abc1a881db11460d2c1868b7f0d22184433385850229003641f81250025002e41f801301f20312004c009107e002c00688ab002609041df400d801222ac001800101a6017c40789b5188e22747238bf3115d002e00180d3001222ac00587130025002e001802d0002000c64b800901a622ac4578663007e19144078817136a1e1c63c848d00160d4447c85451145002e0018001115616f444f8fc51b590026001802d107e0024457800f0026052402f881b12a2002c434901700be206c4a88ae9192d002e00488af001e004c02f881b12a200fc15683048013000c00085e101a620fc331800d06a2190c407881b103226d436987770016002478b8869003e0094451834b22060e44460849b06e232c43a4400980060004069864310321ddc4088971101e258c1a88663079e1784437801f004a228c1a591030722230424c8015001228ea00ac0010bc204da005c0030002034c41f800d0c8620643bb881112e2203c4da87a10cc60f3c005803f00263c5c757868b0b0a0054451834b012208fc5df83ee802b00041a8829d0091002e001802d001622bc007800d907e0ec4009400b8006000441f80d30016191c407800d002a00ac4514015800600040698647101e258c4af86630802004c44d820710d2123411d400d80061a1c031400b801600fc00680138006227a006c003000220fc069864710321f1440d872b101e198c0a4889b040e21a458281ff003a170c18d400b80061a1c1bf400986e23abc72e86b900361e2c06740038016035c004800d0032000c00a816b00621a1c009808a80070024006801700460004457889b10d2000c0d281ff0b6a07a401740238012003400c8017115e03f46ed80290002304400182b503be06141918023006a011c08586988053000c15a816b00c9008e000835103b6102405440178012006400680011136008c0148869002e069414d821d079200be01388a280531a1c01f807f01820ad40b5832f0456282c17282f10b6a0bca011c001113622ac0118869034a0df401388a302e610240b482f0804f0004324834b101e2fb44af896305120a2a011c16b038e0274133803301090066006801900460056000800901a222bc07e8003001e027c08e804d002a1e042a4812e804700040048019107e0034457889b0c92008c40d8f7b10d1008e000889b05b2227413983510c92203c4af828d006e024c451817307fe0f2c024401980020064004800d0c8620444b8880f06a220fc01180270af638cc111868b200a228430881db067e228a013c00100460034004802901a200642f08177005e21a42a48001107e190c40789630f420d4402288a1004e076c451834b0d561f94460818d07420e5c19883ef01ca1234312807a805f0a5c12d80b905520cba014c00100120034321880f06a220fc44d8023008a22840ed80be8047010c00cc001001a002401c80d1052e008c3248811129a206c369880f0d0e0d4441f88ab003e00f400c803b11463bbc4508297008212340178028808301840a74019800220fc004800d0c92203c3d081650032228c1a588c1072601044508419031d010600c88a302ca0dcc04484df0b6a1234014401982ca05cc1758019012e19b201ec001003e1924408894d10361b4c407835102ee0d5c671803b11463bbc1a588a111820e4c30485b504f209ec014836d0e62123418e403b82e60f2431390688073002400680230c92206c3958001107e22ac44d81a51eea0df482188a303d208ac03583a7020a1822019c267030a0eb40c1860b024e0f02011c001115600240068869107e0274133810900d6013444d8649101e206c4d886d3007e00cc05f800106a2076c0b988a100c21174011889d04e6039a019c86900d6013444d804f00320362017c5b501110066035817307920bac0c2836d075a058a006c009001a0064017800101b6071c1a888af00960b6444e866f160200044da854518f2228c2468d0e805f006400680090cc605ac322802f101e20444da8971175610fc22e88a1081e02ea017c0010cc600ec0758001015e318c08f4019801a006441f802f0c96206c3958cb71bb500be00480da8033000400686630c8a203c4b189b5003200bc2de8c790932126c000883f0696384c46086ab0fca1b741cb8764805f000400c800d0c8a20444b8881b0e561b4c40787a1001220fc455834b003e23040c6839306e200bc6528bab033e20f45948eaf128a1d941f0878d00b500be064835704321822012c8bb04d100660068645102225c440d872b101e26d400488a3107e32945d58001087e198c1a886a10d46144c24688c111f20e4c450803909bd0036004800d003200944558001001e22bc33180328033003400c8025804a2c0200cc00d115621a4004809d0032191c4078001107e00ae0ee889a804b151400040238272333a00cc17d00020294087811a801b0024451800d0002006416c8d25113900664578bf300010036000886906a222ac04e800f115e198c017800d015a2dfc321845d102222844b8840114f21eb42b2807913d2048c1fe400d801a228400788af0c8620444b88019113605f453c85650235006600788af1926013a006c1070411002606b8019001a002414b8023000620740b8848d0b6a0094155839d0c96206440b87c50f0e37c40a985f2804b002400680230006)) (q (ReplayFast.packedGroup 3 0xdfc0098015007e001c008889b001a21a200ac0070321002e00380031156002c007c051001d002e00981890013201c0054001802a00041a880091156036c322880f10221e844b18971114640b41a58b87091a024c16881c3002e09f412982a6802f0054000889d0a2219a409b400980121024203400d91560df406d806f001a2274451821d03d100564508007800e035a006c001034a009a003c0090026003404380070c8a206c4a88bf5018d00360048087009221a2005c0030012227c11488688013000c016883f0016002407c801280170034005801300be008406d40098002035c005800d079e002402f880f1022) (q (ReplayFast.packedGroup 1 0x400987130002004c322881b12a2178401f8fc5062d000600380030002003c455400180260024003800d002600440058005002a00fc000400d8006) (ReplayFast.packedGroup 0 0x1ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h31 h36 h44 h52 h58 h59 h64 h74 h82 h94 h100 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1102 u18 18) u30 30),Z2250,Z2897⟩,⟨⟨(R u65 Z424 65),Z3998,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1277 121),Z2375,(R u121 Z3144 121)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4150,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,Z1589,(R (R (R Z2563 u18 18) u52 52) u58 58),Z3445⟩,⟨(R u82 (R u65 Z847 65) 82),Z1931,Z2771,Z3666⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3873,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u71 Z1167 71),(R u37 Z2281 37),(R u121 Z2933 121)⟩,⟨⟨Z512,(R (R Z4025 u26 26) u90 90),Z512,Z512⟩,(R Z1390 u123 123),(R Z2408 u39 39),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨(R u71 Z745 71),(R u94 Z1633 94),Z2630,Z3508⟩,⟨Z922,(R u36 Z2030 36),Z2794,Z3716⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3951,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1197,Z2330,Z3052⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4050,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R Z1446 u90 90),Z2444,Z3324⟩,⟨Z773,(R Z1737 u33 33),Z2691,Z3550⟩,⟨(R Z964 u67 67),(R Z2086 u33 33),Z2815,Z3760⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3977,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1223,Z2351,Z3105⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,(R u94 Z1540 94),(R Z2486 u128 128),Z3386⟩,⟨Z798,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u101 Z2742 101),Z3618⟩,⟨(R u82 Z1009 82),(R u74 Z2158 74),Z2859,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3839,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2256,(R Z2909 u128 128)⟩,⟨⟨(R u74 Z473 74),Z4008,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1355,Z2380,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,Z1595,Z2579,Z3458⟩,⟨(R u82 Z891 82),(R u101 Z1936 101),Z2777,Z3675⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3877,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R u71 Z1175 71),(R u37 Z2294 37),(R u121 Z2941 121)⟩,⟨⟨Z523,(R (R Z4029 u26 26) u90 90),Z523,Z523⟩,Z1425,Z2414,Z3251⟩,⟨Z754,Z1638,(R Z2644 u123 123),Z3514⟩,⟨Z932,Z2052,Z2798,Z3722⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3960,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1201,Z2336,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4061,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R Z1471 u30 30) u31 31),(R Z2459 u64 64),Z3331⟩,⟨Z777,Z1765,(R Z2698 u100 100),Z3577⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R u121 Z2102 121),(R Z2830 u39 39),Z3764⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z3981 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1227,Z2358,(R u57 Z3112 57)⟩,⟨⟨(R Z621 u5 5),Z4138,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 (R Z1547 u90 90) 94),(R u57 Z2493 57),Z3401⟩,⟨Z802,(R u101 Z1892 101),Z2755,Z3644⟩,⟨Z1030,(R (R Z2191 u44 44) u59 59),Z2875,Z3810⟩⟩⟩,⟨⟨⟨⟨Z153,Z3859,Z153,Z153⟩,(R u7 Z1139 7),Z2265,(R u57 Z2924 57)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4012,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2385,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4162,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1603,Z2607,Z3470⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z1957,Z2783,Z3701⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,Z1186,(R u101 Z2307 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z531,(R (R Z4033 u26 26) u90 90),Z531,Z531⟩,Z1429,Z2424,(R (R Z3259 u123 123) u128 128)⟩,⟨Z762,Z1712,Z2675,Z3525⟩,⟨Z945,(R (R Z2059 u100 100) u103 103),Z2804,Z3746⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3964,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1210,Z2342,Z3094⟩,⟨⟨(R u74 Z576 74),Z4073,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u94 Z1476 94),Z2463,Z3338⟩,⟨Z787,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u37 Z2710 37),Z3591⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z2837,Z3780⟩⟩,⟨⟨⟨(R u1 Z401 1),Z3990,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1235,Z2366,(R u57 Z3123 57)⟩,⟨⟨(R Z646 u69 69),Z4142,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1580,(R u121 Z2516 121),Z3430⟩,⟨Z806,(R u37 Z1906 37),Z2762,Z3653⟩,⟨Z1058,Z2201,(R Z2883 u64 64),Z3824⟩⟩⟩,⟨⟨⟨⟨Z158,Z3863,Z158,Z158⟩,(R Z1151 u31 31),(R Z2273 u100 100),(R u57 Z2928 57)⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,Z1375,Z2394,(R Z3205 u128 128)⟩,⟨(R u71 Z736 71),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z2618 u52 52) u59 59),Z3501⟩,⟨Z917,Z2025,Z2790,Z3710⟩⟩,⟨⟨⟨Z289,Z3885,Z289,Z289⟩,Z1193,(R u101 Z2320 101),(R u121 Z2977 121)⟩,⟨⟨(R Z541 u67 67),Z4044,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1439,(R Z2434 u103 103),Z3318⟩,⟨Z769,(R u36 Z1727 36),Z2682,Z3539⟩,⟨Z952,(R u57 Z2070 57),Z2808,Z3756⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3973,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1217,Z2346,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u74 Z584 74),Z4077,(R u74 Z584 74),(R u74 Z584 74)⟩,(R u94 Z1530 94),Z2479,Z3372⟩,⟨Z794,(R u36 Z1831 36),Z2722,Z3614⟩,⟨(R u82 Z1000 82),Z2148,Z2850,Z3786⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z3994,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 Z1253 57),Z2370,(R u121 Z3137 121)⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,Z1584,(R u121 Z2529 121),Z3436⟩,⟨(R Z833 u18 18),(R u37 Z1911 37),Z2767,Z3660⟩,⟨Z1080,(R Z2219 u123 123),Z2888,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3833,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u94 (R u82 Z1107 82) 94),Z2252,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z3999 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1279 121),Z2377,(R u121 Z3149 121)⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4151,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,Z1590,(R (R (R Z2565 u18 18) u52 52) u58 58),Z3446⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),Z2772,Z3668⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,(R u71 Z1169 71),(R u37 Z2285 37),(R u121 Z2934 121)⟩,⟨⟨(R Z515 u3 3),(R (R Z4026 u26 26) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1391 u123 123),Z2409,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨(R u71 Z748 71),(R u94 Z1634 94),Z2632,Z3509⟩,⟨Z924,Z2031,Z2795,Z3718⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3952,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1198,Z2332,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4056,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R (R Z1468 u30 30) u31 31),(R (R Z2456 u44 44) u64 64),Z3327⟩,⟨Z774,Z1755,(R Z2694 u100 100),Z3572⟩,⟨(R Z966 u67 67),(R u121 Z2093 121),Z2817,Z3761⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3978,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1224,Z2353,(R u57 Z3106 57)⟩,⟨⟨Z602,Z4135,Z602,Z602⟩,(R u94 Z1541 94),(R Z2487 u128 128),Z3388⟩,⟨Z799,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2748,Z3619⟩,⟨Z1021,Z2164,Z2862,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2259,(R Z2910 u128 128)⟩,⟨⟨(R u74 Z479 74),Z4009,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2381,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4157,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1597,(R u82 Z2580 82),Z3463⟩,⟨(R u82 Z894 82),(R u101 Z1937 101),Z2778,Z3689⟩⟩,⟨⟨⟨Z258,Z3878,Z258,Z258⟩,Z1182,(R u37 Z2296 37),(R u121 Z2942 121)⟩,⟨⟨Z525,(R (R Z4030 u26 26) u90 90),Z525,Z525⟩,Z1426,Z2415,Z3252⟩,⟨Z758,(R u94 Z1643 94),(R Z2645 u123 123),Z3515⟩,⟨Z935,Z2053,Z2799,Z3724⟩⟩,⟨⟨⟨Z334,Z3961,Z334,Z334⟩,Z1202,Z2339,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u74 Z573 74),Z4070,(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1472 u30 30),(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨Z778,(R u36 Z1773 36),Z2700,Z3578⟩,⟨(R (R Z993 u18 18) u52 52),(R u121 Z2106 121),(R Z2832 u39 39),Z3775⟩⟩,⟨⟨⟨Z386,Z3982,Z386,Z386⟩,Z1228,Z2359,(R u57 Z3116 57)⟩,⟨⟨(R Z624 u5 5),Z4139,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u94 (R Z1549 u90 90) 94),(R u57 Z2497 57),Z3424⟩,⟨Z803,(R u101 Z1901 101),Z2757,Z3645⟩,⟨Z1032,(R (R Z2193 u44 44) u59 59),(R (R Z2880 u52 52) u64 64),Z3816⟩⟩⟩,⟨⟨⟨⟨Z155,Z3860,Z155,Z155⟩,(R u7 Z1141 7),Z2268,(R u57 Z2925 57)⟩,⟨⟨Z493,Z4013,Z493,Z493⟩,(R (R Z1367 u31 31) u59 59),Z2388,(R u94 Z3193 94)⟩,⟨⟨(R u7 Z720 7),Z4163,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1606,Z2613,Z3472⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z2011,Z2784,Z3703⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3882,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1187,(R u101 Z2310 101),(R u121 Z2973 121)⟩,⟨⟨Z535,Z4041,Z535,Z535⟩,Z1430,Z2427,(R (R Z3260 u123 123) u128 128)⟩,⟨Z764,(R u36 Z1723 36),Z2677,Z3528⟩,⟨Z947,(R (R Z2060 u100 100) u103 103),Z2805,Z3752⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3965,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1212,Z2343,Z3098⟩,⟨⟨Z578,Z4074,Z578,Z578⟩,Z1499,Z2468,Z3339⟩,⟨Z788,(R u36 Z1819 36),(R u37 Z2712 37),Z3593⟩,⟨(R u82 Z997 82),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2839,Z3782⟩⟩,⟨⟨⟨(R u1 Z402 1),Z3991,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1248 57),Z2367,(R u57 Z3124 57)⟩,⟨⟨(R Z647 u69 69),Z4143,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1581,(R u121 Z2519 121),Z3432⟩,⟨Z811,(R u37 Z1907 37),Z2764,Z3654⟩,⟨(R Z1070 u69 69),Z2203,(R (R Z2884 u52 52) u64 64),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),Z3864,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u71 Z1161 71),(R Z2274 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z500,(R (R Z4017 u26 26) u90 90),Z500,Z500⟩,Z1384,Z2401,Z3211⟩,⟨(R u71 Z739 71),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2619 u52 52) u59 59),Z3503⟩,⟨Z918,Z2026,Z2791,Z3712⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3886,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1194,(R u101 Z2322 101),(R u121 Z2978 121)⟩,⟨⟨(R Z545 u67 67),Z4045,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1440,Z2435,Z3319⟩,⟨Z770,(R u36 Z1728 36),Z2684,Z3540⟩,⟨Z954,(R u57 Z2074 57),Z2810,Z3757⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3974,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1219,Z2347,(R Z3102 u123 123)⟩,⟨⟨(R u74 Z587 74),Z4078,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u94 Z1534 94),(R Z2482 u128 128),Z3382⟩,⟨Z795,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u101 Z2729 101),Z3615⟩,⟨Z1001,(R u74 Z2150 74),(R Z2855 u103 103),Z3787⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z3995,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 Z1254 57),Z2371,(R u121 Z3138 121)⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4147,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1585,(R u121 Z2532 121),Z3437⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1912 37),Z2768,Z3661⟩,⟨Z1092,(R Z2220 u123 123),Z2891,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2253,(R Z2907 u128 128)⟩,⟨⟨(R u74 Z467 74),Z4000,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u121 Z1280 121),Z2378,(R u121 Z3150 121)⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4154,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1592,(R (R Z2566 u18 18) u58 58),Z3449⟩,⟨(R u65 Z851 65),(R u101 Z1933 101),Z2773,Z3670⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3875,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u71 Z1172 71),(R u37 Z2287 37),(R u121 Z2939 121)⟩,⟨⟨(R Z519 u3 3),(R (R Z4027 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1392 u123 123),Z2411,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨(R u71 Z749 71),(R u94 Z1635 94),(R Z2641 u123 123),Z3510⟩,⟨Z926,(R Z2035 u39 39),Z2796,Z3719⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3954,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1199,Z2333,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4057,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R Z1469 u30 30) u31 31),(R Z2457 u44 44),Z3328⟩,⟨Z775,(R (R (R Z1760 u66 66) u97 97) u100 100),(R Z2696 u100 100),Z3574⟩,⟨(R Z969 u67 67),(R u121 Z2096 121),Z2824,Z3762⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1225,Z2354,(R u57 Z3110 57)⟩,⟨⟨Z605,Z4136,Z605,Z605⟩,(R u94 Z1542 94),Z2488,Z3390⟩,⟨Z800,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2753,Z3620⟩,⟨Z1025,Z2170,Z2863,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3854,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u7 Z1132 7),Z2261,(R Z2911 u128 128)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4010,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2382,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4158,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1598,Z2588,Z3467⟩,⟨(R u82 Z897 82),(R u101 Z1939 101),Z2780,Z3690⟩⟩,⟨⟨⟨Z261,Z3879,Z261,Z261⟩,Z1183,Z2299,(R u121 Z2943 121)⟩,⟨⟨Z526,(R (R Z4031 u26 26) u90 90),Z526,Z526⟩,Z1427,Z2418,Z3257⟩,⟨Z759,(R u94 Z1644 94),(R Z2646 u123 123),Z3521⟩,⟨(R Z938 u3 3),Z2057,Z2801,Z3733⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z3962 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1205,Z2340,Z3092⟩,⟨⟨(R u74 Z574 74),Z4071,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u94 Z1474 94),(R (R Z2461 u44 44) u64 64),Z3335⟩,⟨Z780,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2703 37),Z3579⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R u121 Z2109 121),Z2833,Z3776⟩⟩,⟨⟨⟨Z387,Z3983,Z387,Z387⟩,Z1229,Z2361,(R u57 Z3117 57)⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R u94 (R Z1551 u90 90) 94),(R u57 Z2499 57),Z3425⟩,⟨Z804,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2758,Z3651⟩,⟨Z1041,(R (R Z2194 u44 44) u59 59),(R (R Z2881 u52 52) u64 64),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u36 Z156 36),Z3861,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u7 Z1145 7),(R Z2270 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,Z1372,Z2389,(R u94 Z3202 94)⟩,⟨⟨(R u7 Z723 7),Z4165,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z2615 u52 52) u59 59),Z3477⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u36 Z2022 36),Z2786,Z3707⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3883,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,(R u101 Z2313 101),(R u121 Z2974 121)⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,Z1437,(R Z2430 u103 103),(R (R Z3262 u123 123) u128 128)⟩,⟨Z765,(R u36 Z1724 36),Z2678,Z3531⟩,⟨Z948,Z2064,Z2806,Z3753⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3971,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,Z2344,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,(R u94 Z1528 94),Z2470,Z3341⟩,⟨Z790,(R u36 Z1822 36),(R u37 Z2716 37),Z3595⟩,⟨(R u82 Z998 82),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2841,Z3783⟩⟩,⟨⟨⟨(R u1 Z405 1),Z3992,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1250 57),Z2368,(R u121 Z3132 121)⟩,⟨⟨(R Z650 u69 69),Z4144,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1582,(R u121 Z2523 121),Z3433⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z2765,Z3656⟩,⟨(R Z1072 u69 69),Z2205,(R (R Z2885 u52 52) u64 64),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u36 Z160 36),Z3866,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u71 Z1163 71),Z2276,(R u121 Z2931 121)⟩,⟨⟨Z503,(R (R Z4018 u26 26) u90 90),Z503,Z503⟩,Z1388,(R Z2404 u39 39),Z3225⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2626,Z3505⟩,⟨Z919,(R u36 Z2028 36),Z2792,Z3713⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3941,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1195,Z2325,(R u121 Z2980 121)⟩,⟨⟨Z546,Z4046,Z546,Z546⟩,(R Z1441 u90 90),Z2437,Z3321⟩,⟨Z771,Z1729,Z2686,Z3545⟩,⟨Z958,(R u57 Z2076 57),Z2811,Z3758⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3975,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1221,Z2348,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u74 Z588 74),Z4132,(R u74 Z588 74),(R u74 Z588 74)⟩,(R u94 Z1535 94),(R Z2484 u128 128),Z3384⟩,⟨Z796,(R (R u36 Z1840 36) u44 44),(R u101 Z2734 101),Z3616⟩,⟨(R u82 Z1007 82),Z2154,(R Z2856 u103 103),Z3789⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z3996,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u121 Z1274 121),Z2372,(R u121 Z3142 121)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4148,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1586,Z2541,Z3439⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1913 37),Z2769,Z3663⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z2221 u123 123),Z2892,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3837,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u94 Z1116 94),Z2255,Z2908⟩,⟨⟨(R u74 Z470 74),Z4001,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1341,Z2379,Z3158⟩,⟨⟨(R u94 Z698 94),Z4155,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1594,(R (R (R Z2567 u18 18) u52 52) u58 58),Z3452⟩,⟨(R u65 Z854 65),(R u101 Z1934 101),Z2776,Z3674⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3876,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u71 Z1174 71),(R u37 Z2291 37),(R u121 Z2940 121)⟩,⟨⟨Z522,(R (R Z4028 u26 26) u90 90),Z522,Z522⟩,(R Z1393 u123 123),Z2412,(R (R Z3237 u31 31) u59 59)⟩,⟨(R u71 Z751 71),Z1637,(R Z2642 u123 123),Z3512⟩,⟨Z928,Z2051,Z2797,Z3721⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3958,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2335,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4059,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1470 u30 30) u31 31),(R (R Z2458 u44 44) u64 64),Z3330⟩,⟨Z776,(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z2697 u100 100),Z3575⟩,⟨Z970,(R u121 Z2100 121),(R Z2829 u39 39),Z3763⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1226,Z2356,(R u57 Z3111 57)⟩,⟨⟨Z609,Z4137,Z609,Z609⟩,(R u94 Z1546 94),(R u57 Z2490 57),Z3395⟩,⟨Z801,(R u101 Z1891 101),Z2754,Z3635⟩,⟨Z1028,Z2188,Z2869,Z3806⟩⟩⟩,⟨⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R u7 Z1135 7),Z2262,(R u57 Z2923 57)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4011,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R (R Z1365 u28 28) u59 59),Z2383,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1600,Z2594,Z3469⟩,⟨(R u82 Z903 82),(R u101 Z1940 101),Z2781,Z3699⟩⟩,⟨⟨⟨Z264,Z3880,Z264,Z264⟩,Z1184,(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨Z529,(R (R Z4032 u26 26) u90 90),Z529,Z529⟩,Z1428,Z2420,(R (R Z3258 u123 123) u128 128)⟩,⟨Z761,(R Z1657 u128 128),Z2674,Z3524⟩,⟨(R Z940 u3 3),(R (R Z2058 u100 100) u103 103),Z2802,Z3742⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3963,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1206,Z2341,Z3093⟩,⟨⟨(R u74 Z575 74),Z4072,(R u74 Z575 74),(R u74 Z575 74)⟩,(R u94 Z1475 94),Z2462,Z3337⟩,⟨Z782,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u37 Z2706 37),Z3589⟩,⟨(R (R Z995 u28 28) u52 52),Z2117,Z2834,Z3778⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3984,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1231,Z2365,(R u57 Z3118 57)⟩,⟨⟨Z641,Z4141,Z641,Z641⟩,(R u94 (R Z1552 u90 90) 94),(R u57 Z2503 57),Z3427⟩,⟨Z805,Z1905,Z2760,Z3652⟩,⟨(R Z1046 u5 5),(R (R Z2195 u44 44) u59 59),(R Z2882 u52 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u36 Z157 36),Z3862,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1148 7),(R Z2271 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,Z1373,Z2392,(R u94 Z3204 94)⟩,⟨⟨(R Z728 u31 31),Z4166,(R Z728 u31 31),(R Z728 u31 31)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z2616 u52 52) u59 59),Z3486⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u36 Z2023 36),Z2788,Z3708⟩⟩,⟨⟨⟨Z288,Z3884,Z288,Z288⟩,Z1191,(R u101 Z2316 101),(R u121 Z2975 121)⟩,⟨⟨(R Z540 u67 67),Z4043,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1438,(R Z2432 u103 103),(R Z3263 u123 123)⟩,⟨Z768,(R u36 Z1726 36),Z2680,Z3534⟩,⟨Z950,(R u57 Z2067 57),Z2807,Z3754⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3972,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1215,Z2345,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z581,Z4076,Z581,Z581⟩,(R u94 Z1529 94),Z2472,Z3351⟩,⟨Z791,(R u36 Z1825 36),(R u37 Z2719 37),Z3613⟩,⟨(R u82 Z999 82),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2843,Z3784⟩⟩,⟨⟨⟨(R Z410 u10 10),Z3993,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u57 Z1251 57),Z2369,(R u121 Z3136 121)⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,Z1583,(R u121 Z2525 121),Z3434⟩,⟨(R u1 Z825 1),(R u37 Z1910 37),Z2766,Z3658⟩,⟨Z1076,(R Z2217 u123 123),Z2886,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3868,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1165 71),(R u37 Z2278 37),(R u121 Z2932 121)⟩,⟨⟨Z509,(R (R Z4019 u26 26) u90 90),Z509,Z509⟩,(R Z1389 u123 123),(R Z2406 u39 39),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z742 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2627,Z3506⟩,⟨Z921,(R u36 Z2029 36),Z2793,Z3715⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z3942 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1196,Z2329,(R Z2998 u90 90)⟩,⟨⟨Z551,Z4048,Z551,Z551⟩,(R Z1444 u90 90),Z2439,Z3322⟩,⟨Z772,Z1732,Z2688,Z3548⟩,⟨Z961,(R u57 Z2080 57),Z2813,Z3759⟩⟩,⟨⟨⟨Z360,Z3976,Z360,Z360⟩,Z1222,Z2349,(R Z3104 u128 128)⟩,⟨⟨Z597,Z4133,Z597,Z597⟩,(R u94 Z1536 94),(R Z2485 u128 128),Z3385⟩,⟨Z797,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u101 Z2740 101),Z3617⟩,⟨(R u82 Z1008 82),(R u74 Z2156 74),(R Z2858 u103 103),Z3791⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z3997,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u121 Z1276 121),Z2374,(R u121 Z3143 121)⟩,⟨⟨(R u94 Z681 94),Z4149,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1588,(R (R Z2562 u52 52) u58 58),Z3443⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1915 37),Z2770,Z3665⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z2222 u123 123),Z2895,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
