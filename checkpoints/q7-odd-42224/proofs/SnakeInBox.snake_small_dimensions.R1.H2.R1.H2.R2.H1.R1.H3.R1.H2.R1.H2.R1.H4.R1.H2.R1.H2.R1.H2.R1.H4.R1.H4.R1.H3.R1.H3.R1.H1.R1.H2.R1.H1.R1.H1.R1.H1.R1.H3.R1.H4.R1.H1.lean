import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2470868 : Store4 := (node (node (node (node (node (lf 155653) (lf 129753781928076) (lf 15101272265) (lf 7986798679)) (node (lf 1812127763) (lf 7010591510958326464662) (lf 53332689952801) (lf 1157563658807279808)) (node (lf 2080595991) (lf 9445602264933327044768) (lf 7584161893) (lf 3277139)) (node (lf 1351717) (lf 62128917192781) (lf 69826572574823) (lf 138552827412566))) (node (node (lf 13221798021) (lf 12819226791) (lf 14698569883) (lf 1040507)) (node (lf 30238247673875) (lf 549473243426603050) (lf 7181475939) (lf 3162383)) (node (lf 18144022470681) (lf 179226167279687) (lf 128108474212521) (lf 85772107743256)) (node (lf 56628003282983) (lf 1080987069898653896) (lf 1080995317913796782) (lf 56628003282983))) (node (node (lf 110512261243017) (lf 16174686383) (lf 139103053766813) (lf 140754468946140)) (node (lf 963857191877664914) (lf 69823350956087) (lf 130307497681093) (lf 3309861)) (node (lf 87045020344130017658339344) (lf 3837319128084159954952) (lf 16040943787) (lf 109962437656616)) (node (lf 1035923583082487970) (lf 120960776290500) (lf 8892402629997261095088) (lf 1035923583082487970))) (node (node (lf 1140957193) (lf 3691405347) (lf 69825364418591) (lf 9445881521099197104318)) (node (lf 120407194837147) (lf 140200551833759) (lf 9076870068535266394278) (lf 3227973)) (node (lf 123708011454609) (lf 7315529805) (lf 16980484331) (lf 131953610063926)) (node (lf 6789194545579406164104) (lf 53332287348809) (lf 2023635) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 1008925627905540248) (lf 17114783959)) (node (lf 1237139) (lf 9076653869361651826838) (lf 436900846807679008) (lf 3227907)) (node (lf 6375858207) (lf 55530236715013) (lf 7584161865) (lf 3244383)) (node (lf 1315106069256880132) (lf 62127843385361) (lf 69826438291503) (lf 139654083887216))) (node (node (lf 40134925950981) (lf 35737416622121) (lf 68725987057755) (lf 16980599003)) (node (lf 47832447000599) (lf 4362575901) (lf 15504023779) (lf 3293455)) (node (lf 53328528793625) (lf 14362935495) (lf 1080992019110232232) (lf 105563317338136)) (node (lf 10846928735012546469922) (lf 1522266157846519826) (lf 62129856946257) (lf 10846928735012546469922))) (node (node (lf 1207006483456303108) (lf 12953460905) (lf 123709890863261) (lf 69827243663455)) (node (lf 48380189523976) (lf 4228309023) (lf 1062977070778040484) (lf 3309863)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 68727060930667) (lf 1490998)) (node (lf 22542605918217) (lf 52232641372183) (lf 1007735) (lf 22542605918217))) (node (node (lf 3288604689) (lf 12282388643) (lf 140202833862875) (lf 141304359002337)) (node (lf 1286173) (lf 35738289143856) (lf 9076870067985174806694) (lf 3227975)) (node (lf 1335331) (lf 7315628109) (lf 139104396091597) (lf 123158187999296)) (node (lf 8560118009301034123400) (lf 48934106505241) (lf 2056371) (lf 8560118009301034123400)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 6241869851) (lf 16577650871)) (node (lf 1253523) (lf 101717107875993) (lf 9445746397716005191888) (lf 3326211)) (node (lf 14966595743) (lf 15369576645) (lf 132506789404901) (lf 3309933)) (node (lf 11342749829) (lf 12396716473473078755344) (lf 132507192090855) (lf 11342749829))) (node (node (lf 40134926082057) (lf 62126769446953) (lf 53332555702301) (lf 2072701)) (node (lf 10256777044239291965458) (lf 1423205656265465884) (lf 15504007331) (lf 3277079)) (node (lf 53328528777241) (lf 44535120453701) (lf 7315742763) (lf 138548666662936)) (node (lf 127004935774371) (lf 14698602707) (lf 508967238281003088) (lf 127004935774371))) (node (node (lf 918820095555379332) (lf 16174817457) (lf 1826911) (lf 572024230804963390)) (node (lf 10268893321) (lf 69823216672815) (lf 1892455) (lf 3178801)) (node (lf 106113677893785) (lf 181426532859980) (lf 68727060930637) (lf 1835104)) (node (lf 468396903785332744) (lf 4353854988144777674774) (lf 1007699) (lf 468396903785332744))) (node (node (lf 10805715085) (lf 34638307581975) (lf 140202833862815) (lf 141304358772929)) (node (lf 3394471143134332141580) (lf 141300197744825) (lf 57731273498697) (lf 3195211)) (node (lf 11208532131) (lf 14832738501) (lf 16980484325) (lf 139650862661696)) (node (lf 11745452195) (lf 6510288921) (lf 1126035161941164210) (lf 11745452195)))) (node (node (node (lf 11074084997) (lf 12819243183) (lf 14832853203) (lf 8389615707)) (node (lf 1286277) (lf 105565532782744) (lf 9445746397715736690848) (lf 3326217)) (node (lf 14966579351) (lf 15369543813) (lf 132506789404841) (lf 3342703)) (node (lf 1368103) (lf 132506252353737) (lf 140203907735727) (lf 1368103))) (node (node (lf 92919001325701) (lf 11216124826914795094032) (lf 12839492372788972978204) (lf 68727664771132)) (node (lf 118209782161559) (lf 4362592287) (lf 486445941139456068) (lf 3178785)) (node (lf 35736342700049) (lf 3837319128084159971396) (lf 4501501009324950700074) (lf 125354795368476)) (node (lf 100617059360931) (lf 1728709) (lf 141303419314385) (lf 100617059360931))) (node (node (lf 1433745) (lf 132503030800529) (lf 69825498701911) (lf 140203773386943)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 4353900032388126785574) (lf 3277117)) (node (lf 123708011454621) (lf 15705260236) (lf 139104396091627) (lf 2064508)) (node (lf 97318121824393) (lf 9076770979996205891734) (lf 679987) (lf 97318121824393))) (node (node (lf 14027071633) (lf 531454995955236886) (lf 1144037465621479582) (lf 141303419248833)) (node (lf 2214846491) (lf 869299194036617376) (lf 62129454243881) (lf 3342667)) (node (lf 12013854883) (lf 8707854109071898083468) (lf 1957999) (lf 131954818023496)) (node (lf 96768433094796) (lf 14564384921) (lf 974903) (lf 96768433094796))))) (node (node (node (node (lf 286739) (lf 129754184581260) (lf 15101272217) (lf 7986798647)) (node (lf 3422740499) (lf 9076653869361651925158) (lf 53332555735073) (lf 3162371)) (node (lf 6375596059) (lf 1153027619828400288) (lf 62129454227529) (lf 3342675)) (node (lf 55528088969251) (lf 53331750395921) (lf 62129856897071) (lf 139653010145376))) (node (node (lf 1122313) (lf 16040452263) (lf 16846119067) (lf 1007723)) (node (lf 47830433718291) (lf 549473243426603034) (lf 6778806307) (lf 3211535)) (node (lf 35736342749213) (lf 179227241021511) (lf 132506789159081) (lf 92369177608216)) (node (lf 56628540153895) (lf 1008921229187940496) (lf 1144046262788374702) (lf 56628540153895))) (node (node (lf 900803498022609028) (lf 106114751783081) (lf 15101305037) (lf 139105000063196)) (node (lf 1253401) (lf 69823350956079) (lf 130307766132933) (lf 3326245)) (node (lf 87046200935750735069642768) (lf 114912455614661) (lf 9224444023324234498218) (lf 117659019165736)) (node (lf 1035927981531652258) (lf 1761367) (lf 9445818464107209818288) (lf 1035927981531652258))) (node (node (lf 2214731785) (lf 3691405331) (lf 12913153249393756520478) (lf 9445881518900173848766)) (node (lf 120407060603027) (lf 1144019871287591070) (lf 8781695141208057757862) (lf 3260741)) (node (lf 7084274890716363292816) (lf 5436448781) (lf 139104396091621) (lf 138550679928886)) (node (lf 8560118009301034123428) (lf 6510288983) (lf 2023603) (lf 8560118009301034123428)))) (node (node (node (lf 10872832132) (lf 4228259887) (lf 1794139) (lf 17114783927)) (node (lf 1269907) (lf 9076653868811560468630) (lf 436899747296051232) (lf 3252619)) (node (lf 3468267126628559306774) (lf 1459208065542299652) (lf 7584161833) (lf 3277151)) (node (lf 11342749859) (lf 62128917192721) (lf 13503521126143666995246) (lf 139654889193596))) (node (node (lf 22541666230281) (lf 62125695688745) (lf 53332555816989) (lf 17114816747)) (node (lf 47832446984211) (lf 8389140541) (lf 15772459235) (lf 3326223)) (node (lf 53330676293663) (lf 15436677319) (lf 1080992018976014504) (lf 109961363914776)) (node (lf 10847144907794660253730) (lf 1761491) (lf 62129856946225) (lf 10847144907794660253730))) (node (node (lf 10537279629) (lf 11879653521) (lf 16980353229) (lf 69827243663423)) (node (lf 396334361072549896) (lf 8523341879) (lf 1044961022799544484) (lf 3326247)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 68726792478821) (lf 1572928)) (node (lf 26940786663433) (lf 4353854988144777773126) (lf 974947) (lf 26940786663433))) (node (node (lf 5436088337) (lf 12282388627) (lf 123710025195679) (lf 141304359002305)) (node (lf 51129505521691) (lf 35738289143840) (lf 1908841) (lf 3260743)) (node (lf 2617548835) (lf 14027432133) (lf 16980517101) (lf 125357211287616)) (node (lf 8560118009301034107016) (lf 5973401625) (lf 1859795) (lf 8560118009301034107016)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 6376087579) (lf 2056315)) (node (lf 1286291) (lf 106115288604825) (lf 8302034753247350751392) (lf 3350935)) (node (lf 10671579287) (lf 13490495621) (lf 128108608659657) (lf 3211631)) (node (lf 15369314469) (lf 123709085556937) (lf 140203907735787) (lf 15369314469))) (node (node (lf 9740205143287027277828) (lf 62125695639569) (lf 68725987057693) (lf 68726792364093)) (node (lf 100615582834835) (lf 1564735) (lf 15772442787) (lf 3195163)) (node (lf 35736342732817) (lf 40136939708425) (lf 7449960547) (lf 1277980)) (node (lf 100617059377319) (lf 14430134419) (lf 508967238281003056) (lf 100617059377319))) (node (node (lf 385055) (lf 16174686353) (lf 53332690034775) (lf 572024230268092478)) (node (lf 88520954929289) (lf 69823216672799) (lf 61029808365639) (lf 3309873)) (node (lf 123705863938201) (lf 1794253) (lf 68726792429645) (lf 1867876)) (node (lf 468400752277372936) (lf 9076798002144061571270) (lf 1007667) (lf 468400752277372936))) (node (node (lf 11879456905) (lf 279253416822489110) (lf 140202699612375) (lf 141304224686305)) (node (lf 414364153214640140) (lf 141300197744817) (lf 57731273498665) (lf 3244363)) (node (lf 11476967587) (lf 15906480325) (lf 15906676941) (lf 117661166649416)) (node (lf 15772016811) (lf 5973286937) (lf 1040503) (lf 15772016811)))) (node (node (node (lf 1155205) (lf 11745452199) (lf 14967070931) (lf 1024123)) (node (lf 85772108710020) (lf 4228358195) (lf 9445746396616225063072) (lf 3178765)) (node (lf 14966841503) (lf 1026932878649892996) (lf 128108608430249) (lf 3252619)) (node (lf 30239321546787) (lf 123709085524113) (lf 140203773485287) (lf 30239321546787))) (node (node (lf 110511187370117) (lf 11216124835161333678096) (lf 15101305051) (lf 68726725247036)) (node (lf 118209782145171) (lf 8523358271) (lf 486445941139456036) (lf 3178789)) (node (lf 53328528744465) (lf 3246987285079943315464) (lf 16040960235) (lf 1376296)) (node (lf 127005875298467) (lf 14832836805) (lf 132506789224625) (lf 127005875298467))) (node (node (lf 1433759) (lf 132504104607889) (lf 53332690001951) (lf 9445881521099734106334)) (node (lf 1269787) (lf 140200686117039) (lf 4353927054535982366758) (lf 3350935)) (node (lf 106113677861009) (lf 1679437) (lf 16175177963) (lf 2080894)) (node (lf 101716168319113) (lf 9076798002144061472918) (lf 549504032302579762) (lf 101716168319113))) (node (node (lf 14027202705) (lf 531458844581478422) (lf 1843297) (lf 1157564759124345056)) (node (lf 2214846487) (lf 1153027620231119024) (lf 7047274569) (lf 3178833)) (node (lf 12013887651) (lf 1712209) (lf 62129856929895) (lf 138551887888456)) (node (lf 129754184630436) (lf 123709622509769) (lf 8523800679) (lf 129754184630436))))) (node (node (node (node (lf 141839281831940) (lf 1433647) (lf 14564270233) (lf 7986667575)) (node (lf 5570224147) (lf 9076653869361651925142) (lf 436900847076180048) (lf 3187075)) (node (lf 4228112407) (lf 1613893) (lf 7047258185) (lf 3277149)) (node (lf 55528088969221) (lf 62128917192777) (lf 69826572574767) (lf 131956697071716))) (node (node (lf 22541666164741) (lf 16040583343) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 30238650343447) (lf 549472143243821082) (lf 7181492323) (lf 3244303)) (node (lf 53328528793629) (lf 179227241136199) (lf 1080992019110461640) (lf 1245208)) (node (lf 56628540137507) (lf 6107619411) (lf 1144045712696983726) (lf 56628540137507))) (node (node (lf 900812294115631236) (lf 132503030849705) (lf 16980386013) (lf 140754468831452)) (node (lf 18143619768329) (lf 69823350956063) (lf 130307766132901) (lf 3211559)) (node (lf 87046201075363972919820304) (lf 128107668971721) (lf 1941613) (lf 126455112319016)) (node (lf 1384489) (lf 52232641470535) (lf 9445818464106941382832) (lf 1384489))) (node (node (lf 3288473609) (lf 417827) (lf 12913288357382577635358) (lf 9408965512754617893054)) (node (lf 86871888846994) (lf 1581121) (lf 9076843046387410583718) (lf 3342661)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 132507057823949) (lf 109964048269376)) (node (lf 8560081976655523119240) (lf 53332287348761) (lf 2056419) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 6376104027) (lf 16577781975)) (node (lf 1466515) (lf 106115288719529) (lf 123710025212113) (lf 3285391)) (node (lf 10805829783) (lf 1459221259950268420) (lf 62129453998121) (lf 3318163)) (node (lf 125905424130211) (lf 12396644407632368042000) (lf 13503584177088541573166) (lf 125905424130211))) (node (node (lf 40133852274697) (lf 62126769446959) (lf 68725718605853) (lf 17114816731)) (node (lf 10256632915856673923090) (lf 8389107741) (lf 15369789603) (lf 3211543)) (node (lf 18143888220177) (lf 15436792007) (lf 1925227) (lf 117657945423896)) (node (lf 10847144912193109418018) (lf 1794259) (lf 62129856716849) (lf 10847144912193109418018))) (node (node (lf 10537246853) (lf 16174686377) (lf 16980353181) (lf 572024230805094494)) (node (lf 48380659310600) (lf 8523341871) (lf 1062975421309026468) (lf 3195179)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 68727060930661) (lf 1638472)) (node (lf 26940786647049) (lf 4353854988144777773078) (lf 974899) (lf 26940786647049))) (node (node (lf 5436219409) (lf 1499191) (lf 140202833862871) (lf 141304358904033)) (node (lf 51131384602653) (lf 35738289045536) (lf 62129454243941) (lf 3342663)) (node (lf 6644080675) (lf 14832771277) (lf 16175177933) (lf 131954281152576)) (node (lf 1400875) (lf 6510288969) (lf 1859763) (lf 1400875)))) (node (node (node (lf 4630814725) (lf 7449600047) (lf 4501428942933745877018) (lf 8523849851)) (node (lf 1286297) (lf 105565532897432) (lf 9445746397716005191840) (lf 3178761)) (node (lf 14966579355) (lf 125907571875973) (lf 128108608659625) (lf 3285391)) (node (lf 125905424130181) (lf 132506252353741) (lf 140203907735783) (lf 125905424130181))) (node (node (lf 9740205152083120300036) (lf 62126769446929) (lf 68725718491165) (lf 68727664902236)) (node (lf 118207768879251) (lf 4362592311) (lf 1876069) (lf 3244315)) (node (lf 53328528777233) (lf 44535120453641) (lf 8255299691) (lf 109961632350236)) (node (lf 127005338443943) (lf 14698569875) (lf 508967238012370992) (lf 127005338443943))) (node (node (lf 148437157003280) (lf 106114751733905) (lf 69825498701915) (lf 572022031244836926)) (node (lf 119307817394327) (lf 106115691372719) (lf 4353927054535982596166) (lf 3326257)) (node (lf 106113677893777) (lf 1925325) (lf 13429734148749317144652) (lf 1884262)) (node (lf 468400752277356552) (lf 8191327264458147414166) (lf 811091) (lf 468400752277356552))) (node (node (lf 14026940553) (lf 531458844581576742) (lf 140202699579551) (lf 141304224686273)) (node (lf 10537361549) (lf 141300197744801) (lf 7584161895) (lf 3260747)) (node (lf 12013838499) (lf 15906611405) (lf 16980484301) (lf 125357748158536)) (node (lf 15771984035) (lf 15101272279) (lf 974951) (lf 15771984035)))) (node (node (node (lf 1351813) (lf 12819226795) (lf 16846151899) (lf 8523833451)) (node (lf 1237015) (lf 4228358187) (lf 1859683) (lf 3195149)) (node (lf 8191210140627843104918) (lf 1630279) (lf 132506789388489) (lf 3187075)) (node (lf 56627600613411) (lf 132505178546321) (lf 131407411994799) (lf 56627600613411))) (node (node (lf 92919001391241) (lf 11879702697) (lf 16980353243) (lf 1153060609606910172)) (node (lf 118209782210711) (lf 35738356211759) (lf 468429893160960036) (lf 3195173)) (node (lf 53330676293657) (lf 3837319124235667931144) (lf 15906726115) (lf 100066832859176)) (node (lf 127005875364007) (lf 1777861) (lf 9445818464107210014928) (lf 127005875364007))) (node (node (lf 11678236816) (lf 1466419) (lf 69825498701855) (lf 9445881521099734106302)) (node (lf 6107144219) (lf 140200686117023) (lf 128108608413863) (lf 3178821)) (node (lf 123705863905425) (lf 5436448837) (lf 139104127639781) (lf 105565330604086)) (node (lf 128105521160357) (lf 9076798001593970114710) (lf 2056439) (lf 128105521160357))) (node (node (lf 7674638256168252833928) (lf 4353710854812276670486) (lf 53332690051153) (lf 1157564759124213952)) (node (lf 4228128799) (lf 1153027620231119008) (lf 7047274537) (lf 3342673)) (node (lf 15235113123) (lf 53331750395977) (lf 69826572574827) (lf 125358687682646)) (node (lf 1062946280492531852) (lf 123709622509721) (lf 8523800663) (lf 1062946280492531852))))) (node (node (node (node (lf 1335429) (lf 3288719403) (lf 123709622395033) (lf 17114783975)) (node (lf 5570256915) (lf 9076626847213796245654) (lf 436900847076180000) (lf 3195139)) (node (lf 6375596055) (lf 55530505183301) (lf 7047258153) (lf 3211615)) (node (lf 1315073083908046852) (lf 53331750363153) (lf 69826438324327) (lf 138554572243056))) (node (node (lf 40133852209157) (lf 1450033) (lf 1810525) (lf 16980599019)) (node (lf 47830836387863) (lf 549473242755448858) (lf 6913024035) (lf 3260687)) (node (lf 35736342749209) (lf 127008023060679) (lf 1049465172316979368) (lf 100065759117336)) (node (lf 56628540203047) (lf 5839151123) (lf 1974385) (lf 56628540203047))) (node (node (lf 1207006482650996740) (lf 132504104607919) (lf 15101304989) (lf 2089087)) (node (lf 48380659310614) (lf 4228309039) (lf 1062977070778040516) (lf 3227943)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 62129722712165) (lf 138549740404776)) (node (lf 26940786663461) (lf 47834326425623) (lf 9445818463007429755056) (lf 26940786663461))) (node (node (lf 5435957257) (lf 417811) (lf 123710025195735) (lf 141304359002353)) (node (lf 119857371898002) (lf 35738356162593) (lf 9076870068535266164902) (lf 3211591)) (node (lf 8265006124671624741008) (lf 7315497029) (lf 16175177957) (lf 117660629778496)) (node (lf 8560118005452542083208) (lf 5973401673) (lf 2056403) (lf 8560118005452542083208)))) (node (node (node (lf 872488965) (lf 7449468971) (lf 6241869907) (lf 16577781943)) (node (lf 10403111059) (lf 106115288719513) (lf 123710025113761) (lf 3293443)) (node (lf 12819112095) (lf 13758963909) (lf 7047028777) (lf 3342687)) (node (lf 15369281699) (lf 12396716465226405969936) (lf 13503584176538450182190) (lf 15369281699))) (node (node (lf 40134926016521) (lf 35737416572945) (lf 68725987057741) (lf 1144052860663447770)) (node (lf 10256777031044749778962) (lf 68723839311901) (lf 15772475619) (lf 3227927)) (node (lf 35736342732825) (lf 1646665) (lf 7449976939) (lf 131951596797976)) (node (lf 100616656707747) (lf 1728659) (lf 62129722499121) (lf 100616656707747))) (node (node (lf 13758603405) (lf 12953460881) (lf 9298167940976811278492) (lf 572024230805094462)) (node (lf 10805780631) (lf 8523341855) (lf 1062977070777794724) (lf 3309867)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 62129722662989) (lf 1753174)) (node (lf 468400752277372964) (lf 4353827965996922093590) (lf 1007715) (lf 468400752277372964))) (node (node (lf 2951695242168969035784) (lf 30239992635415) (lf 123710025162911) (lf 141304358904001)) (node (lf 414364153214640154) (lf 35738154827808) (lf 7047274597) (lf 3162443)) (node (lf 2886000675) (lf 15906513101) (lf 139104127590605) (lf 138551351017536)) (node (lf 1342130966160039970) (lf 53332287234073) (lf 1728691) (lf 1342130966160039970)))) (node (node (node (lf 1122437) (lf 11879702695) (lf 14967087323) (lf 8389615723)) (node (lf 1253509) (lf 101717040758936) (lf 9445746397716005126304) (lf 3227913)) (node (lf 12819095703) (lf 15369609413) (lf 132506789404873) (lf 3309935)) (node (lf 15369281669) (lf 132505178579089) (lf 132507192058031) (lf 15369281669))) (node (node (lf 92918464454789) (lf 11215908654132681310224) (lf 12839366271999406604316) (lf 68727664902204)) (node (lf 100615985504407) (lf 4362592303) (lf 59930162274341) (lf 3326235)) (node (lf 53330676293661) (lf 44535120437257) (lf 7449960491) (lf 117658213859356)) (node (lf 127005875314855) (lf 14832787653) (lf 508966138500743216) (lf 127005875314855))) (node (node (lf 1302673) (lf 132504104607913) (lf 53332690034719) (lf 141304358756543)) (node (lf 10805780617) (lf 106115691372703) (lf 4353927054535982596134) (lf 3195197)) (node (lf 123705863938193) (lf 1925339) (lf 132507057873125) (lf 1966192)) (node (lf 128104447402149) (lf 9076798002144061571222) (lf 811059) (lf 128104447402149))) (node (node (lf 11879587985) (lf 531458844581576726) (lf 1008928926708973726) (lf 141304224555201)) (node (lf 990879889489084556) (lf 141300197695665) (lf 62129454243913) (lf 3293515)) (node (lf 11476983971) (lf 14832738445) (lf 9298240007368016167116) (lf 126457259802696)) (node (lf 128654538793122) (lf 14564384969) (lf 974935) (lf 128654538793122)))) (node (node (node (lf 1613957) (lf 16040452267) (lf 14967070875) (lf 8523833435)) (node (lf 17044108140563) (lf 4228358171) (lf 6913040483) (lf 3326221)) (node (lf 1318945) (lf 56630687899719) (lf 132506789388457) (lf 3219847)) (node (lf 30239724216359) (lf 132506252353681) (lf 140203773452463) (lf 30239724216359))) (node (node (lf 110512261177481) (lf 12953460911) (lf 14832853149) (lf 140754468946156)) (node (lf 819742003801809042) (lf 35738356211743) (lf 486445941139210276) (lf 3227941)) (node (lf 53330676293649) (lf 3837319128084159971336) (lf 15906726059) (lf 105564391079976)) (node (lf 819750800968704162) (lf 1810629) (lf 9445818464107210014896) (lf 819750800968704162))) (node (node (lf 1187857) (lf 450611) (lf 69825364451415) (lf 9445881521099733975230)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 9076870068535266394310) (lf 3195205)) (node (lf 123708011454617) (lf 6241787981) (lf 15906726117) (lf 109963377180726)) (node (lf 128105521225897) (lf 1777753) (lf 2023651) (lf 128105521225897))) (node (node (lf 1204243) (lf 105015642742935) (lf 53332690051105) (lf 1157564758318907584)) (node (lf 6375612447) (lf 1153027620231053472) (lf 57731273269289) (lf 3227987)) (node (lf 8338730055520019054755) (lf 62127843418185) (lf 62129856929839) (lf 131955757547606)) (node (lf 129754184630412) (lf 119311441666201) (lf 8523800631) (lf 129754184630412))))))
set_option maxRecDepth 524288 in
private def p2470868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc41f788409103067c44048db8e16118a35ac6b501bd22060cd887890bf1edc19248118bfe09d23ddc22d0a921f3a38fc24905260be238ec71d0f761caa38ec3e707e61cb238dc3f107da1caa38ac3d507ae1834195470d895617c201bc03700f91c0e25085da8e03128c2ed44e78c7618dc21684350c2e1bca271c4e30bbe139a37fc3ed10bd1b6e31488808d231b6c34846d58db61b52361c6db0d851ade36d86b68d3f1b6c34f46998db61a621a8c70d06a101563868054800b1c3400246e38e2a1b8a1d4c71b07511b1e38d86c68d7f1c6c35f46af8e361aba374c71b0dd11bde38f88108d0f1c7c34346df8e3e1b7a36bc71f0dad1a7638f869c8d431c7435043a98dfe0ea2354c70307511a9638083a886a31bdc1a840558d520152350c6a100a91a3e3528054800b1a3c00246918d22001244ec29111391e4e301879291030eb4440403b880a00ea413c4ef104d206e12f881a8ffb147c3fe47e5851a1f923d9c21b0f6523662c088d7893e135a46ac60d064e137a353c6a700a9234e054827891a3177c26646878d0e0012467c03703c123362c0864e9197068c0e846cb83ea07ea349c1ab021f0d4434986ca80ef01dc08748c9895a05fa463c0bb05090906129824100b923160fa817e8d13037c00286890d691bc61a8858b0de21c7c38948c388a20f4a460c611017a0a1245fc37506ee07fa45ec0b907a922ee30a863491730db41ba85c2916f159c26748b588c2117c3e748b38cde16542df48b1895a133235cc6b900a922be04e8844828301540a086b98d421c7435c48ad8ace064c26748ab8b3619721edc1a30b02136a1eac3d50bc20f6a35ec71f0d791a9e38a86a691530f2426c48a7852e0be2452c56d0b85228e28b85950b89228608f82fe913f109c44c489d850a0a0c05b87fe88330acc2bc864e882f106420b83d28fc715e43e0474585ae0b5402e46958d2a143c27d87448d2b1a543a042e184aa1f8a16fc2df05c20172331c03d00f9198633185dd0cc1226e1c285b69133185431c4897813a0f5a44ac09d08a20f5a01fc03f03d1224e1d284530795224630a86508d071c7434180048dc31c6c370488f823e122a446c0a901911a5e38d86969117186c31a48898ad218f23f3c28d0fcd221e30d8885886618e237cc6f906a1220e2f083c0910310f4212487f870e0cfa43ec61b055618e243dc5dd050521e605280a10f4d21de1c283408f9b06bc3e648758152181413b4873863e1362438c24f047e01723ccc2370f320152437c3ef10bd215e1f7885690db18943ad46a38d460152435c8070aea1f82434c31f10cf127c26a4115822a039a432c1a304be0ad42fc827490c706dc14148618a22132242fc3850915217605d828690b70aa442d46f38de60d4242dc12f05d5211e24f84b8811f023c423485981720a1242bc13110ab00c406648538a2a1322069c0d303c1214629185c6909f06bc1414705862e133237ac7050d1b0d4434686f4909b066426c484b833e0b1c13a48498bce0c3c1fb83c0908f044c073484580620fcc0644315862a132a421c09d018d21062868385067d1eb630187ac8f630bec18182dd0f6120fe28a81e2907b17f430a880a907712ec2e786369073068c27f81d086e3201431f8371100d20de2a68636906b06540f34833862e0f02418c4a90622144c265482f832a0c64265482d875a0f02122c24500b920ae2ab88298956131a01dc03b06260d2a123c25b048e0172377c39d00b91a1634286ef06a1209e24f84ba904b08d41c585b690470cb428d83289043185431b48058c8a19042ac85691009207e0e4816b0351195619e80670671194e32a85c90ca520762e685d30ca12036124880c903717fc165827690330c4426348178b0216c240ac5e50c851f2e33587ca90270c9c1ee48118de20d42407c2cb0ee120360c581e08d271a4c37c480b88b21942404c6110e9d201e31388058c520d62401c2db05ba0172400c1e902e207aa3ffc1b300b91ff6126819303d51fee25484c68ff315c426447f786e60dc431e47f5836e079a375c7150dd51fce193860d07b11fc630d86388fdf0c4426547ed835e09a414347eb85b2182c32e44bd893e13bc25e47e783661f9c16a87e98bc60a2210cc1af04d20a02087c219021e01723f3c2d505011f9612181b303d11f8e121805c8fc318fc32286270f491f7e25687da8fbb18241eb46b38e3e1aca366c71f0d991f6e048800a8ed319a43b447d984ae16fa3ebc7530a3a1d5a3eac2570b891f4e25985f08fa30b2c32847cf80aa0d44351871f0de11f361418287022e03023e5c6250c7d1f261d583d88f8f044c04780be8f8b116424347c3825e0bba3e0c4510c991efe1d583d68f7b068c26b47bb87d61dca3bbc3ab07a51a5627e8776806b015401a86a10e3a1a523dcc60309ae175c13c47b78dda1aae02a86930d551ed621984868f6705dc0e147b182aa01723d7c25105fd1eb60d182748f2b180c3ca41f7840607fc0b981f68f5704f417547a9826e0baa3d3c00500aa1a1c38f86a28d170014344c68b0d111e9621e844b06b11e8e00283510d121c6c37947a18c3618da3cfc29306051e7630d879b855618da11cc05504721e66350871d0da11e5e28c81b703d11e560d184d70bae09d23c9c1a70b06135a3c8c3810862122a3c7c3e307e21cb23c6c3110781) (ReplayFast.packedGroup 6 0x1e923f2c515135d00663f281b30486291400c81e2948b016402187e491831d14460805c83cf01cc02181e6948713dc2c08220948312c40d884e091eb13c447a47cd80121f3251fc387027e122a51ec387091121ce278849f10e527b650e89ec94770c1c18487a2822f0a1c08b828294730c0c17d82db141128de098843309151f3613487cc946b06440f5484f84d2213a4bdc97b079d28ce2fd82c30b12193a518c19503d528be30a88cc945b15344104a2b8df60e3a480c2cb120128a616d85990cb9289e2fd88d886e3158c1b8863f0bca1332512c0270199288e13481bb050d011602280d89443005c06c44dd89ba0caa039c1e300e6079a42ec26b10b9287e0ca818d00151fa611882e885031fa41404221863e17f422c84d50b9e193210ec21d044205fa1dac3b5011610920e4c1c904f1287630b854b0c6d286e2158455090d2866213848a92ef0e142424289894225da12ac29304aa090c3a2805d016e0a2250bc0b90c220fe43e44a138c0e284a4f7c42d13dd2856215845509091a0e34186dd0615284e2cf82db0cb91fd614887f494231b1c3474a0f841a082426b4a0d8a221fea504c1551411282e2c884af11a928260a3805c940f12a42b388a383261322377c8a314061bba502c06500ce16da4f4c9e90c6d280e2ca86070cb6046c32e4a0180ce018c24449ff92f60f2a4fec31f079527ee12685be93f304ec06549f7833e066c3d341c9839203224fac60301520fa418f89f2872f0e5c35149f384f217662ec83ce84e309c406549f1885227be30c863893db18e431b836908521bca4f5c22f027e0bba229c45b08a61f3a4f4c5cf0971279e16182c50f9d277627c89dc8f7708b43dd87cf0c2e18da4f2c5850afa1f3a4f1c017003a079a3dac1310f6927860cc84da93bf00bc1c486ae93bb160c2da46af89ee0c7c19f40ad874e1abc05649db89da17ec2c0886691b313b446c48698bfa160443449d98b9e18d24ebc2690c1e06ec14549d5870a122205fc3d907a6046404480be93a723342e784d493a3114424449cf863e136a4e4c61d139124762a3891c939b0eac1e049cb8b022334329861d11e5272630f87ce938f0c1c19c49c5813a0f524e1c5d509a9270625785f0937f187c32648e38716238a4dec31f09a914361c2850d0b6926ee314843d0c8126e622c8484936f04f417649b584aa0c0a4d9c23111d926c60c78197001526be25484e4935b02742288714935704ac17549a98d0e269e3738320848b096412249a58642268e37486f29343135c26a81a1134122560638895090d26863db8320933f043405f431b803e0c6a4cec0250199266e2e9864e93330e941d387a2932f09a4135800a932b029c05187a6872f0984131868684a7094c1cb88a49327068c0e94991858217fc328498f8bfa1164326498d8a9a1e7235bc223037d14c615082a30a62037c35b86f8931702ec1d987f28f8708c43e149898a66176a4c3c2cb1205261612f82cb0f590b1e16482c70d1d1c062bc864c820f03ec083848681f30ae407c82ea84cb09943804983842608340e749818312074207cc0f9054525fe10686f092fb128425c484b84be212a4aac25f014a25524bdc5d509b11aee34186ba8aff08ac2bf49798b2618ac32d49778de6128c345427184e2074a490c6f7128e24843e7497584520b0c17449738c1e12c40dd84e08e23097c38849718c36152431b496f8162032a4b6c2ab0e9525ae165864e8e230b2c15345558aaa0d44388423b8476074a4b4c0690199259e117813905dd259609480a50195258e018833c92c315f432744378dea10da4afc031067d25762a88634928b128c4a248138c1a204a368c6d10475220613a888104ed1aee35d818892b700940c281d492b307540b581d292af06b40e9457f8afe16ca4aac2c904ed254e2b1863c8ad325442b4412d805604b406649518ade0d622b4c7850ad20d6249bc56b126d253e2b58756929b08c44a5c13d05dd25262fc8748928f0b4c16886a2928b060c25d4943820a031a3c1c02b0f05250609a848a91f716dc47d838b0d451ea615487a8927f073c00881d2927b1a1c34586a30afe1bca49dc03103a124e625384d88f0704e406647718cd619dc3c147698ed21dc249bc5710f0924d6012801503a9049e093893385720baa3c4c229056e0ba23b6c7890ee2199c3b647898cd619d43c449318eb624be335874a925b15c432144638e0e118a488c62112522444063492b845e04e417649278276249a488c621020e2442494c0fd01fe19420a2c6b90289249e0158233071601ba492c62108ba244247dc5b70b660e0447d49238c420b34490c5850c9d205640a84cc923f15e4270491d8a9e1bca48dc2bb0ca1246615d8900922f16042fd864c922b151c25084ba92270a1c178828a92230b3c328490f8576216a486c30305fa0b5c438490b8ade15741ac49098c420aec4054907813a0322482c283050e045c04480c09207188440549018c42233247fc2bb05d123f61c3837d11e523ee2be86f691f30c7419c480b8bfa202a466c5fb119923de34786e9064523d624f84d891e7115422e87ce91e300ac477c13b019923b6018850d03a923ae01281d091d315d4473c56106b1239602a87170b15238e1c087ce91c3114446fc31d07a9001600286cf03dd237632086450c4e18a42ba83589083)) (q (ReplayFast.packedGroup 6 0x3ec49485d304ed05be12f862102de2042081c585033e266a080c1030202207413b4a6d8a2a2ce2525c4eb09ea140459d49c58c06271246bc60f11ad13ce30184f2913b182c44e4a3d831e28f250fc57d14d922a62fe88a893ff18044ff49e38bf6287a4e9c5fb13a5235e28a89e28c93180452545c98b921922279c4f311ad0956307825491b317ec46c48738c0221ca560c51515812ac62888ab08e0b12b43824ae38c222cba56ec60915c522ae30388aa9553183c56e4a91896a2aa210dc21b15212cee3a98755167312a43fc4b378a16074a551c5b30b6a0d841c64959817a017211ac235026704cc177495782722a8a47fc2ab11fd1a4e25c897d09461a4c2e541ab92b2255a0b7c2a102de06aa59ac03103a52cce30a864e90c7183c431491f9022247c3274b318ace171a597c3b301760f5a0eac0310a1e075245fc54b0c690dde45f837711722cb610f81f683db07b4153433b86760d0427d8324959f14bc37846fd8d5623cc37e8ace89af084426b4b2b8af21702594c6990df92c9e50080ca964b066401181e496471b841854b218956132258fc5750c85187e30f84550ca11f7e04b87de93a716044e946a9831606c40f2455d89561572348c6910d510c6e18d89cc963b0d8c02345398b0e14e2433c4ef10cd2c6e0c98a4893ff0f8427f831f13fd25de22c83e112ed26b64d6865096330abc175438391c6162c378871907061aaa58bc43d1599025604a8732943f160450f4b1593ca272432749c5834613f426d87b9063a271246bc1a311ad266e4cd8274912f178c12e85ef112e09da019c93f0065296e117813305d91ade27284df02e21ada0a1c06b028522a60d184fd14b62a142e588a8961701a45854b13852218445894933825624ca50fc4d70b9e245a3fac515143e1fd21a5c041062214841a54b1381721fb455fc09115e52a3e27d831f151e2afa47fc23111fd2c460f6817e961f04141e64b0d862214741a34b0b80da1222584c7130b1905ae0b584d8960f062c0f0824b847a092c02e4b0594861d5a581c1b303c12afe1e585d10baa194455f84d88fff1ffc14046498b9e192426b491b8c42246a51ec571116104d609a8a3c9603048c099868e93570b144d54aff88662bf6157889895f708a41764a238c1e288a57cc2ab0eb12bde53286f10c992bd615d87a89383189c4e04add89622b7253eca7d0eb52bce04b800a905f17b4417899695e3217c19c4aef8c5a0d62576c0750b812bae18285c115d30dec19c49e3852206dc4f18997050d2b9e14881b7050109560db8254915718ac4554ae58632065c266415b82b6052c02e49fb8a3227ea571c62d08e6196a3fcc1930ff12b8615e822d05d11e5e122879695bf167c411407b80f616fa56ec1bb09c9227616f889c8e1b1c3456649e3852206dc4f1482f8a2a20ba03bc039144201dc00e81e092ff14bc4bf482389d2208c27044e38a32165427148e1813a23822aec55d09992b6e315870c95b30d9419c4ad7959a132a56ac43d06b12b4e28785070ee92b461b3842f0c692b3e1c78484959b0c5c1ac4acb895a17c2564c3170ae6133a3f5c66f064e165428b87ea958f022404d4ac5813a032a561c10501952b06254819309952afe0cc8abd85660a020dfc171037d2aee2e48836957316542704ab78bd60edc2664465891610342324ab58a8a1322559c23105dd2aae1d58aaa956312a42b3881883cf14540f34aaf803e0f020f3c4a9143e20bc0f34aad80ea01ec0f4441d883a17c2555c3f70f192aa649b85670f0d2a9e2b8877c954b121c1af8488949f0c7c5274aa3846a0bb2550c0670b6925061c58940953f02741404a9d853a14e254dc2ad11312a6602181e0952f0ad41744a958aa210d431d48d983462362549c38b026a1222508c131090d06b650881ac952305dc0df4a8f813a0f42546c0b3050d2a2e0d081d290b3184442c4a89856a1ea2543c2b30f552a160d18272878f176c1e384d8950706044134a818c221dda53fc263014209e2408c25f102109ee06281d284e709ec2e6827294fb17f43a745cb8bae172c13a48c393b6245c18e88c294f71d5c118873a8e0b063c2b9870494f3157c2b9835894ef1d5c466875494eb18fc1ba864090ff00bc43f481185962042539c6290c8529c603280cc94df08cc11588f294db16a42c2848b090a04ec4794a6b8c3e115432685a9090929a634386c50359299e2e2836f0b7d299632882150c99298e02a87168aaf155c2644a618ab218fa52fc6a70d6202c252ec553085e18ea509c615143a208431c855308521f3a3f5c60709c6137c2f284b10fd6284c0df46b9851e0a120a1c6b90285296e40e87ac923f066448f4a598ada156c1ac4a578a0216d252ac86b087a18f2490c5ff124128a601589f8940f00b450347bb846a1eea503c3ef10fd270e30089c293bb14445034019851a0062443c2ad110d21a611589dc89db13b443446cb8abe1b2a467c24b119d28363378a2890c312a4430485d8c222172505c51714151dc62b18a0c8ed31dc43b44a538cea2012365c18f0d950e5e0158025072d29462b0863e949f0e1427b8338949b068c4fa4a438e9a290c3a74a4b89ee0c7c4e1c9c3079d29262ef84c88fcb06dc30787e4919f064446749a588b211544d24829862214844144a4781322916049800a935f0c6426688150956) (ReplayFast.packedGroup 6 0x34e0ad81b301a61f9a570c60d064e02fa546c26b151928362bc84e89407140431b85cf097212ec54a8ae109cd0c5629083148f2f097c5b846ef941a280c12386ee842f085c0df44e38522138c3cb804106512e462f486b8971f08542c6499b933606340ca87da971b12b40054ab98a2212a455c4b8b8c0e165432e4b83895217c2022c0b70089052e5c1814b048d02d619380b49713158c430422d845a0af417647f387ee1fca5a7c7a5169d222633a8888970f12c430782690be12e1615c812305d52e0e5c082fb05aa056a5c0c28f05fa0c0c12d874485e70a4c17982e113c302dc14047558b0213d418f89e10ea910660dd897308320a0a5bfc32f11ed2df61d5860d0be124e6190893896f711744948486957b0fdc1e94755863e13ec2c08649013a2af44e945418a32183c0db84e489a313442a041b5836a1d521d9c3b30ea92ae655c875489c7138c3aa456f8ade1d5248fc91f0ea900860108754948329043aa486390c61d523f2c7e50ea929b653687548d531aa43aa47f58fea1d5235bc6b70ea9288e5118754938327043aa425584aa1d52417c82f0ea927ee4fd87548f2f1e5c3aa4ae795ce1d52455c8ab0ea91fae3f5875495832b043aa4aa995521d5246bc8d70ea9208e411875495632ac43aa41e783ce1d52409c8130ea929de2688a7693bb27743aa46ef8dde1d5246ac8d50ea91fee3fd875493af275c3aa4a0b94161d52430c8610ea91dc63b887549407280c3aa498b93161d52459c8b30ea925ce4b987548d2b134434a483190621d5241fc83f0ea91fce3f98754837b06f43aa41b183621d520ddc1bb0ea90c9e19387548b2f165c3aa459f8b3e1d522cdc59b0ea916462c887548b3b16743aa44b189621d520dbc1b70ea9181e30387548c1b18343aa45198a321d5228ac5150ea9146e28d87548a4f1344293460f8c1e1d52289c5130ea9145e28b87548f6713443d941c189a207022d0c4d10b41070e26881c289d313a43aa44e189c21d52272c4e50ea9137e26f87548b2b16543aa44af895e1d52254c4a90ea90cb6268832c8b4b13442d2452589a21492195c4d10655144628887548a5313442944b6984ae147c2e34b4985fe0bf41248296964f02a440d48cb839e01940e848538062232a41cc03103aa20e442981d0964704ec5934a31904e005425c4a2191c604ec2454115811604523d0c2ad0f412856031833e94130e2c11985b692ef217c42041358c3620da092c385142a25dc22c8431091204d409289e5167a16d206ac15b01aa1f9a1a5c405069527fe4f28b3d0b65228601c8a3083c706bc0f145bb8cde09442dd47d1855e1eea378c51d10310b4630c84290c69040e16881028b1717e431087d08707162c38c845508ba0e0c378842f091604ec35545bb85fe28242cc85bf0b861984228837b0b762284244499985662d221eac7c707a9214e104885e8a630c0c17e82d705c103e61d683b910a503ae15481371565020630d82ab056a097c2fc8277054603e417586370c72020420880eb0a61001616585ff04be185428388110336206c4aa82a70c9e028429b81ef000a1b3c366895b00aa1c4c119858a916329e445848538bd6276220fc6750c7d00a628785f703460c7c4ff8b631126136c22d85d7094e12942e58279042a02ac01443b38952214a08ac41f022909d611582330d4d02d61d980b507b100a643f87cf0d460df43438029067d0116510804483db0e9c1d28999147607b2057c27904ea04140574ae1802a2c8a3ddcae1152a04cc15f8b68826725c44f78a950f9e1eec099499f819e02244cf4b798eb20ab43994b778bee1d3a5bac53b06b1160e2c181a109b52dce11981d2935b0b2c4d6496b8c4225aa5b8c61b0bb527e601689f8966b13fc59a4b6f846608ac3e748bf8c2e22fa1cec39d0b892db615d82ab12ff18542f988910c9e0ba441085ab12fd2dae22c83d0968718dc31c836916861552588c25f04ea0a840cc8b10968315ec5a04b6993de0ba417581230f752d9e16682a1041e193a55cc60715712d962c084f903461ee259ec64d0ca6082c4e44b07835e2c1a598c51f16612b7e30a82af103a27bc59e8636836b06d456f410d821a0302103c61b054203e4174820704712d8e2fb831f09f61362561c0fd15852d861b284b894c7298c2c64b5f84be0ad443a4b5d8aca171a5adc0a90f012c862af8b2096b317a433248c784d6231a5abc1930ab922de2918193062222da5a2cacd1689138e0db84e283c706340f14b39864a2ce24ecca7909991fde4ec84ba8f0b0e744284569921615a42ac87848bb318142ec456f8fee15bc3fd45418a82087c2d0494381fa250a31dc5530c7507360e680ca96ab0abc3ac4b2b965619325a9c755064e1d3a3e2c27504ee069c0d2887887cb0f943e24b51825e2c625a7c3c1169b0c3c1ac4a2b954a28ac2444b4b8102031a44bc451112d2d2612f887492ff208444c8369081a25fa5a3c40b15990e4635086fb07212d162b284c6968714bc5a0c4a509a913de27b84f90e81176605485d8923f17fc48f4b3f8332289a4d6c621135a206a2ecc5d910e929165578a44967b154c4f34b3b881a0e941e54b39896e0cf2597c3090679155e2558556933714843ef87ee903b08bc09940218952144443084c715520084005453186d214c20f6c5530971036e06d81ec8b0b))) (q (q (ReplayFast.packedGroup 6 0xa4403b82b305e607643ad436f919e0b7a0aec03d02ba0362179cb130e9d0a1e3128b66847b08f4581427f807228d20f1c291049a078a12ac2d713c1090e4bd8b091385006e00d801d0122062c00541d99206100a069c7570a3e1d4a00dc01b01a614c206ac45913c5034e12180d2806f0f9c18f84fb0bea25ea00dc01b006e06cc0ad829101aa036401e81d90e8a0be206ac0370366056c14880b704fe0b8417c403785220bcc0f0803d0e8a0a1a00dc40300360bcc00fc1af157d006e20f8255080a035414882f90e8a0b6401e847b03c207ac0d785250fb6007c00d803707420dbc1b68814883f03541488257083e1d1401e81e103d606bc2dc866300361f6a573c01f132d0a1e06982f884ab0a440db8255050e078401e874501a22b9a143c18b036e0a445eb860f050e02cc5ea4bd784d209ac5eac01d00152ebe1fa83ab0c122eba5e9c97f09991fd61b3836106710d2e0208b1306960cb43fa4bd1875e002a5e7c39b09352c3625881b1173525fe0c78abe926f10041cc849a8c97101c1cc8b0c8a670b044bf44d3874e02ac1e6432389a60c8c4c786e70c3a1bda20fc293083d134e32585db09a614cc4d18322883f095c17c42438486056a18ac757126e107a0cac19506292f265e48486979b12a426446d18d421b42269c4590baa0f2c2e784d3131d2f2e392873b0e9a0d2c3a94bc980d612125e3c67902be0c025e2c4591615264e1178992976b0a3412b8bb50cf20bea5dac6791769018e06380630191236e34688da8fb319e43ec49398152029434788790dd224e25e1c86b15ab2b5431f48eb830a23aa5b9c02b16e52f0629087ee869f148c1cc834e9613084c53143978dee2c2215fc4450c7909ce1398279057e0e5a3fac8d701661fd25dfc4fb13792ef6263836b0b792eee0a7846f09311f1602f87c497730f9c22c8a8e976f0c742744bb58e8a05842984bb38652137a559cab30fd203f415b813290a309344284bb1855a27ba4e8c37b13a12ebe23683d2965b2cb40ff4bad85521f0a2bbc3270a550d4e1a983570aed2eae15688209753068c27e80a90f712e9e12085c2974b053c0b0805c8deb02244a944398dea10e25cfc39906992e1602c83a2952f056417f4207952e0bac03482069703148c5c24b1d8c1211b432f405786d2015a2aaca1d15bd015e2978554808b015c02245c58cf205840a785c495af155c56b4abd875a10ec3c64347875618341938abd0a2e0d1a375c6eb0e1528f622889518c1a0eac5cf490b8616217637086f283eb07d42b081fa81ff224417482eb081a03fc11787ce8dbf1b7c185485788861e9e21d8358801f003c58e46af863e0e1435783cf07a2009c1d3845b0f4d13162bc84de80c7018c0a241d78fca06dc42e8328811318a431385e5159a075c044873b12a21314403844b0c8a00744858a3d0cee2e940058a4701221ccc42b8724947b1d2c3138629159a00744368a3d0016291c0488733121e1c92485c6270c522b342f2890b0ae22e043a64ba58c4e18a45668a3c970318a42f3862713f2147428980890c4a201c2258645170219fa4a8c6270c522b342f2890b8ae2131a044c6270c522b342f280891216131a04dc0e9013502263138629159a179404481d792a21332044c51f0a2a06540c681d703ba21b42ee85e90eae002c2c08089050e22b43a44b8190da18a4313861306b2112c32286770cea1d5c29485811556263c3a7414b82962e02137c5d704de136220ec39b0691106e20d841c8843108421185f0917b0ff445e4b718736058424c4a0b88662dc21a3c3990802119c1938a0b169a0d1a5d1c395088612425d0c513095220625cfc327157901e624a8079092129863138a60973b18242368978970b0e642e34b6b8be619325b3c4450c81171602e82470b2e17125a7c40702be126a103c2ab040d280e2a68a028f8b180c3e2416f859605ba547c5fb151d1d562fd8754968b18845b3458581fa1612429c4ff10a5040e2ff810293fb0d4c5a241018bfe0402069c29301a5052e147814a93f310045a7496b85522e122fec60113f9160e27c858287ff17f45b543ef87de27e205ac3ff016922b62ff896a8a630a34298475188022e7233dc51f115911ee23d867a8cfb11ec33e416588f605920b3c47b02cd113e23d844e881311ec204467f88f619fa340c47b0d010e8e23d83a2874311ec1d0447988f611e223bc47b08ed126624c87508927124c3a84497892e1d4224ac4950ea1124624887508937126c3a8415d82ba1d420b0c1610ea105260a48750829b05343a8414f829e1d42233c4670ea110ee21d875082bf057c3a843f587ea1d421fec3fd0ea10fee1fd8750880f101c3a8439f873e1d42247c48f0ea10e6e1cd875087330e643a8448d891a1d42237c46f0ea111c6238875088d711ac3a8446988d21d42236c46d0ea10e561ca87508887110c3a8444988921d421c9c3930ea119b63368750888f111c3a8415382a61d420abc1570ea119e633c87508807100c3a84445888a1d42339c6730ea119a633487508ce319c43a8415982b21d4233bc6770ea110062008750973b179c3138629169d2e6e306832709c92e660c983b292bf143c4af4b9781520f424afc3f312bd2e561be842f09152b5653a86410ac22b5248fc2cb123d2c461658b1097270c742724a9785562a5a5b8c2ad0c71) (ReplayFast.packedGroup 6 0x15143a78aab0ea60b7c4e68305108e2d4a087c445139a1d441d583d30f9202fc233810f15ce27e43e9824281ff11144e6860908da19a43bb83430921023e1f9874d07d61d3c1f880ff0e96023c0cac75b0ce22284315862d06b2110c424408f8eb20fac3a783ab07e61d341ef808f032a1d4c44f878c832b023c3ac86150be603fc3a583eb0e9e0eac1f9874d07e20f7c16f8195093e28b43ab867907322eec12388210a8a0f6c2e1873b0af213cc26a864d0e920c74228861107a506561f883eb0e9e0fcc3a6808f0eb218541a388370ead023e3ac861501fe1d2c1f5874f07560fcc3a683f107be030c5bc844706ce056455587570ea6065430687f3064e0f4c2378467011e03dc025804f148e2b8402e8359096206ec2ce84e8832b0eac2c088c3115a18443a440ff95f21d640ca875b0be60fc41f5874f07e61d341628733088e2aac3a9861501fe20842a2854b0aa615343ab86390732093429184370b82103438042df89de21e207fc3f30e9a0fac3a783f1058a1ccc2238aab0ea61d640ca875b0c2a17cc39d88210a96154c4ba8639057603fa162c1950eb61d641f9874d07d61d3c5aa812f05be2aac3a982c50e76155458c42df96aa06543ad889f0eb106563ac83eb0e9e0eac1f9874d07e20f7c061860908da1ddc5a982df0e662d54097839b0876110c1ac87ed0eae280c3e8875305de1d2456d84ab14f606544cb439b8e9a0b7c1d5846d021e1f7216fc5f50c1211b43bb831d0eb2111c555875309de127c26a857907362be430d8081106e1d243ab82df0cda19821cdc1570736124a43cc34708c714043ab42c58eb218542f983f30e9a0fac1f88b55025e280c3ab83990a4618dc17782eb0a8a152c2a98227058a17044f785790dee118c32641e78be6118432841d783ae06dc0f347bd8346180c3de87b9094e21e2357c31f140e18044fa80a9034a069c35744538c020c7c5a08a0f08a6029a4f0c54d11352226225888893a717dc2d946fd8d3e1be210ccbc914ca1bf206ac4f90346180c5b289e301aa086404e845111be1d3a4dfc77f0dfe1dca1e8c85d06190e96016833f00d6032a053c31f0bfa0f441d280a70f9d25e61fa877691eb14d437b413f827e122a2c6c455137d04fe2068488825704ac09f86a28107020c1e744d7842a135a22bc49f11ea135410988f30b1a298c38984570ded046e2c9811b12f101ee03d83a285231884588418d831a0a42498c74f126226b64c3874893131d244c3874e92f72e1c3a4493b8c220dba48fc621123d24261c485b691c300b43cc46178a16160430b48d789ea16042fc88cd0ba6274c13b88e10ca5185e0d1861691430fec2368b1d16e2200a331c12905a6198a44ec1310dfd20d61d583f5135920b61d58ae083db17540f648158a9a14044f447ed8cda2e723aac401157914d629a89888b971e4c0d382bd0b9500ce0198b368cc70294080845d021505a60b488788c330c2c00980cc8c2f278c22889c4898b16c41068798898722fc31a85530df113062a284c3098213142d8411b8cba046c23b45f7897225f424f858e8b9317e44d645b98c2e186437943a18b660e842d8453188a2124a271c5f909fa1ef2210c50f1275107e0448b82807f06dc28d803e880f0fcc42a43db8cf22e021b3c67902b2111c49b436186ce0d841a043b98a562eca1d0c06d0f310dbe1348aca869b21ac5b342c38b1206841618a330b92194a1a5c51b16190a462568bc0848b0aec1754243889a291210cc4f907b5078e02f8744838f071c2d941d9887a20b20d4c08501520ea20aec679174a0c0205dc0bb02270fd43e4410f955e2b1a068c113084900fe14682d70e8a0b8401f40b38842109201cc523007100de1828ae8803f0a4404b8091001600dc00f80b7160d007e01b80970122002c00f8403052203640a68b06806f025c048800b04d205a401b875305e60f0c148826d038a008c020803d01a21d3444e8a2314fa1d6c24f84f1063e0f9c547845f11ea135419e85890b0e0c1c08781a8806f025c25a815d016602dc01b875701a6076201bc03705e60f0c148834b06521d340da87e482bb00dc25a82f307860a4406181c511ae0cb40ae8bcb036b0f9c3aa415d896a1d5c06981e30fb500e60208407173d00de00f82910eb600dc0d7800b04d602cc44e840302b900de148875b0c162a34005826904321fb200fc2f30786007c04e80b3016e06d41a583290e9a1f9401b81990072147c582875b012e002c134821986de2272039c3b9099900e617983c306521f9414881d9160a1d6c039800b007220d2039c29104d20634039889c83b30a4412281e31142002a0dac2f303b2007c05982910c16090c0da801f043206dc1b742198ea60bcc00f80b307860cb410c874d10e606641b74219807a0a44202803b069a002c0d78aac836b007c05b80b3052206d402080970431090e16f884f15e506d617983e30bee13ac3238753003e02dc04e83c305221d340da875709c60914439831f0332270c1e8857908a2116c1d0805f007a090c0f0852f15050e8630582df16b222720dac2f30c16007c05b83c30b4e14940db836f00ba22742f681b486df02dc0598291007a233c10ccb070015007e179801f0522086404b800b04d60a1430581d880ef291c399401f803e01dc3ed82910fda182c17981d992121d6a03bc29106de)) (q (ReplayFast.packedGroup 6 0x125424c862b0c5a0db41ac42bd80d200a401983fd0bf2138c4e285cf0f810a7e034802900660ff433c86710eae185c3ad406780d200a401983fd01aa0b043ad846d138900ce14f84fd034600cc0e9823106e21d2a019c29f005201a406181a309fa17e403384db057a16d419a803316522a8a033c4f300ce0a7c014823106e21dbc3b58571011216121b8c0690052057c033822701aa0acc17f86770eb1065e3c0877d0ece2a9c04481058cee18fa033c29f034613f42fc84db00ce065c082831f0e9d041606a81a309fa17e43dc8105057a136c03480c300520dc411586ab0dda089c0af82b306420f244f182ff071719c43ad4371857a16cc2da8551066a0e345948032857b08cc55041978bf213f40d181d10302138c24e84f300521d4c055819680cf13f40d1806901860a7c06a85f909b61ee408280670e9502ae188875513b1019e15e82310b6a074c0338335015600ca173c0810e950a7e196802900d2068c27e85f90dea1d5c325819684eb29e45e941978e9e273c3a6412b90d615ac31f402989c6173c2fc802907be04ac4e284510c9a068c27e87b909b6027418e87c9028318243ad412b80520f8c3a740d589fa1e52055c6970d1d00a60d184fd0bf21ee427184db0f2a041425380d5057a04ac01480ab07920504118822f05ce1a845154141927e074c3458a010d1d04ae27e879501aa138c25385d703461ee408285f909b613cc03480c3057a0b040d1814105ce04ac0e7893f0d7a06220a0c1a302821a9c02a86ab0e161ac436086ed01da02bc1908001066a26020a0c99300ce00bc07686eb064103b6232848881ab035437a84e3094a17542e785d709fa1e540d187b9020a17e426d8069018605040c0818f032e073c21682750d6203b4057807f001503b608283c901d905061b880d50dea138c25284a70baa173c24e84fd0f2a068c3dc81050bf2136c279806901861d5c1c580ab079203b40e7893f0d7503b6105823304ea1b6414f80ed0b5e238c168841508560ac2076c485091203b40a0438b89fa07141c5820b04661aac3768321065e0e142948ab50b610e2e28685b506420e2c376869900650dc637a84fd0f2a068c3dc81050b4e10b40c083d506e226143b6442d839e232c206c20b0da10f5606a874b0dea159c27e879505662de42dd833b930a1d6a06ac4e30b9e01a419d874b09e61bd4034826d0eb2022418a85710f9618fc3ad893107f2035219dc885012901a60d184fd0f721c942fc8ba906760fc426d8a7f014a138c25387950daa082c37e832110a600c4206806910ee00543de433b8e4a0cec1ea81a309fa17e453f87b909c6136c3ca84a7011e103627e81a30daa082c052840d06421b9c37686870d5600944b4440d8416029403486d105ce2152034c06910a90f560d184fd0b961ee42718b73081a02942e784a507e600c459a8853019a08ac0a287bd002a0d041bf85af0f9e10b431a433b8e4a0f5419d83f308190cee1ea84fd0e4a068c5b985a70dea071420684e30f720cbc0188b3510a6127425280a50a5208ac0c0868f0f7a1ba400a833b06fe132c5908b470f9d103627e81a316e617e453f84e309b61ee425386d50642029411587b687ab1bd425a8725038a09b4380832f10a60cac0c08779088a0224206877f0a520eac1fa80bf149215a423383d50db51de637a87010f020cbc1958baf130a1e2a380c779088a022420687008ef31dec3c087870a3a0c443aa8aab10561dc622183588e031dfc55587788dfb1bb447886aa8b9708c40d185cb16e624fc3de46f589e61d4a36acb35127e26a2329c66b15a908de24f85810bfe276c3c9858d06421bb437486d5123a16c42d9838b046d041e1c28653070a21fc11981070b6d1bbe408864f03322832339c4590c42245a329c85f0d56271c37c45d3921a053c0b0834790e21d1417d403f807e0d1a2e2c31f09f1159628885651779104e200878c881b19cc4a94363888a19cc40240f38c2a1e6a077c40d086d01863088978801f04c406680f301de121c2458061001e0d8c20986fc8b0b1114321420d8b6e08342d844f98bea219a1b0c01f0e91033e18d8395019e124a191c51f1635081e155825f056a081a169c4f90b020e141c583810b1a042c4f186530c9a06842e785d10c3a272426a86f70646269a085c4f90b020e141c5838108b211744d084a511e626942c14107864a217c373802f06c21bda080c45d05a6041c0808585021515de274857709c11676303866f0ddd15563b88b170de914c61fb882c88df0e645a743eb8cf217142e3849708d6091a1edc4b100150e6e1d18aad00b201d440081c286cf238c2d84347905e218a1a1c50911350c8e22d8b0e80d701ac50a42df823e14c2162c7530a0a1d32121c459131e163432985d30ba20c8c1e540fd8a9e151c28585f3070a00c41a084b703aa16ac537823313aa194c07e8b3c821f10a453582d080cb10bc4ae4013870a1bdc3e786e7064a195419f8065002627841e840ff896a0fd41d588c3122e1844441845106361c541b5899f0925023e06183df07e20fac1f9874f0e9a023c2228aab0ea603fc3ad82430cee19cc3a58757058a043c18e89db16a50b16308860d0e920b0446b424387be0fc41f5874f07e61d34047844515561d4c16f89cd060a1d44061863d0a8a090c08788470c19090e3a884450c7a) (q (ReplayFast.packedGroup 6 0xfce278845681fb0fcc07e4133855e04ca112c6030449033e20180ce820317fc080441984d210622cec50f10710b4e2fd82d2821717ec08542918bfe0a422cbc49f14610dde1f38a8e86db0d541bb42f380360db20ebc2f303ad15de3008bbe8593180416443d58a120f52281c50313c1159625485648ad30f8c5e2426f8b9a09ba0dcc18f037100fe146803e89a718142694557849a2cc212cc2590f09006600d8018877b12ac1de43238ace0c8a12ac28f04a9150e30888c685e70bcc3f283c3065114be017899288d311a43ad40738bd601ca286c44b163d138e334875a89630d544fe440d8be6246a1d9c37b174d0e5e1c2850903262b0420683b287031e7415585530a961e244998396857314041f88825027a08c44db85b70b66226c15c82b707021a8435586dd0e3218642fb40ef88fe03ba236c66d0eb511ae3aa840106221474415835913fa17ac25343eb88da1d6a151c2570cf2138a0c5c5e910f5037e5a280df054505c6258860d031605c42bb407b80f616f21dec55f15c909ce33c87fb0b2e16445d28acd08760fac1cf805d08d60ef424a4217842e09cc0df421b8436150a220c4410e65013e027873289ff18544c7443f887e1cca279c5e10bd618843774447884e111c57e8732896717e441a44a7888620ca0dec1bd09c105ae253816a826b04d43ac42a185420a8c0f780dd0965138e0af879e89af0c443aa83748997109c20a44c1893a127c2a044b386a21b3a0a9c1530e6511be26b81090741119e0c9883088cb02244964437888e1cca0dcc1b903e223221f0c3e1149d05660ac8732885b0a4c39d4415855a1fc2206c30511f213021fec2b3145d0f96221849687af0b0c47943d5870a0fb41a043c9967610dc1af8ad8878f159c43043a98be6248a1cbc9f113d61f3a1c7c3ab0fe50c5e311870284e309345c0422984522a2a0e5c67908dd046e27785f50b02289c169858d0342295c40b82330396151c2a789cb15861f3a034c3870842075410486d0805300a413681c50eb6030c337825100aa09c403481c504a2046c2ca866f05ca0fc42fc85a7062e200c33084510f6a1cd40ea895510960e3658586d0862f17e42d3805f110e1cd40ea895510961b42138c1c504a2046c56983f10bf209b40618317006209c41c6880305b6017c1c788870e72061412f8880871f19bc12881c5052e1ec21c6c3f1062e19bc3d7811f10a909c62ca866f05661984228896505ca169c1388b0b08190c5e0e28251023619bc1f88775030a221c39a831705662e2c45585bb0c5a0cea18bc5950cde0714128811b04be0fc42fc888110ea017c3b9880315ba22ac19d85ba84e30acc138811f0f5d046e30385950cde145c3f5859d14ce046c57740298eb6159c014825100aa144445940298eb6159c13681c50e960e340c080290b2a2ae428887fb1742085c0df831704e72e142e040298bf200a427e81a310a6260c0e888cb004a24e4139438d8ace01544304375831e22c21b9c0a3018d0dc61ca8b5c86db095c28f828d0032057206fc0df0d661a8a1a5c9ed14ba16e219dc56d06b10b2627f89bc83e707cc02e411b86ae18ac08d42c78a3e155a15ec313080211141e0428782620f9213dc62714a108ee1b98375078108963d68a85013a237c13741cf844a16820c4c8870f0d02d625988c48077183405a83270a360d2c01d800a827f160401940d58c3a2582033c08f0e49015602a80950676019c06286250ca621943a540c5910e1d62057c0a901da122c09f87090e0e10bc0d488f480ab068c408875b00aa1c92034c297147101562fc84fd0346019c12f87ad056609e44258865006615e41f880c50cc2114405781a30592122455280d500d2015435086d30df60e3c018823a818b019c2fc81a304be09e4054809d0f5a0b241598811109621940198579018a11440c486090cca179c3ee83dd07ee0caa0c4c3f109fa1d9c337866b0efe1e042bd8b730c361a8c35380650dee1c2c16885a90b5609ec07640c58bf2068c12f87ad056609e4432892f0e9619bc05784fd04be1eb403383f101aa2a9424385f9034609e40548a7f109600cc03487870852031206ac02b161609c2062c2c904be0b1c3e783a90a6902be3a581a309fa09b408f80c503a6089c0e288a680d3068c5b9848913aa16b449f893880cf097c3d682b30bf2068c13c881110ca00cc2bc80af00d2019c0c485f904be09e440880d50cc211b40e784690c4a1f2c53a88e680cf0acc39480670ede02a406a8625163a1d9a0e7cb5b0e6101a605781a304be1eb44088865006615e403480670ede035414340698566057c0c480d50cc211c403441898f1605b633b8bc281ab1da4338876e815f097c2fc81a304f22044425803309fa186c06a80c3012a0ab45d88335106e18dc4b88a950b561bdc37c81cf127e1ab43618189000605b41e380ae81ab17e40d18811006613f406a875a853f19e43d740d58346097c13c809d0f5a0b241598811109621942bc82bd066a0db405480d5053d0db606a8728866b186c1568bb10c6e18e42978435072d0af62bc81a30af61c9404e80a916e60a7c06a82ad17622a543e7429f8ece0eac1fa860908da0f5a06ac6710cc211b42388871152e1c84054873680d321c417f4067856a203a019c0670e960a7c034802902be00cc1fe80d505660af43ad846d163a) (ReplayFast.packedGroup 6 0x676405836314ed02ae3ef87550156063c53c8ae50fb5020e04181538442019a041c753093e202c27e85f5119a1d5c1b18759166619442c3858908a2117c11d81530e9a0c7c4398655033a0c2451d81ed0106176a0a9c5f506c61d6459985870af21d4c24f84fd0732054c3a5867904a2170c2a28591128a209c25c88bb0396125c0c283650e4a047c1b987a282a710042238a5b1256124c0a987248477118422f88b50d56154c5b084c28443202c2fa83df07ce1d3453b839906c61d64328845104421d2c2238493023e2c640a9422182be19e424c421b87860cb439d880b007229da10cc3e7179507d65bd821883a3257c242832508aa268a0bcc37b09022caa0bbc3e3137103c61ab8355089e05dc078417184421d3a095c2d909e21782078c35706aa113c2ac84270a5a1d2c09b80f109561bc43a683ed147e122c243837d14c216f450d88fd13ce2bea078c35706aa113c2ac86270c621d2c00485bd0c7d038e1db8319132e1c3206ec5b908f20b8c0b840b181621a2c18f819d02d60742052c0310142029405481d10b3a2cbc4fb408d8a9a222a023c47105c100d629f81f8801b17a40bc800d0c8200340bc808f0bd2178c2138445089a04f442d890f090e0acc312400d8256038c3ab8179011e0234097885b121e0aa43e1823512d60ad415b84e305de1cec35187490f22292c34e826b001600340238035084e112c21e848b01e20d642d785ad01ba14b41b340358256038c3ab808f011a216c15a874904d6002c00682b7055208d44b586ab0e1e05e448784e30f8604bc2f780c3155e05d41978035019905d63a68409070a0f0c076408d82560234316412b84d21d2415a817481c705e406183630ad604ac2de890f01c504ae09581798eb205ec57c817882f702044cb874882f31d640bc8887013105e62f78759011e186c31c8427155e1e741b4854502f20aec09382b7056600342f485e30bda10041fa874d0e9e0264097813317620dcc3ab833508da2b942f087530b2a0a242bb417996a202620bac2e504da17a42f1825d0186001c0bc817502f6252414a827710ea02743a7821b027a2a2417682eb044e0aac57c81f50f4a143423288dd03f20d6400485bd009611cc53d84571531086e12e8277013a195c1fa8621112e1942100c03107a907fe2dc859b0b42086c27441f184b6172c18041718b2a172c2f0411785b20e2c18040098eb20af4004856b022d059e2268642822f0d8c57a80f7812a038e2268643100e0aec027844d05ca1c9409e82ed044e19840ff820300b2016c0f8801d02ce002c04580f6801317cc172875702de113415d8621081a248c48c80d50c9e15e407187e10c8618242f485dd100e02541ad804f0132024c392800b12ae002445a874f096605c43a481170401038e206845102de0b943ab8919089a15842ba880706b219041d684250c120254071823b01321c943a7800b16be25ea11dc3f5047505be3ab85f305520aec4918919121e0bac1748b010e4a29ec11886c7003e05bc3a442bd8cce0d8c3ab8751088a17cc334874f0576103448c892301aa114422f84610a361c944ab8b5f0f9e1d241ad865f06b20eb41da82bd0cd72e1c005451b86c6024404b800b012a0aa4174822714f6010428d86a88cd30d8c3ab840d123228f2333c2bb0c42103448187a908a21d3c226895107ee273453b830f0ad6201c3214665813a0e3a330c6430c4e07da32fc6270ac2161232ec09d13ad196e1fb803b105919661f581410c01164621d8a588adf0fac0a089788ac71d1c01987628aab00f423cc2dd05b601721edc523073219e43ea414b8cf2052a1cec4f105b217da171c5b5023316841ac40d18232034210ec38f08f225420efc675025501ee1b180890aaa158c288856f0b2201ea0bfc29302a20c0a0bbc67514c105ce28b839c80130b9406182950576030c2f982e50376001c00483db0c1e09a4310829916da1d64327885b0af2208c27083ab16fa07740ef89c1100e05fc0f88575009e07da08bc17d02e605dc1418117043a0b8a32bc3ab07ea05041f584570e29194e02580f68c97114404e88128c8f02645e843e9863e0fa419e462f8a8a228a316c09900150f861f087668a7f14fc101431b87d22232013c3d10f9e009c477423b875608ec18d43d987b211e608c84788c5715e42eb44af895e166c30084e907d60ca2312c4510bed188e0cc8a7e8c3b11cc0e74617809e080a0e7c601039e17da305c48d0b8b156c5d341658af217142ca40e981d20592227c0e9089d058e074816280a303a402840e581d2039207bc0f70e6505260a4873282af055c399444988921cca0a3c1470e65012e0258732809b0134399409981321cca0aac1550e6505460a88732889b1134399409381261cca07ac0f50e650386070873281c7038c39946098c8e19fa23dc64708f5181e323867c85c7191c17146058c8e18ba23cc64708f1169632385a48b47191c2d146038cca1d6a300c65b0eb517de32f875a8bc319743ad45d78cc21d6a238c4710eb5166e2cd875a85bb0b743ad42db85b61d6a239c4730eb511d623a875a8b3f167c3ad42d985b21d6a2e7c6570eb516662cc875a8b27164c3ad45958b2a1d6a2e6c6590eb5172e337875a8b7b199c3ad45bb8cd61d6a2dcc6070eb516d6316875a8b4318ac3ad44f18c161d6a22bc3f70f7d))))) (q (q (q (ReplayFast.packedGroup 6 0x11e40b082dd05c2012c08a848d089201f40ed803506b1045608a8652806f1d641298071071600dc0a6875704a205940e085d70b3205aa0e0c07107160acc16c84790e7a05841cf825f092e12641aa85910b2a171c293887507f61d0a0b2c071029a1d5c128838b02ca0bfc234847107162e94247833a82cb11a4238838b08f217341cf8240829b01c43a9814d0a9a14041c58254829b1d4c038854d05b2059201bc253038200dc038838b045e0e742d085b505b2175c3ab83590b320e545d283e4806f01c412981c1045e1d4c283847110e205345d287570b3200da0a6c38b05b2053201bc38b05b204ac01b85a111721e9a117c75300e20e2c162822f0bae15e41e88ba505fe09443b080330b7217dc2f2825f066a10041fa852b06521dfc272819905d90f462bc85990b3e00cc3b0422f871611c4234887105fe2e94247822f0ec20cee2cc8ba70673171419d422f8a0e08ba162c75300e20e2c16e847910e205841628761073e0ce41aa83d1092d0ce61cf84690b9a0902162c47900be0b942fc82b30a0e097c4aa884b0da2256c44041c18ea6141c038838b0a9a070416c825584aa1e841f5425587160b120e0c7530a9a05963d08164816f02dc12a81c104d21ae215fc4f105b20a3c0af82be84a7094c19c872487d7056417f4339867201c21e8c7610b26215a19cc38b0e920a3c2e9433785b21d22129c2530eb10cce2dc85a10b361782129c73b0ea60ccc038850702ae094c117c38b0eae0bcc01b85d7088608bc3d343358bae12542bc8443087600cc2cd835884a70e2c16e847910e205843ab82f3073e094c2e2835508d20d62199c26d02c90b1611388710b6611c4315427187ea09c215fc11710e211c405b8b91073909c61f58657133e12520b5cba505fd059603881590716025414b8b4907a20c0a072c28f054101c61a68070814b21b427182bf0aea158407240718eb211143a583390ea60294138812f055e030c0e2874916a20bbc159820b02d61d5c236807900e21d3c3ab84f10e9a0ca40b284c10bc2179419a85770a8105ae157812f0186019c1778b51041627bc50e854d0a022a5440a8abb0266139c41d8351002a280c56186bf0e2e0cdc19981870b6205ac2c742718e960ce40618753014a019c3ce85450a9a152c3ab846d04e212443a682c50bea0cac2b7874f063e0f2457c87f0888b0b9c3ac43398e4a1d2c05283610eb21d2c04a80a5038a0ce2072c35908d2039436d407180e2156c1384425873210945c040e5888a100c04880e4892316544fd40a5814a1cea19cc7d1040d01c6200839900e22e8c3d3849080e311a43b88070814b029408841638eae0d8c3ac4111869a1d62068c4350c7502963a580a50ea625ac1578a1d13de20743c48415086a1f3a038c937073204440b1846900e209042c98359169a15b41bc407987d6195c1d583f517460ce41ac85b50876034424a807902c50ce62d085930cb109062e2825306b108be2c984710c15055e2a687a0814b029439d41498eae26cc3a640a5812a1d2c1a6849b05321d64236834d014a047c0a48157048201742cc8af905d61e7415985450672175a052c7530a0e1c94047846d0b4e0d3421b89370e9a00c40528af912ce1e743c481270aa612dc1c88340814b10dc23689370e9a1d4c392800d03aa08bc39284210332023c2838845013a029432b874909e2241224dc34d0eb21d4c3a5898d0ead0d36271834c890316e42d084ae889f26343a942838b96145c0b981b394ce03720a7c28d0182092408b40c185b20e2c146801b09e2053c5d281b30fce0a0c0c5826b073a0fac06044258b2212421f3c28f178d0f4616e8870876b092414682f8829b0bfc238887081cb12540a680e4874b047c0aa837d828e210c3ff43678756087404c86290cd50d9629e853b11a905fe124817e86bf11a41ce4355892e16442e1434785fe0ce624785c285e715e4019859480c7018c49480c685db17e446942e988a218aa15eca9f01950a86486814702aa0d1a110c15500b9086e0cd85490aa20a820f6c1611369079e15985f683971d341b187590c2a17cc27d831f16d6118422f89c309f2135426d8b3301521d4c252821105661d24179873b0062257c1f4835d07a21f3c0368934833b0eb41ac40378bae11c41238469006e1d341cc8a590b8500de2eb8471048e11a401b85a106b2054e1ca88a4806f175c1f5874f07ce2ddc22885e1025616e418f814b02be100c24d80371105052e3a48b970e49050e3a682c509f616542dc856501630b8c2f040a3856611e416c839f0e92125c24d825f07d6100c3a788750e49020e0ac806b02b21eba035c5f3056622442288495092e0fd4201839f0e9e1c943a28b270e9100be017873b02a6067446687570eb217d410d874d09f60c7c41e8b330ca215e42c3858901061d4c24f823b00d6025458c82a30e95020e28f867b049a159c575402f805e06743ac402f805e1c940a9808309fa17d451781e7115220f459986510b0e162422f81430e9a0c7c4af803107d20d7445a86f70de601b41d286ad126a028c058414388d61d5a017c153010612d4061819d0eb223343ab88a9107a1d240a5874b005e11ac3a6402f8bea13f4328846108be2ccc2c48587107a233418f8b43055e00bc0a182ed045e22d43fa835f117500be19f8339005e22d43fa83651175) (ReplayFast.packedGroup 6 0x39e3ab8725176a1d2400180e701d72c9c3a740e78966000a06dc41707b20f4a06cc21f0b4903360d8880c815f17fc4a3889080ff23541b28b9b0446168a037c3f713160d9a029c3270596162c40d84f30c9500d609d802d070e01ba007c1a90de5000e01a8003110e06ba001c035035e03640618753001e000c2d385010a9a02bc0e2894505a2036c2788a0900a60cbc10083850a062104183852b061208342d8809f16de01fc21388be813f04a4203407f8af20c745b7893d0af601fc42f8aa909be002c1e185eb08122aba029c0030186019c2a6850105a2251430d8065019a04a4073818500a625f4341809f018d014e0c28053128a1bdc3d1890b0e26027c0e689d2819b14042a6861b0c6a019450482d1128a03340c280eb01c208ac2bf85b30f46083c10a826716960a9a075c13b09060834070c7cf0d461b7c4be40db8006140406180670a9a0b444a289490e92186c02a825f1096255406d8065068608041c2884104662dbc18485b110be0c5c49e83c509a5036e3a687491292030c033861b00aa097c4aa806502ca072406640af8ea600d400781af01b21cec06180670366000c17287491292030c03385010a9a186c12f89550c6a036c0708343070a08342d880af07de1e62070c5010a9a030c03387491292255430d863501b60194168874d01c2059406340e18a02127c3c9859709720e842bd890a81b704ec24180ea819b153428082d101ce057448a813b02c1000e06180670eae172c1288071000607140148297066e0bfc08f814702aa01742cc812b0bae16d42d0845106b212242b683b280071d5c03882510b96030c033873b051a25243a4861b04be255407080030a8a18cc2a58553092203343a680db097a0604101804b08f204d417f859902d5036e184817505fe047c2458487070e0cc41f940cd84a2172c12c885108f20dec44782fe8007030c038873b051a25243a4806712aa097c30d82d10c6a109c2178003029a060406d811f028e055407a805d093e08142ed80cd018e00b405480a10d4e1a9206dc2510b962d2415984790096194c06d81f8829b141441384bb097e16e428c8595093a12842518a3b0c461382001c74d02d2127c27788270b2e12e42ed830b0dca1b8c36181870006069417686a481c327c431b834b143a29742a286e90dee1244389849f0bb606a413c8277034e2e3c35184f916460fbc1e283208117022c12780e110e104d62e185bf0746077430b40f58a320532038c5cb04a2022a036c8870129016e036807100b604ac07a85d681b3055c09a81ae802b0c041598479007a078400a80d8835f06bc3ac41b385b20a341d283b4835f003c0bec5bb04f626ec436850d06b105d615987c508f105ae0a3805c82d31654128828282cb0274054838f0e9d05763fb848301cd056e0a38220829b16542e5814702aa091c0d940f58bd216d442c847681c311e40a382fc81170bec181815508f101c62cc806d851e0b64278815b03e202dc02e4015813a066413e400f8116071401a815d10da1d2c00787570ad616f400a81370c7a0aa421382eb05de2a244b5820b047201b424583f106c21c9200ac7570b7a03d2007c74b02ba022c01a8753029a01c41b0886d00ce04dc3c887250a02143415487a912d60bbc11a820b0d1e1aac370870f001e14b42a3897d122a0d641828015061607641978174801f1be4215800e80e305343a5803502ba022c3a98501012a21b4226850d0e4a190c320874900ce003409e85450ac213c41ac83ad00e217c425d818100ee031c0d7817d013a038414585cf0db505363a5803515121d2c01a815d10da022c3a98157001a04f4226850d1496023c32185450ac220941ac822d075a01c425c84bb002a01dc0b480c681eb21b40a640e181c203d412581f882c308343e7415d8eb21d2c0ae8035027a022c3a981610eae0fc40b2874902d6127c27785f515f2252c50e89f1024e283c52e8a710f9d05ae27888870a321654520807682cb0714103415d8eb21d2c045815d0e490586227874a82bb02041b0404d840607ec025804d0f662a62075c4c50b6d0236046875281171cec045803501d603c643687570ad616f452a863d01e20532075c0eb006a1d2c09e823105de0aa404580eb0e9621b401a8753089a190c2a282b881d7022c3a5886d006a055c07587570ad616f452a863d01e3112c078835881d703ac01a4157812a1c920a6c63f0c8211044744135910e00d2073c3f105a21fdc25f84bb085e1284051c85d0c31022e39d87590e9600d41c0875280e3127424f85b90be1011e1c5839d008e045a01ac03510da01c41c58b66806f118c3a940358eb200dc038814f006a00dc038838b01161d5c12b80a302ba0c0402d85990bae123c1c582570b86175c2348338814700dc0458757006a01c412b838b01462e942cc85d7068e11a452c40a380e20a4c1c58b48811700d401b80710ea6055c1c5807d84920faa01ac03500e211e40b0803705ba0b841c5807d073e0d5424b85930b220db43d3407d80fa1d5c3a982ad026901f6038838b006e0b7423c82db006a058403e839f086e125a03ec04b05c21d4c3ab854d0c3618d421386530116039c1ab835303ed00d60388479071600dc0f680710b9a11e40b0803705ba0b843a9838b006a186c15688370eae0e7c2e18591014500d6038803708d2)) (q (ReplayFast.packedGroup 6 0x1b3c3a9849f0a0e000c30a85f3097a060c3d181ef097218cc13382a5010e176a012c753005e141c1f8802512b62b0c1c6408584da00bc001845908fe1d3c008c611000600bc22e845907e21a3434283510d621b743648011080e000c01784590e9e11443a9849f0be6141c1f889a50e9a0c2c26c8457097a068440f8ac480d3000c2f98753005e18541f88085011a18d445f8b7b0aa601a45b58a6517922392034c0030ea600bc28383f108a2116422a80af0de600c40e886e9167201a2042c0030be61d4c01785070c2a10a421780d10a96128450e89450976061406a889114ca249414d831701c200c40428a690d0e1a440e985690d450216042884481c31d4c283802f128a0fc408a80e1010a28a206ac003005e114422c847f080e02ba068c02f085e10a400185f30ea6141c30a86f30dee1ba40688a6515ee249401540d1800600bc228845908fa0c944af80af8e9e25443a64011800200944b7400f800a000c30a8157005e0fc42f987530e760a34150847b001e249407a80a3015e22ec2a98011005e000c22a861f090e0acc08f83b4815f000c2f9802f0e76028c07a8925085210bc00840a38ea6127c00186150be6152c50e85870a720a74599401182ae00bc1f8828d0f9e017c09d874506fa0ed2007c28d000617cc3078519083201da002c7590e92000c017875302ae17cc002849f0146004445d85530596206c3cb861f001d028e001858711590046017842f08521d4c24f80030c2a0fc42f986f30dee1b8437480af01a2176c13082630d1628943a984ef000600bc4c383f10642186413784bd0022032a002c157000a028a068c1a9018d02be0178003027611fc05740a3814600bc06a8429000600bc33186150be6097c456881b01a214dc29a80a10e2206a435a40d58ea622fc068c003005e0fc445688110b16084c1c140a3800600bc3a98663130e18541f885f30a021534046810f00ca0b2c491858b145e0354349847f0026028a002c749000626140ab80d1000617cc3a9802f0cc6141c1f882cb115a204440d858b1096187c0cd80a1070600142a584a10d12061425d41158ea60a2434184b881ff00bc1c283ed0ea60cfc1ea8325060e268a068c753005e000c30a85070be61534081806505a2282449282cb162900ae36286a3005608cc0d5407585a605dc396406b8e761d3c01d874c8083017c58a40398af22e9a017c02f012a0104035896d0ea601ac03a8725143a00e203ac0410e9500be035802f0082000c3a980750e962084068854b12ea20744f7875300061f3c56f8123163103ee09689110f9d03d62f982cd0b122cca03ac2af0e9501ae0b480418082025407780750eae132c33c804102be000c03587ae808303bc02080fb01ea1d5c3928067005e1d4c00186790be604b41568bb11222034450e889f0f9e24dc1028ba481f7000c21b81590eae094433c806b05fd03d602080ef0e4a1d5c3a6802f0006101c08f829f055a03d2073c2ad0521033e59380c989661d3a020c00301de185401787530be60b942a680c900821c9403380cf0e920ea407d80e7013a018a073c159086e1004073807681f71d4c28380030b02209c0e38a2681cf09a430781bb13ae244c5e78744819f00bc001813f02ca206a064c0ef0ea61534001802f0a0e01d439280670e9a033401885f305ca032420380fb12460512066c233121101d60778041822a1d4a017c73b005e000c3a980cf00ea010407f800302c20106149804100061d4c55f80cd167e203203ac00300ea00bc3a980e701ff15344b6882081cf000c0b0807585ca00bc07780e7051a01d2073c0ef019e00bc00182e50e4a1d2440d80ff02c9033e01780e7026a05a4001874b003e1d24067815d0a6505a6001816180121d2a09ac02f01ce1d4c04a80ef022b15345d5800281cf00bc001875301ce00242a680f281cf039c3a580ef82da1d6203ac7530006153430a874b117620dc21382ad02b20ed41598745119a04540db80ef07ea01dc2498075101903fe3a980030be614042a68615093e1604517846f122d039e01787530006185441b87250e96019c06780e707ea03be3a7872500060ab45938749051a183c3e6807681cf00bc3a6874b0ea6000c2f9854d1176109c30a8837055a0564073849308a2162c448874905660ed2073c0030be61d4c1d4854d0a020dec2db89110f3200b44b440cf8e9a1d4c2a680031176109c30a84ed01fe1d3a01cc0030ea60aac3ce82bb081a243c44c855301de0baa017c73b0eae000c3a9824d0be604d4201802f0a46010401c834f063a0c1418980cf0d521f6a067c49f09de12f40c0884d03c900be07381350eae058c0b0815d019e05a4001861506c21d3c160802e82d3000c299836082bb0abc04a40cf800617cc22380cf08a222441608748819f0eac20180cf0e29039e09a826d01ce0d843a541358eae04d4073815d02c50586073874a82bb10041cc800306c61d2c223812b05be103209ac0e702c604d40a6c2e70e9104d607381630eae0d8c09a8139000504d609a80030be60cac1fa8a8108a22244001814785761d2a09ccb6d0e9504d6392875309de127c00185f30c2a1d3c095874b055604e4519891b143a08ea095c74b15f20912073c7570546039a07ac6790c2a18e4213806a81cf1d5c33c824d0006058c30a85f301ce10041ed87e30849) (ReplayFast.packedGroup 6 0x46008800309521cec28a862f0f4100460088749004a00d41c5843704e205643a4838b01862d244cc874e806b16e41f880030e76119c0164025804a03ac259802f80061d5453c8ba0804b0fc44c380250e9e1834016c0030e760e5c3a6402580121d3a008c757001f000c2b38b990e750026001821d087e2aaa002c4b50007003c0178003000a2bfc004400f8e960044012802f0006003c3ac81df0eae00b401a86730e9d00d60018753142e0c744ed402d801e1d640ef8757000a1d4c00d873b0a0e00bc00185f300561d3c1f1802d024a1d32016c02f000617cc492826d0186001419787570e9e0ea41f184591526000c017845911ee1a3c1ff80ad079500ae14780b90122288c57940118e960094008802b005a000c3a9874903be23643ab402d800600bc3a489870e9e0eac1fc85c9000617cc029402b8022009401780030ea610b43a481df0e7600ac4c3875704921d3c1fc802d046e289c46b832f03320acc29281e901ae1c7a016c3f90756000c01d85c880571d4c28284ef005e000c4d6806a804b1d2c00880250e4a00ac01783f10ea6000c0028131133a141c50d81df0eae1e4408d860f005a251401a89d501aa1bfa01ac02f000a04c43a6811506e6031c332874e805b1d4c001802f000a04c41f8811b0f2217cc2a280fd0e9a00b422c82430b521222016c02f00061d3c5a983ab07ee087406d8a72805700bc012872507e2001409880030ea6286c00885f30e76077c14680370eae1e4449283a900820ed40158a270b0206641d0818b0a8a151c32188e3143100ae1468005005e183c0db8069109e0a04135810d017a002c46780e8804b1d2c3928025002200bc1f880030ea600140988a1b0a0e1d240ef89870cc61d5c3a78103023614c43a680fd020e0e142be85b0804b1c94017800300221d24331802503be24043ab4025800600bc3a489870e9e1cec1f880050262286c0ef865b006e1d5c3a683850f2200942d889e50afa0212012c005005e22742138003130e1d4c2a285470c8603fc309802d124100463ac800f805e221c002c00f000600d4002800f0022000c079802a800b003c008802b000a0aac037400580560014136805f001e00443a9854d0eae0094015854b0a8a000c30a802f0c0e1c941f8813d1466021c243848b06f623f439d88510e99021e3a9802f00060fc409e8633129626ac5388a1280df000c3a9802f12ea27ac4d58a1280bf0d8439d4005801e000c00280358c620582015c00f0e950096007874b00062db4008c00300121dba007c157005e0fc40018753001e11345298011004a046c3ab40258ea600d4007844d14a600dc00185f302ae00bc1f8801104da249401289450eae0ea4504802b0d5606b437688eb0d0e017c22c8995074e0f3202fc02f00060c943a7884100de1d32012c035001e1134529803702ae0044136863105ca1d5c3a985470a9e000c2f9802f07e20ea4492862100561b3436b86f70b1a29ac2d5840f0822256c132868703de0ac413382a48023000c2f9875302ae00bc007844d14a600dc31882e5004a18841d489250022160427c89170b1a0e842a78547134a23cc21c813b10dd004600185f3005e003c2268a53006e249401283a90c420b9400883c31206263c159857900be021c474840b11f615a43cc4087806a183c007844d14a6190c2f285e90bce189c314806906b20ee4027830f06f20f0404c8093068a25cc005405f801e00940018621005e17cc3a9815707e211345298011131e15f42bc8903056611641e180350c1e24941d486310a8a153c2d48643143e12242f285e9087204ec034889316fe0ee2008c0030be600bc007844d14a600dc4928025075200d417280110a8a017c47487430742102c037857d11f61d043cc8085940a03fa02fc00f002215842ba8545006a000c2f98157005e0fc42268a53006e249401283a905ca0a340db805f005e000c3cc88fb08160d6202fc05f027628143a282bc8023003c22680350c8617a43138085049201a416a80110e890216007844d0c8618a431385e90c8a294c01a83590e86013c424852b010a093c11f82f71181021632186270bca183c59681bd0cc101a61468862808300bc00185f305661d1430f8040806b000c0ab80350be61d4c01789250a0e01a4007863105ca02141d48a090d461b5c1588749000600bc49286210b160b2c12f881b08aa028406f4085804a003a034c00f089a055c2a286430c4e18a403487530a8e153c001802f07e218c43a4858b115a115421c8a1e80d3000c2f9802f006a1d241ac858b130a22b4425835b08aa2b3a01ac035000617cc3a98157005e0fc4007802500d20ea4492854f0a8e29ac51087ce806b00d4034c00f02ae009417280030ea6140401785f3124a0ea41d0857d0b021d244c3858b08a2115405788fb11c203fa01ac00f000617cc3a9802f004a18c41b485470872187c00182cb0e9100963ab844d14a5003e00787588023012c0fb400f800a003c00185f302ae1d4c01781c50c2a0fc413682e500d2046c3ab8251004a18d445f85450aa603d400881f5090e1214197852702f10046136802f0006116422a88f30e9e04ec008402582ae00bc1f880030be61d4c172826d00d2046c30a8429085e028c342869b010a224453280250092021c485803115861f3c5858034810f00bc217842906a2))) (q (q (ReplayFast.packedGroup 6 0x1cea029c0eb00ed00ee092802e806b1c943a6873b10821d5a007c5c90e91002601a80090242039c01d800f00a6046c3ab874b0e921cec15a87e905520402007c009024202240078584807700240be812101120414007c00f00761d22056c5b50159003e0078035806a002203dc08902cd00d60448035011609a40dd80ff016a06745c3403581ae048408a860f17a2002c13580e8801f003c004834d006a1c92029c5bd00f500d609080e70236014c0ba87570e921d3401a873a801f002409080890b0a03740c087250242039c08d800e8203113407d400f8e921cec3a689870e9e1834331800f084207543ab8209046625da06ec1210112161406b8121005e0c1401b84eb01ba039c08d817502021c9c39e875f04021d82080c11b0242039c182898701f6109c226818302021c8c395872f070a040c4a08af08307109c1dd83b7089a04c44df860d112905e639d87250e9a08043ab41778a1e258a0bac3df0f1e20b438d417387da1d32056c0ad06b2011401740e3884e0a1a001c0e3000501ee03d800282d72e340014005800a0862055c0ab0005009e002802682d3129c0014165877a000a0b0c46b0005057649d800280e701cc001415996d2000a0abc2c7000505361b880028293135c00141458372000a09dcb57000504e60c98002826b00140cb412d8fbe000a092c9b1000504862b88002823729b400141178646000a08acae5000504365648002820f09d400140ff831e000a07ec413000503ee232800281f329e400140f386de000a075c18d000503a620f800281cf2e8400140898112000a072c7550005015e002805681c3001418a40d3800a034a06fc99b000503765c4800281af12a400140d581f2000a068c3750005033e0028b42819b155c00140c98e1a000a063c67b000502f645b80028173157400140b3956e000a057c7f9000502b6566800281472aac00140a19522000a049c82900050236365800281171c140014087935e000a042c7ef0005020e40c800280ff2344001406f8ffa000a036c0050fad01a62af800280c714740014059800a0c32022c5730005010618c8002807f131c00140378992000a017c4cd000500b62678002805712b400140258956000a010c5670005007e18880028027148400140098012004c3a58759004a007c39d802b00421d5c57c8ab30129008600184a90a2212c42b3802105c62b944cb8b7c80571d2c012801f0e7600ac47f87568057000c4bf83c6804b000c3a580670e4a003430784a90272003c3ab8025005e00443a68a790a122e6439d8a7b029200c40c081d3099a06641828acd067a166c5db40258e96019c00787570e4a221c09e80630e9a0104016850f070a1bfc53d894d0c6616da007c03f001d004e3ac8009006e0a3c009875900560094036840302be045c02288708057000c01580210eb2183c2548059005e024404b83290016063c13481bb037202d42d184e880b3186c23d8a0b01c900860018ab10ace0ca40488020806f000c01b82d90e4a004c02c87570e7612a4034838b005e0ccc3a6806b06b22b343828a7906b6133403b8181080e1e845d888ed024215245b7406b871616d41af40698e4a221c031874d00ee19744224063800620c40c78076806f17cc392801300ce01643ab873b05ca183c01b802f0e9a248c0318077080e211448882690376051404e81e30515018e49184150f422ec421a854901f500de00285f30c2a1c94009806700b21d5c39d850b021e019401b874d04020e144928923004e15f42a485b0806f000c2f9850b174200dc2a2874f1412116441e82cf13fd0166009873b0c1e00fe001851100ce1c942548ab10ace0f1c3a687fb030200c4287830508420cf40cc8b928027000c01f828d03ad00263ac80090e4a1d2400982e680a7000c2dc84a90a22159c2ca83c70962085c270404180061d341f681c513ba00b43ab40138006004c012806d0806057c1c58041012a1e8420a8545084e125455f8469031e000c25484cd179a2b340ff84dd0901010600185150326092414981eb0aaa0c02012c00312fe20c2009c7490c2a004c39d803b004a1d5c081809500a6010412e8bab055a0b2c10d881080a725fc001404180061d2404a84a901ce2afa01dc9870e9e0eac1fc85c9006f000c2548ba10a262ac403f40138006064c1248293107e06c455f400980121d62008c5b508d210ec1d680b2801305340088749011e002401b8757002600ec017874d00a601043a7405380622232020c031011e241c32b403b805e1d34018831b0191004e3a4808f08661ed444e84510e9a02bc4c38012806f221c012c0030cf214442b3825104e616fa004c0c3038a0a5c0128757001200dc1c5808a806f25243a482e50c2a040c067808f02ca018a004c9490e92023c00480130e9a00d60188841070a259401a831b064a217c374813b0e1203b201ac19f04562cda009c0030b7225243a4808f018607142548ba11062144c0b285450d6e28a4168831d16a6052c2ec89f3079e116c10881990ba2175435584e100ca18dc37c857915390026285808f0c2a043c08189870cc601943a780090e9a2104009885f0a920332012c749006a009421b8679010500d600184a90a2212c42dc85950b96037417184e109be180402c825b02e606fc194847315ad009600184a90a22261c3a7860d123d) (ReplayFast.packedGroup 6 0x2433c8017004209442e185790395003e0048005038a1854007891708a2005c000832b0e9e0184012401b915e044a00cc0210cf20acc16b87450c9e0e7c01c400f8e9e002400087570cf2005c00281c50656094405a8611001e0acc1f580090c2a17d420a87a11762015c3e08978801f002430880170c2a17d4195801b0ca10016000800f0076057c0b6800500121cec01a8758800b030c00480170656001400c403b801e00ec0048581002e0f0c38e874d0e761c9432480a90e920a340da403b8002005c00783c30e3a00660048757002e1d3439d84fb000e0062014c0090c2a16042fa8b33122e27bc4b88a95005100d61fe871e8053042446d400780120944010867901a6031c06681390b7e0534182837b073e0d04011806f03ca0a343d98223038607f40038050801f00043a78029001200040b687590c2a005c195891708a20fd41d58a81001d00a6004873b0eae0d8c06980170656008408b87d90af21d6430a8b6b003711444bc40198cf203341cf80d302fe01f43a28074800710ac21887ce8003000c0be80290006006c00c8000805f00240a8828f016d0066004828f09e20b643ac888702a202da000c019002e1c6c00087590e9a1c941c28a368003002400c80170e36006c2d3802904da1d643a687250e7600d40bc838510d20c7c30d80650002016437286e10d3e0124493809f0d1d00060008407108a23c40948a5e80370314014801b002e0a3400182d90272092417c815502b608f404c80428053000c0be80030eb200a405a88870012092409c829302a21c7c23c803d009607843d981f88053002400c80170e9a0e141f6874909ea1c9451b86af0e9e02d40048003028200642d38139049200a4017804501f201a4171861c805f002410181fb0096013c2688479016100a600480030282006400b874d070a13d42d3832b0052151402280f90b620b8c1d884730af2180c1ee82f508f21f1c21f86528053002412481390282005c026820303f60bc4025804f09a20b8c301847308ea07cc1ac40198032000c0be40198006006401480950312002416c828f0036172c02d40298006006406287570b9605fc05a4019818a000c00c82d9002e1c6c3ab85cb0042094417f811f02b616642e189d10bad006600b871b000600bc3ac87570e4a1d2451b85cb0052008400c402f80061d5c013c07101060a5a00cc37b02b21cea001c01900fe009c001402b801217f42ea82c8804f002400b832b142e002400b8a430075000e00c807f002e1c6c001803b024201ec01380fb084e1bfc0988724804f005c3958741014602aa001c009051a022400b874d09f6188400185a7070a290c1d5815d14ee205c15985450a86002c0c880868007002400b874d01121d5c069894f0cea294c12b802f0b7e295400185790c2205c200cc07f00ba006400b802b001213dc2d385fb0eb21d3439280670e7605e430a8385021e245c22e8065011621a42a48026805701fc015805d8012005c147832b142e00243a68bb90e9d00ae00c807f0012005c3a687250e761d5c34a80310eb2221c1288021001217ec00b874d0eb21854033872501ea00ac3a7831f07d213fc22c8a0715a2161c053402b8756184403b802b04d203fc0ae808d028a080c302815b0096108c20d874500ba256408e4085805603fc01b40198032005c03f801b0e360a342d3847b002e1d643a68725070a28dc1504019802e01fc00d828d0eae034c12b8019001204e4063806f0042055c02080430b4a2bb203fc0850126262404d800907560fe400b832b024203ec09c80db077e01fa04dc089004a0382049c0850126005c3a687250076028c44e40938202021605a87590e92039c3ab80d304ae0214149827f012a10cc45d854502720434101806f007a0142042c0090eae095c069801702e61c940428a3706f6008409c85c103f6055c06c40858eae020e06980758012095c00b8021018e04e4101804103f6012c3d9804303c900ee04480e0802f005c01d8047803e10140ec812d020d00ee00b816d002e05f400b803b008e020c042809b0202024c05180090f1e01d4055c00902622844085848a81271c8c04987428147109c07d409b8efe1cbc080809381c603ea042c01f01120eac0518611087a112c06b83590be22f5c05c4083808e00ec3ab8025804a0022023c01f002e018c017403b802e004c04480fb0a1a02bc21e80d6805f022433a856b111200fc52a80d6803b03041468046802f1d6400e8016804b1cec09f8748803b020c05540178012009419680850076132c041838b0802039400f808501fa220c2f585e7075e026c00b801d083a0d24017847907262dd42f0403b801200941968083010a00ec2138a9a80771004072801f01fa0ebc04d801706920e4c0b28358804b020c200816101ca0eac0b481950126002430a80a3084e007c3ab8359027e22ec48b80250e9215142288ae30075024e1ac873b00d2024a041c759110e0212036c00908661cec3a4813f07ee0eac39280670eae01b40988021112a177c041405580aa0022073c901001103760e280b4810b0214068c01f080210dc0a48647078102de17c823f016e21c2042c0dd010a01da045c00905a6205a042c0090056007c04580ff01a202141d6843f00da028c3a7867309e20b8c07940dd80a602d206bc02506b102d6004874900aa)) (q (ReplayFast.packedGroup 5 0x3c3a484f1002a0aac2d081e70f55003e040801c800f1c940008757003a001400683f1027a001c39d8299001e1d3401880cb013a02d4278828505562a1a007c021001d001e01080d3000d00560048005039e17940564005800a1d5c00489190039001639280050eb200744878100800b000400480050b4e1c9430a801502c20cac047874d09f6009414c801d14661cec018801b0e9e0c7c1bb83e912be11841ae87830721006e308801a804b1c9400a8005004700242d380d302c21d3427d832b0042031c08b8139049a02141828041006e002c24e80bb0e9e0fa45928b62802b00043188725003a04f40954005800a1d641b180050eb200743a4856b151203da002c0090e4a00140b0808f0e9a13ec00a80230e9e0c7c00e874905821762011c0090c2a0fd400e874913221cec160845104490076000874a802b00240008725000a05843a684fb052a00543a780178012031c037830500460fa200ac00500120eac1fa81610656045c05f4005800218c414a8607000a007400b801513110076000875d00aa1cfa00bc0090e4a1d3434a83f10c2a04f43a489910e762e54019852f0b0e0f5a00ac001052a18c43038005004201b4007c063000f021403b40058012169c06980bd019a031c126836b073500060008005000e003c1c582be801f00040038005016a00243a485f5049204e412f829302be0e2c2018014800f00240028001001e01ac00385a7002e03e40a7873b0a52002439280170e9a13d400c85f507160cac2b7874f063e2d042c1895f02ee0e241bf8305014e00fc22885e50739003e0048007002e000400280190bea0e2c195874d0e4a1d242b7874f063e02a42ec814b001e1922003c0050002007403580170032001c39287570012005c3a6838b065603e4128856f0e9e0c7c4af837b0b8615e42c9859900560d645d2845107c9007600b8001000a001c1c580090e9a1c943ab8749034629341798b350e9e1964113815305c50066004832b0ade1c72003c0090eae0004002838b002e1d3439d806709f6034c12b814d05c60074003400f85660ba2003c001000e009a002c001000a003c00c800902c616040e285f5002e0cac172816d0ef6158c1478621036a193409a84511179006600780050002006430a81c5002e1d34012828f005e0ab400481b5005100be00481c5004a0a3c00b874d119a0acc0da8809005d006600486150bea1d5c12880dd00320f9a007c00f000203ba007c009000a005c30a800f006a245c22f846100120f0c38e84fd0bea1d34392831f13be257c5a085830d460dfc37b40358012005c00783c30e3a0014000874d0e4a1d5c18f895f06f6) (q (ReplayFast.packedGroup 4 0x3e09b80a30dfd001602380028003000400e800d000e04dc002875901e20aa40a382ea800b001c0028a890025001600a80030012000439f80df065600343b78089001e0e141f685a701f62b5421387a50c12121409d8451060a0eec00283e0802b000c00680a10e76034c0428abe8027017c001400f8002000c39f80df0ec900364438007812a000a002c1410eed000e002800302221c9400e8007055e04bc03382ef16a2082c0068943026500360008009003a001c5a882b3055e27bc00185f5000a1d5c0b0846d02861d3403c874f063e186c0674003800e0074007875902421c9400680030e9a004c5d6873a802704e400940038012007403381370f2213d4002886f070a0aa411a82eb05de24cc15b80030d4e1294385845301d9004e00f8012801b00740448725001a0484002875701e216f439d880514aa04e4063811701660322009c0130059003e44380078e4a002400e85f502021d64003800501a20064195856f0e9a1d3c27d831f001e2d041e4887c801f00240808759000e03443a68005065615bc3a7831f09f6007400c8757001e1cec018895f02ee08a41ae82ab12ce049c1c8400f8012000427d8023052a005a003c725003a001c007873b05562532007c001003a04f41f880070202169c34080050272014c3a689d508a2) (ReplayFast.packedGroup 3 0xc00681c5000e169c0488097001600040048121000a14a404240018006002404880970016003400e8007046213f40b5809516aa1d6417787d102f603fc091874901aa04cc16180030002100c0b484f10022046407940078006002404a801d00021d5c1b18b5502c20cac00684fd0122025c2fa816300161d340078749142e1d3c18f8003001202544f7802101fe033c03986130c2a001a007c055001b00340018095003a000c000836302de0292006c003012a00740068b550eb21eec009400d8006024404b87570e76034c00580210109001e27880f28003001c000800d003a1d6400780050e99))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470868 : (runProg 6 (evenMask 217) (s2470868,get4 s2470868 0) p2470868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h29 h33 h58 h60 h64 h74 h90 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470868 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u86 Z1127 86) u94 94),(R u106 Z2260 106),(R u57 Z3013 57)⟩,⟨(R u1 Z398 1),Z1388,Z2444,(R Z3316 u124 124)⟩,⟨(R u7 Z716 7),Z1657,(R u60 Z2658 60),Z3703⟩,⟨Z864,Z2025,Z2811,Z4145⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1172 71),(R u101 Z2320 101),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z496,(R (R u29 Z1469 29) u157 157),(R u57 Z2493 57),Z3382⟩,⟨Z759,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2689,Z3939⟩,⟨Z924,(R Z2058 u103 103),(R Z2855 u103 103),Z924⟩⟩,⟨⟨Z187,(R u86 Z1212 86),Z2365,(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z541 u67 67),Z1560,Z2573,Z3495⟩,⟨Z779,(R Z1844 u164 164),(R u101 Z2742 101),Z3987⟩,⟨(R Z966 u67 67),(R (R u106 Z2164 106) u122 122),Z2908,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1250 57),Z2401,Z3261⟩,⟨Z629,Z1598,Z2642,Z3635⟩,⟨Z804,(R u37 Z1908 37),(R u86 Z2788 86),Z4046⟩,⟨Z1017,Z2228,(R u121 Z2937 121),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1135 7),(R Z2274 u124 124),(R u121 Z3037 121)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1392,(R (R Z2460 u64 64) u176 176),Z3321⟩,⟨(R u7 Z725 7),Z1728,(R u60 Z2664 60),Z3753⟩,⟨(R (R Z889 u22 22) u26 26),Z2030,Z2824,Z4164⟩⟩,⟨⟨Z157,Z1187,Z2332,(R u121 Z3137 121)⟩,⟨Z503,(R u29 Z1503 29),(R u121 Z2516 121),Z3388⟩,⟨Z765,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2698 u124 124),Z3945⟩,⟨(R Z938 u3 3),(R (R Z2086 u33 33) u42 42),Z2862,(R Z938 u3 3)⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R u86 Z1219 86),Z2370,Z3225⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u29 Z1565 29),(R Z2589 u122 122),Z3505⟩,⟨Z788,Z1866,Z2755,(R (R Z4017 u26 26) u90 90)⟩,⟨Z973,Z2188,(R u57 Z2919 57),Z973⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1276 121),Z2411,Z3293⟩,⟨Z652,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2646,Z3645⟩,⟨Z811,(R u37 Z1913 37),Z2793,Z4072⟩,⟨Z1021,Z2232,(R u121 Z2941 121),Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1146 7),(R u37 Z2285 37),(R u121 Z3041 121)⟩,⟨(R u106 (R u74 Z470 74) 106),Z1428,Z2482,Z3327⟩,⟨(R u71 Z740 71),(R u106 Z1752 106),Z2674,Z3816⟩,⟨(R u86 Z902 86),(R Z2035 u39 39),Z2833,(R u86 Z902 86)⟩⟩,⟨⟨Z161,Z1200,Z2344,Z3158⟩,⟨(R Z519 u3 3),(R (R Z1526 u22 22) u26 26),(R u121 Z2529 121),Z3427⟩,⟨Z771,Z1819,(R u37 Z2710 37),Z3958⟩,⟨Z947,(R u121 Z2102 121),(R (R Z2880 u64 64) u184 184),Z947⟩⟩,⟨⟨(R Z295 u69 69),(R u86 Z1223 86),Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u74 Z574 74),Z1571,Z2594,Z3545⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2767,(R (R Z4027 u26 26) u90 90)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2195 u171 171),(R u57 Z2924 57),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z362 71),Z1358,Z2418,Z3300⟩,⟨(R Z676 u142 142),Z1639,Z2650,Z3663⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),(R u86 Z2797 86),Z4078⟩,⟨(R u86 Z1050 86),(R u60 Z2242 60),(R (R u121 Z2945 121) u122 122),(R u86 Z1050 86)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1163 71),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨(R u106 (R u74 Z484 74) 106),(R (R Z1446 u90 90) u124 124),Z2486,Z3359⟩,⟨(R u71 Z749 71),(R u106 Z1758 106),Z2680,Z3825⟩,⟨Z917,Z2054,Z2841,Z917⟩⟩,⟨⟨Z181,(R Z1205 u22 22),(R Z2354 u42 42),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z529,(R u29 Z1556 29),(R (R Z2562 u58 58) u178 178),Z3469⟩,⟨Z775,(R Z1839 u164 164),(R Z2722 u181 181),Z3974⟩,⟨Z954,(R u106 (R u74 Z2152 74) 106),Z2902,Z954⟩⟩,⟨⟨(R u71 Z321 71),Z1227,Z2388,Z3257⟩,⟨Z597,Z1586,(R Z2618 u179 179),Z3602⟩,⟨Z800,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2781,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1002,Z2220,(R u57 Z2928 57),Z1002⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1365 u28 28) u155 155),(R Z2432 u103 103),Z3310⟩,⟨(R u7 Z707 7),(R Z1653 u94 94),Z2654,Z3670⟩,⟨(R u65 Z851 65),Z1957,Z2806,Z4110⟩,⟨(R (R u86 Z1123 86) u94 94),(R u106 Z2253 106),(R u60 (R u57 Z3003 57) 60),(R (R u86 Z1123 86) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u86 Z1128 86) u94 94),(R u106 Z2262 106),(R u57 Z3014 57)⟩,⟨(R u1 Z401 1),Z1389,Z2450,Z3317⟩,⟨(R u7 Z720 7),(R Z1658 u94 94),Z2659,Z3706⟩,⟨Z868,Z2026,Z2813,Z4152⟩⟩,⟨⟨Z141,(R u71 Z1174 71),(R u101 Z2322 101),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z497,(R (R u29 Z1470 29) u157 157),(R u57 Z2497 57),Z3384⟩,⟨Z761,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2692,Z3940⟩,⟨Z926,(R Z2059 u103 103),(R Z2856 u103 103),Z926⟩⟩,⟨⟨(R Z189 u67 67),Z1213,(R u106 Z2366 106),(R (R Z3209 u94 94) u122 122)⟩,⟨Z546,Z1562,Z2579,Z3496⟩,⟨Z780,Z1845,Z2748,Z3991⟩,⟨(R Z969 u67 67),Z2170,Z2909,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1251 57),(R Z2404 u39 39),Z3262⟩,⟨Z632,(R Z1603 u93 93),Z2643,Z3637⟩,⟨Z805,(R u37 Z1909 37),Z2790,Z4048⟩,⟨Z1018,(R u60 Z2229 60),(R u121 Z2938 121),Z1018⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1137 7),Z2276,(R u121 Z3038 121)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1393,(R (R Z2461 u64 64) u176 176),Z3322⟩,⟨(R Z728 u143 143),(R (R Z1734 u33 33) u42 42),(R u60 Z2665 60),Z3754⟩,⟨(R u86 Z891 86),Z2031,(R Z2829 u39 39),Z4167⟩⟩,⟨⟨Z158,Z1189,Z2333,(R u121 Z3142 121)⟩,⟨Z509,(R u29 Z1504 29),(R u121 Z2519 121),Z3390⟩,⟨Z768,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2699 u124 124),Z3948⟩,⟨(R Z940 u3 3),(R u121 (R u106 Z2093 106) 121),Z2863,(R Z940 u3 3)⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1220 86),(R u106 Z2372 106),Z3226⟩,⟨(R (R Z571 u28 28) u140 140),(R u29 Z1566 29),(R Z2591 u122 122),Z3506⟩,⟨Z790,Z1868,Z2758,(R (R Z4019 u26 26) u90 90)⟩,⟨Z976,(R Z2191 u171 171),(R u57 Z2920 57),Z976⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1277 121),Z2412,Z3294⟩,⟨Z656,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2647,Z3647⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),(R u86 Z2794 86),Z4073⟩,⟨Z1022,(R u60 Z2233 60),(R u121 Z2942 121),Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1148 7),(R u37 Z2291 37),Z3105⟩,⟨(R u106 (R u74 Z473 74) 106),Z1437,Z2483,Z3328⟩,⟨(R u71 Z742 71),(R u106 Z1753 106),Z2676,Z3820⟩,⟨(R u86 Z903 86),Z2048,Z2834,(R u86 Z903 86)⟩⟩,⟨⟨(R Z163 u3 3),Z1201,Z2345,Z3178⟩,⟨Z522,Z1553,(R u121 Z2532 121),Z3443⟩,⟨Z772,Z1822,(R u37 Z2712 37),(R (R Z3962 u26 26) u90 90)⟩,⟨Z948,(R u121 Z2106 121),(R (R Z2881 u64 64) u184 184),Z948⟩⟩,⟨⟨(R u7 Z314 7),(R u86 Z1224 86),Z2383,(R (R Z3235 u64 64) u191 191)⟩,⟨Z577,Z1572,Z2606,Z3550⟩,⟨Z797,(R u101 Z1891 101),Z2770,(R (R Z4028 u26 26) u90 90)⟩,⟨(R (R Z995 u28 28) u148 148),Z2217,(R u57 Z2925 57),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1362 u28 28) u155 155),Z2420,Z3304⟩,⟨(R (R Z678 u10 10) u142 142),Z1641,Z2651,Z3665⟩,⟨(R u65 Z843 65),(R u101 Z1937 101),(R u86 Z2798 86),Z4106⟩,⟨(R u86 Z1053 86),(R u60 Z2243 60),(R u60 (R u57 Z3000 57) 60),(R u86 Z1053 86)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u71 Z1167 71),(R u101 Z2313 101),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R (R u74 Z487 74) u90 90),(R u29 Z1448 29),Z2487,Z3372⟩,⟨(R u71 Z751 71),(R Z1761 u97 97),Z2683,Z3854⟩,⟨Z919,Z2055,Z2843,Z919⟩⟩,⟨⟨Z182,(R Z1206 u22 22),(R u106 Z2356 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z535,(R u29 Z1557 29),(R (R Z2563 u58 58) u178 178),Z3488⟩,⟨Z776,(R Z1840 u164 164),(R u101 Z2729 101),(R (R Z3981 u26 26) u90 90)⟩,⟨Z958,(R u106 Z2154 106),Z2904,Z958⟩⟩,⟨⟨(R u71 Z330 71),Z1228,Z2389,Z3258⟩,⟨Z599,Z1588,(R Z2619 u179 179),Z3613⟩,⟨Z801,Z1905,(R u86 Z2783 86),(R (R Z4033 u26 26) u90 90)⟩,⟨Z1010,Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1010⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1366 u28 28) u155 155),Z2435,(R Z3311 u124 124)⟩,⟨(R u7 Z710 7),(R Z1654 u94 94),(R u60 Z2655 60),Z3689⟩,⟨(R u65 Z854 65),Z2011,Z2807,Z4112⟩,⟨(R (R u86 Z1124 86) u94 94),Z2254,(R u57 Z3010 57),(R (R u86 Z1124 86) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1129,(R u106 Z2264 106),(R u57 Z3015 57)⟩,⟨(R u1 Z402 1),Z1390,(R (R Z2456 u64 64) u176 176),Z3318⟩,⟨(R u7 Z722 7),Z1712,(R u60 Z2661 60),Z3746⟩,⟨Z880,Z2028,Z2815,Z4154⟩⟩,⟨⟨Z155,(R u71 Z1175 71),Z2325,(R u121 Z3132 121)⟩,⟨Z499,(R (R u29 Z1472 29) u157 157),(R u57 Z2499 57),Z3385⟩,⟨Z762,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2694 u124 124),(R (R Z3942 u26 26) u90 90)⟩,⟨Z932,(R u57 Z2076 57),(R Z2858 u103 103),Z932⟩⟩,⟨⟨(R Z190 u67 67),Z1215,(R u106 Z2367 106),(R (R Z3210 u94 94) u122 122)⟩,⟨Z551,Z1563,Z2580,Z3500⟩,⟨Z782,Z1861,Z2753,Z3994⟩,⟨Z970,Z2181,Z2910,Z970⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u29 Z1253 29) 57),(R Z2408 u39 39),Z3263⟩,⟨(R (R Z646 u69 69) u93 93),Z1606,Z2644,Z3641⟩,⟨Z806,(R u37 Z1910 37),Z2791,Z4067⟩,⟨Z1019,Z2230,(R u121 Z2939 121),Z1019⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1139 7),(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1425,Z2463,Z3324⟩,⟨(R u71 Z736 71),(R (R Z1737 u33 33) u42 42),Z2666,Z3756⟩,⟨Z894,(R Z2033 u39 39),(R Z2830 u39 39),Z894⟩⟩,⟨⟨Z159,Z1191,Z2339,(R u121 Z3143 121)⟩,⟨(R Z514 u3 3),(R u29 Z1510 29),(R u121 Z2523 121),Z3424⟩,⟨Z769,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2700,Z3952⟩,⟨(R Z943 u3 3),(R u121 (R u106 Z2096 106) 121),Z2869,(R Z943 u3 3)⟩⟩,⟨⟨(R u86 Z290 86),(R u86 Z1221 86),(R u106 Z2374 106),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u29 Z1568 29),(R Z2592 u122 122),Z3519⟩,⟨Z791,Z1869,Z2764,(R (R Z4022 u26 26) u90 90)⟩,⟨Z982,(R Z2193 u171 171),(R u57 Z2922 57),Z982⟩⟩,⟨⟨(R u7 Z344 7),Z1341,Z2414,Z3298⟩,⟨Z668,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2648,Z3651⟩,⟨(R u1 Z821 1),(R u101 Z1933 101),(R u86 Z2795 86),Z4075⟩,⟨Z1023,(R u60 Z2240 60),(R u121 Z2943 121),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1149 7),(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨(R u106 (R u74 Z479 74) 106),(R (R Z1443 u90 90) u124 124),Z2484,Z3351⟩,⟨(R u71 Z746 71),Z1754,Z2677,Z3823⟩,⟨Z906,Z2051,Z2837,Z906⟩⟩,⟨⟨(R Z164 u3 3),Z1202,Z2349,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z523,(R u29 Z1554 29),Z2541,Z3445⟩,⟨Z773,Z1825,(R u37 Z2714 37),Z3968⟩,⟨Z950,(R u121 Z2109 121),(R (R Z2884 u64 64) u184 184),Z950⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1225,Z2385,(R (R Z3236 u64 64) u191 191)⟩,⟨Z579,Z1584,(R Z2615 u179 179),Z3551⟩,⟨Z798,(R u101 Z1892 101),(R Z2776 u22 22),(R (R Z4029 u26 26) u90 90)⟩,⟨(R (R Z996 u28 28) u148 148),Z2218,(R u57 Z2926 57),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1363 u28 28) u155 155),Z2427,Z3305⟩,⟨(R u74 Z683 74),Z1642,(R u60 Z2652 60),Z3666⟩,⟨(R u65 Z845 65),(R u101 Z1939 101),(R u86 Z2799 86),Z4108⟩,⟨(R u86 Z1056 86),(R u106 Z2250 106),(R u60 (R u57 Z3001 57) 60),(R u86 Z1056 86)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u71 Z1169 71),(R u101 Z2316 101),(R u57 Z3116 57)⟩,⟨Z493,(R u29 Z1449 29),Z2488,Z3373⟩,⟨Z754,Z1765,Z2685,Z3866⟩,⟨Z921,Z2056,Z2845,Z921⟩⟩,⟨⟨Z184,(R u86 Z1209 86),(R u106 Z2361 106),(R Z3205 u122 122)⟩,⟨Z538,Z1558,(R (R Z2565 u58 58) u178 178),Z3489⟩,⟨Z777,(R Z1842 u164 164),(R u101 Z2732 101),Z3982⟩,⟨Z961,(R u106 (R u74 Z2158 74) 106),Z2906,Z961⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1235,Z2392,Z3259⟩,⟨(R u29 Z609 29),Z1589,Z2630,Z3632⟩,⟨Z802,(R u37 Z1906 37),Z2784,Z4035⟩,⟨Z1011,Z2222,(R u121 Z2935 121),Z1011⟩⟩,⟨⟨Z386,(R Z1367 u155 155),Z2437,(R Z3313 u124 124)⟩,⟨(R u7 Z713 7),(R Z1655 u94 94),(R u60 Z2656 60),Z3696⟩,⟨(R u65 Z856 65),Z2022,Z2808,Z4141⟩,⟨(R u86 Z1125 86),Z2256,(R u57 Z3011 57),(R u86 Z1125 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1132 7),Z2267,(R u121 Z3036 121)⟩,⟨(R u1 Z405 1),Z1391,(R (R Z2458 u64 64) u176 176),Z3319⟩,⟨(R u7 Z723 7),Z1724,(R u60 Z2662 60),Z3752⟩,⟨(R (R Z885 u22 22) u26 26),Z2029,Z2817,Z4163⟩⟩,⟨⟨Z156,Z1182,Z2329,(R u121 Z3136 121)⟩,⟨Z500,(R (R u29 Z1473 29) u157 157),(R u57 Z2503 57),Z3386⟩,⟨Z764,Z1799,(R Z2697 u124 124),Z3943⟩,⟨Z935,(R u57 Z2080 57),Z2859,Z935⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1217,(R u106 Z2368 106),Z3211⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u29 Z1564 29),(R Z2588 u122 122),Z3501⟩,⟨Z787,Z1865,Z2754,Z3997⟩,⟨Z971,Z2185,Z2911,Z971⟩⟩,⟨⟨(R u7 Z341 7),(R u57 (R u29 Z1254 29) 57),Z2409,Z3292⟩,⟨(R (R Z651 u69 69) u93 93),Z1614,Z2645,Z3644⟩,⟨Z809,(R u37 Z1911 37),(R u86 Z2792 86),Z4071⟩,⟨Z1020,(R u60 Z2231 60),(R u121 Z2940 121),Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1145 7),(R u37 Z2281 37),(R u121 Z3040 121)⟩,⟨(R u65 Z424 65),Z1426,Z2470,Z3325⟩,⟨(R u71 Z739 71),(R u106 Z1749 106),(R u60 Z2667 60),Z3757⟩,⟨(R u86 Z897 86),(R Z2034 u39 39),(R Z2832 u39 39),(R u86 Z897 86)⟩⟩,⟨⟨Z160,Z1199,Z2343,(R Z3155 u93 93)⟩,⟨(R Z515 u3 3),Z1516,(R u121 Z2525 121),Z3425⟩,⟨Z770,Z1818,(R u37 Z2703 37),Z3956⟩,⟨Z945,(R u121 (R u106 Z2100 106) 121),Z2875,Z945⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1222 86),Z2379,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u74 Z573 74),(R u29 Z1569 29),(R Z2593 u122 122),Z3524⟩,⟨Z794,Z1870,Z2765,(R (R Z4026 u26 26) u90 90)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2194 u171 171),(R u57 Z2923 57),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R Z360 u136 136),Z1355,Z2415,Z3299⟩,⟨(R (R Z675 u10 10) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2649 60),Z3661⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),Z2796,Z4077⟩,⟨(R (R Z1046 u5 5) u22 22),Z2241,(R u121 Z2944 121),(R (R Z1046 u5 5) u22 22)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u71 Z1161 71),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨(R u106 (R u74 Z481 74) 106),(R (R Z1444 u90 90) u124 124),Z2485,Z3353⟩,⟨(R u71 Z748 71),(R u106 Z1755 106),Z2679,Z3824⟩,⟨(R u86 Z909 86),Z2053,Z2839,(R u86 Z909 86)⟩⟩,⟨⟨Z179,(R Z1203 u22 22),(R Z2351 u42 42),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z525,(R u29 Z1555 29),Z2560,Z3449⟩,⟨Z774,Z1831,(R u37 Z2716 37),Z3972⟩,⟨Z952,(R u106 Z2148 106),(R (R Z2885 u64 64) u184 184),Z952⟩⟩,⟨⟨(R u71 Z320 71),Z1226,Z2386,Z3247⟩,⟨(R u74 Z583 74),Z1585,(R Z2616 u179 179),Z3599⟩,⟨Z799,(R u101 Z1901 101),Z2780,(R (R Z4030 u26 26) u90 90)⟩,⟨Z1000,Z2219,(R u57 Z2927 57),Z1000⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1364 u28 28) u155 155),(R Z2430 u103 103),Z3306⟩,⟨(R Z702 u94 94),Z1650,Z2653,Z3668⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z2800,Z4109⟩,⟨(R (R Z1075 u69 69) u93 93),(R u106 Z2251 106),(R u60 (R u57 Z3002 57) 60),(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u71 Z1171 71),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨Z494,(R u29 Z1450 29),(R u57 Z2490 57),Z3380⟩,⟨Z758,Z1773,Z2686,Z3868⟩,⟨Z922,Z2057,Z2850,Z922⟩⟩,⟨⟨Z186,(R u86 Z1210 86),(R u106 Z2362 106),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z540 u67 67),Z1559,(R (R Z2567 u58 58) u178 178),Z3491⟩,⟨Z778,(R Z1843 u164 164),(R u101 Z2736 101),Z3984⟩,⟨(R Z964 u67 67),(R u106 (R u74 Z2161 74) 106),Z2907,(R Z964 u67 67)⟩⟩,⟨⟨Z334,(R u57 (R u29 Z1248 29) 57),Z2394,Z3260⟩,⟨(R Z621 u5 5),Z1597,Z2641,Z3633⟩,⟨Z803,(R u37 Z1907 37),(R u86 Z2786 86),Z4038⟩,⟨Z1014,Z2223,(R u121 Z2936 121),Z1014⟩⟩,⟨⟨Z387,Z1384,Z2439,(R Z3315 u124 124)⟩,⟨(R u7 Z714 7),(R Z1656 u94 94),Z2657,Z3701⟩,⟨Z859,Z2023,Z2810,Z4143⟩,⟨(R (R u86 Z1126 86) u94 94),Z2258,(R u57 Z3012 57),(R (R u86 Z1126 86) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470868 ok2470868)
