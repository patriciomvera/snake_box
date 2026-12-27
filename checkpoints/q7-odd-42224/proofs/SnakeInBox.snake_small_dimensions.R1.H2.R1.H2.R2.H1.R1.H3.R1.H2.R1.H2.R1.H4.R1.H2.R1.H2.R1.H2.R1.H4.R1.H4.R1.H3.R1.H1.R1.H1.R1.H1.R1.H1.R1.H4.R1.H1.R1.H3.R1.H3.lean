import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2375948 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 11745452199) (lf 68725987057741) (lf 3473717)) (node (lf 14027202705) (lf 1126004372998078634) (lf 13134568226422339960868) (lf 3539301)) (node (lf 119857371906203) (lf 114912455614661) (lf 1135037413930401964) (lf 102265050841116)) (node (lf 12148088997) (lf 51132995510293) (lf 8255299647) (lf 125356808634426))) (node (node (lf 1122313) (lf 11879686313) (lf 139103322218653) (lf 3227975)) (node (lf 99516339658901) (lf 4228341815) (lf 1908841) (lf 3219847)) (node (lf 2214846487) (lf 1925339) (lf 1657385142991847472) (lf 11274936360)) (node (lf 126456052383911) (lf 1540282755513466950) (lf 3293443) (lf 125357748158536))) (node (node (lf 1155085) (lf 4094074917) (lf 778331) (lf 3293521)) (node (lf 10604445847) (lf 17181425840) (lf 1117020815994978472) (lf 10469212167)) (node (lf 53328528793625) (lf 1695823) (lf 141303956185305) (lf 15436447788)) (node (lf 32438613270563) (lf 136904298930389) (lf 3326223) (lf 123159530176596))) (node (node (lf 1433759) (lf 104465887019174) (lf 9445746397715736690848) (lf 3539291)) (node (lf 972861642219094152) (lf 14295834821) (lf 7315693613) (lf 100065759117336)) (node (lf 15100813465) (lf 101553310987325458780586000) (lf 16980598971) (lf 12214362166)) (node (lf 90673421238059478307602444) (lf 104576584825608357357961242) (lf 3326247) (lf 90673421238059478307602444)))) (node (node (node (lf 1613961) (lf 16040583343) (lf 51132995575837) (lf 3211577)) (node (lf 1812127763) (lf 33539064504365) (lf 1062977070778040484) (lf 3408241)) (node (lf 51129505521685) (lf 7969930299079227113608) (lf 131407344681134) (lf 116558702215196)) (node (lf 125906229502117) (lf 12544200348022960848916) (lf 210014908956734) (lf 13422362691))) (node (node (lf 40134926082057) (lf 797232803100295312) (lf 139103053652125) (lf 3408201)) (node (lf 117110136316053) (lf 4228309023) (lf 7047028777) (lf 3441021)) (node (lf 6375596059) (lf 5436448781) (lf 1007667) (lf 125355600674856)) (node (lf 89464347790445215167578120) (lf 1777753) (lf 3482023) (lf 14227767375))) (node (node (lf 10537279629) (lf 99517816152213) (lf 53332555735073) (lf 3424597)) (node (lf 1677910037) (lf 581699) (lf 16040960235) (lf 13422362631)) (node (lf 53328528744465) (lf 909391) (lf 16712007896) (lf 102266661453876)) (node (lf 10994736881380318601250) (lf 136903762026649) (lf 3211543) (lf 138552693194836))) (node (node (lf 5435957261) (lf 3691421737) (lf 6778806307) (lf 3440993)) (node (lf 32437673631771) (lf 15369674949) (lf 68726792429645) (lf 10201194520)) (node (lf 6644129827) (lf 941365585509941392) (lf 1711436586065690716) (lf 116560447045686)) (node (lf 1062946280693907620) (lf 14698569883) (lf 3162411) (lf 1062946280693907620)))) (node (node (node (lf 1351829) (lf 26941055115281) (lf 123709890977949) (lf 3522875)) (node (lf 46730922074131) (lf 68723570860077) (lf 1062977070777794724) (lf 3506545)) (node (lf 121506840682645) (lf 745551) (lf 7449944145) (lf 16644276252)) (node (lf 1368103) (lf 121510599237829) (lf 17249050849) (lf 15301640259))) (node (node (lf 11342651529) (lf 3959873587) (lf 9298154428528259072156) (lf 3162443)) (node (lf 14295670933) (lf 12819292335) (lf 136904835915977) (lf 3359103)) (node (lf 12819112095) (lf 14832771277) (lf 1666398938913718322) (lf 98967589650476)) (node (lf 792726454291169416) (lf 6510288969) (lf 3178761) (lf 15301640271))) (node (node (lf 11611119757) (lf 99517749035156) (lf 12986944728738332016672) (lf 3359063)) (node (lf 2214797321) (lf 46734412161093) (lf 16846282987) (lf 15301640199)) (node (lf 10805829785) (lf 1958095) (lf 8389615723) (lf 13893009460)) (node (lf 102266259734699) (lf 136903761928345) (lf 3195163) (lf 138553498501216))) (node (node (lf 82209907429036952849055752) (lf 171527438139416) (lf 15772475619) (lf 3539297)) (node (lf 50029859659795) (lf 15436726471) (lf 130307900350637) (lf 125354526933016)) (node (lf 55528894275619) (lf 6107603027) (lf 14020088513050138345532) (lf 16644489270)) (node (lf 7449485359) (lf 68725987057755) (lf 3326251) (lf 7449485359)))) (node (node (node (lf 73735) (lf 11215841098488869093392) (lf 139103322218709) (lf 3178821)) (node (lf 46731190542357) (lf 68723570810909) (lf 1071984270166999206) (lf 3424627)) (node (lf 990879889489084556) (lf 1794253) (lf 7047094321) (lf 100066832859176)) (node (lf 127005875314855) (lf 972894631594852500) (lf 3187075) (lf 13422420040))) (node (node (lf 110511187435657) (lf 12550840499) (lf 6510338139) (lf 3342667)) (node (lf 3691192343) (lf 17248542897) (lf 136904835899561) (lf 3473791)) (node (lf 12819095703) (lf 13758931085) (lf 1859795) (lf 13892943916)) (node (lf 1044931881915941000) (lf 53332287332377) (lf 3211535) (lf 2031695))) (node (node (lf 9961593105864873607174) (lf 11437260579116744491030) (lf 123709890961569) (lf 3490135)) (node (lf 119307280507017) (lf 11953868503918762827842) (lf 68726792478821) (lf 85772107743256)) (node (lf 123705863938201) (lf 6510223433) (lf 1007707) (lf 15436513332)) (node (lf 26941055131685) (lf 1794139) (lf 3522845) (lf 2031846))) (node (node (lf 10805715081) (lf 94905178124558541550665754) (lf 13134568226422340206660) (lf 3391845)) (node (lf 10404369013426501148690) (lf 99135754527527676485877828) (lf 130307497500845) (lf 92369446043676)) (node (lf 55528894341157) (lf 14698586323) (lf 140754468946156) (lf 12482895930)) (node (lf 11879702699) (lf 68725718605853) (lf 3522861) (lf 11879702699))))) (node (node (node (node (lf 1155209) (lf 12819226795) (lf 53332555702301) (lf 3506485)) (node (lf 7674638256168252833928) (lf 1126004372998078618) (lf 130307766132963) (lf 3359083)) (node (lf 119859250970779) (lf 119310502125765) (lf 1957999) (lf 10469531676)) (node (lf 125906229469349) (lf 12544200349672429731908) (lf 7449862207) (lf 15436562490))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 139103053717709) (lf 3293511)) (node (lf 117108525703317) (lf 4228341807) (lf 7047258185) (lf 3375485)) (node (lf 4228128799) (lf 128657491869900) (lf 1657384043480219696) (lf 13892911144)) (node (lf 126456052433063) (lf 1540282755513466902) (lf 3326211) (lf 15436677192))) (node (node (lf 24740957921293) (lf 4094074901) (lf 778271) (lf 3342673)) (node (lf 12215107735) (lf 17181425824) (lf 1925227) (lf 11274616839)) (node (lf 18143888220177) (lf 663631) (lf 140754200363224) (lf 16644407340)) (node (lf 58826892337187) (lf 123709622493337) (lf 3440913) (lf 125358553464916))) (node (node (lf 1695919) (lf 104465887019158) (lf 9445746396616225063072) (lf 3318163)) (node (lf 972865490711134344) (lf 15369576645) (lf 8389501005) (lf 102264782405656)) (node (lf 15100813457) (lf 123709085556937) (lf 16846250171) (lf 109963377180726)) (node (lf 97318390243469) (lf 14967087323) (lf 3408169) (lf 97318390243469)))) (node (node (node (lf 1220749) (lf 1450033) (lf 68725718556701) (lf 3227961)) (node (lf 82814444134824463330082835) (lf 33539064504349) (lf 8707908163813707907236) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 8560226109437932765320) (lf 7449976937) (lf 123155772080156)) (node (lf 15369347237) (lf 12544200349672429617172) (lf 210014103650366) (lf 1695811))) (node (node (lf 9740205152083120300038) (lf 1466419) (lf 8265136760400524181660) (lf 3424585)) (node (lf 12147990677) (lf 12819325111) (lf 136904835916005) (lf 3473789)) (node (lf 4228112407) (lf 5167947789) (lf 811091) (lf 15436415016)) (node (lf 97318121824421) (lf 6510288981) (lf 3514795) (lf 14228774996))) (node (node (lf 95118293082253) (lf 12148162724) (lf 12986944728738600517712) (lf 3473749)) (node (lf 2214797335) (lf 680003) (lf 15906726115) (lf 1695751)) (node (lf 10625473221738958618640) (lf 1712335) (lf 140754200363224) (lf 12080144436)) (node (lf 102816082665643) (lf 136904298930377) (lf 3408153) (lf 125359358771296))) (node (node (lf 2214731785) (lf 3691421721) (lf 13060772240729089523746) (lf 3473761)) (node (lf 32437539397651) (lf 1630279) (lf 68726792429613) (lf 13892780056)) (node (lf 1351717) (lf 1008921229322190992) (lf 1711436586065690684) (lf 123157516910646)) (node (lf 1062946280693907596) (lf 16846119067) (lf 3195179) (lf 1062946280693907596)))) (node (node (node (lf 1613973) (lf 3288703017) (lf 139103053766869) (lf 3326269)) (node (lf 29139004465171) (lf 68723570860061) (lf 128108608643239) (lf 3539313)) (node (lf 720662262378037388) (lf 876623) (lf 7449747505) (lf 138548935098396)) (node (lf 10846892702916925472774) (lf 121510599237781) (lf 17249018081) (lf 1884227))) (node (node (lf 13490135177) (lf 3691405331) (lf 9298167940976408625308) (lf 3195211)) (node (lf 1237015) (lf 12819292319) (lf 136904835915945) (lf 3383707)) (node (lf 10671579287) (lf 15906513101) (lf 2056419) (lf 100067101294636)) (node (lf 1044931881915957412) (lf 6510288921) (lf 3178765) (lf 15302516836))) (node (node (lf 647185) (lf 12148048020) (lf 12986944727638820388896) (lf 3408215)) (node (lf 84628054144109948558278664) (lf 55530505183301) (lf 9224444023324234498218) (lf 1884167)) (node (lf 15100813471) (lf 1712209) (lf 8389615707) (lf 116560312827956)) (node (lf 128654538801323) (lf 1117015867454554312) (lf 3244315) (lf 15436906596))) (node (node (lf 9731940489) (lf 1531963) (lf 1876069) (lf 3228003)) (node (lf 50031738707987) (lf 1646665) (lf 139104127639725) (lf 15436283928)) (node (lf 29140078370853) (lf 5704933395) (lf 1711436585126035516) (lf 138550679928886)) (node (lf 3154468903) (lf 53332555816989) (lf 3391789) (lf 3154468903)))) (node (node (node (lf 188423) (lf 97318524526761) (lf 123709890928797) (lf 3227973)) (node (lf 46732801155093) (lf 68723570745373) (lf 1044962122311188646) (lf 3252619)) (node (lf 990878240020267148) (lf 1925325) (lf 1657385143260479568) (lf 102265856147496)) (node (lf 127005875364007) (lf 990909030104334484) (lf 3195139) (lf 13893173320))) (node (node (lf 110512261177481) (lf 12550856883) (lf 794719) (lf 3440973)) (node (lf 3691175955) (lf 17248542881) (lf 128108474212521) (lf 3506559)) (node (lf 14966841503) (lf 15906611405) (lf 1859763) (lf 116559775957036)) (node (lf 1400875) (lf 48933972287513) (lf 3244303) (lf 2031823))) (node (node (lf 1302673) (lf 105015642841239) (lf 141302345441489) (lf 3539287)) (node (lf 119307817394325) (lf 11953940561512800755778) (lf 59930565189677) (lf 92369177608216)) (node (lf 10805813393) (lf 53331750363153) (lf 1007675) (lf 16644472884)) (node (lf 24741897609229) (lf 6241869907) (lf 3178785) (lf 16913318012))) (node (node (lf 11879456905) (lf 94905178115550791936065562) (lf 13134568226422340206628) (lf 3424613)) (node (lf 102815008792731) (lf 99135754527523827993837576) (lf 139104127393965) (lf 94568469331996)) (node (lf 99517413531813) (lf 14631469267) (lf 140754468946140) (lf 13893058618)) (node (lf 11879702695) (lf 53332555767885) (lf 3211569) (lf 11879702695))))) (node (node (node (node (lf 1220745) (lf 12819226791) (lf 68725987057693) (lf 3522869)) (node (lf 1543675923) (lf 1126004372998013082) (lf 130307766132901) (lf 3285391)) (node (lf 1286173) (lf 119311039013063) (lf 909419) (lf 109961632350236)) (node (lf 15369314469) (lf 12544200349672429731860) (lf 210014909087838) (lf 16644522042))) (node (node (lf 40133852274697) (lf 11879686289) (lf 121510330736797) (lf 3342663)) (node (lf 12147957909) (lf 4228341791) (lf 7047258153) (lf 3391869)) (node (lf 6375612447) (lf 1679437) (lf 1007715) (lf 116559507521576)) (node (lf 1384489) (lf 1540279456575832086) (lf 3350935) (lf 16644636744))) (node (node (lf 42334217805837) (lf 3557072917) (lf 122610177917086) (lf 3375445)) (node (lf 1253401) (lf 17181311136) (lf 7449960547) (lf 12080021511)) (node (lf 53328528777241) (lf 647239) (lf 17181909224) (lf 138550008840236)) (node (lf 58827831877675) (lf 136903762026697) (lf 3522833) (lf 15436775508))) (node (node (lf 113261375897744) (lf 100617260679318) (lf 1859683) (lf 3375457)) (node (lf 972865490711117960) (lf 125908377247941) (lf 8389500973) (lf 10201096216)) (node (lf 8264866511433774596240) (lf 123709085556881) (lf 16846119099) (lf 12214460470)) (node (lf 130304007577765) (lf 14832853147) (lf 3506473) (lf 130304007577765)))) (node (node (node (lf 1351821) (lf 3288719405) (lf 68725718491165) (lf 3359035)) (node (lf 1220629) (lf 68723570860085) (lf 1044961022799544484) (lf 3457393)) (node (lf 85837127663781805736230924) (lf 8560262142083443753096) (lf 7449976913) (lf 125354795368476)) (node (lf 15369412773) (lf 121510599237843) (lf 141304224751841) (lf 14227767363))) (node (node (lf 10268844169) (lf 3691421747) (lf 9298167940976811344028) (lf 3457353)) (node (lf 14295474325) (lf 12819325103) (lf 128108608659657) (lf 3506557)) (node (lf 6375596055) (lf 100344827939109294114897932) (lf 811059) (lf 16644374568)) (node (lf 97318121824393) (lf 5973385289) (lf 3547567) (lf 15033172047))) (node (node (lf 112710479126669) (lf 12148162708) (lf 12986944728738600517664) (lf 3490133)) (node (lf 2214797333) (lf 811075) (lf 15906726059) (lf 14227767303)) (node (lf 88521357631641) (lf 1695943) (lf 2056315) (lf 109963242962996)) (node (lf 129204361732267) (lf 123709622395033) (lf 3522841) (lf 15436873824))) (node (node (lf 5435957257) (lf 3691323417) (lf 15504023779) (lf 3490145)) (node (lf 50029725442067) (lf 12027628456416746422278) (lf 59930162339885) (lf 116558433779736)) (node (lf 55528088969251) (lf 1728595) (lf 1711436586065559612) (lf 125356540198966)) (node (lf 1062946280693858444) (lf 1810525) (lf 3244331) (lf 1062946280693858444)))) (node (node (node (lf 1613989) (lf 3288702993) (lf 121510733455517) (lf 3350935)) (node (lf 46732801122323) (lf 33538661785629) (lf 131407143297191) (lf 3359091)) (node (lf 8117288054694580748428) (lf 12175328519692063703106) (lf 7315726417) (lf 94569274638376)) (node (lf 100617059377319) (lf 990910679573217476) (lf 141304157634784) (lf 2031683))) (node (node (lf 13490266249) (lf 3959840803) (lf 1826911) (lf 3244363)) (node (lf 1677910035) (lf 105015911309487) (lf 128108608430249) (lf 3408255)) (node (lf 12819095707) (lf 14832738501) (lf 2056403) (lf 102266124582956)) (node (lf 1044928033423917192) (lf 5973286937) (lf 3195149) (lf 1884239))) (node (node (lf 647199) (lf 1499191) (lf 123709890961617) (lf 3424599)) (node (lf 88520954929301) (lf 55531042054213) (lf 1941613) (lf 2031623)) (node (lf 88521223381137) (lf 5436448841) (lf 8389615675) (lf 123157382692916)) (node (lf 128655344124075) (lf 1008925627771322520) (lf 3326235) (lf 16644866148))) (node (node (lf 10805715085) (lf 34638576050203) (lf 55531981545509) (lf 3342691)) (node (lf 10404368998033204142098) (lf 44535120453701) (lf 139104127590605) (lf 16644243480)) (node (lf 55528357437477) (lf 745555) (lf 141304224653533) (lf 12482797626)) (node (lf 7449468971) (lf 68725718605909) (lf 3440941) (lf 7449468971)))) (node (node (node (lf 319495) (lf 11879702701) (lf 139103322218701) (lf 3342661)) (node (lf 46732801187861) (lf 11658617006051033448476) (lf 1071984270166769830) (lf 3449251)) (node (lf 990879889489035404) (lf 1794255) (lf 1657385143260479536) (lf 11274838056)) (node (lf 100067236446375) (lf 990910679573102740) (lf 3227907) (lf 116561655005256))) (node (node (lf 110512261243017) (lf 1482805) (lf 6510338079) (lf 3178833)) (node (lf 84022336846697872777953286) (lf 17248428193) (lf 136904835670185) (lf 3539327)) (node (lf 1318945) (lf 14832738445) (lf 1728691) (lf 123156845821996)) (node (lf 32438747504683) (lf 53332287234073) (lf 3260687) (lf 16912449615))) (node (node (lf 1433745) (lf 100617327796375) (lf 9445746397716005191840) (lf 3359067)) (node (lf 720660063086346376) (lf 125907840344261) (lf 8389501029) (lf 94568200896536)) (node (lf 15100813469) (lf 5436416017) (lf 16980599019) (lf 138550545711156)) (node (lf 90673421238059478307651620) (lf 6376087579) (lf 3277089) (lf 16913465468))) (node (node (lf 14026940553) (lf 105015911211163) (lf 13134550210374361710628) (lf 3457381)) (node (lf 120409073885339) (lf 99135754527527676485877768) (lf 1135037413930598604) (lf 98966515908636)) (node (lf 11611218085) (lf 1744981) (lf 139105000063196) (lf 116560715481146)) (node (lf 12819243183) (lf 68725987057749) (lf 3375413) (lf 12819243183))))) (node (node (node (node (lf 1351817) (lf 16040452263) (lf 68725718556749) (lf 3359031)) (node (lf 1812111379) (lf 1126002723126591642) (lf 1062977070778040516) (lf 3375473)) (node (lf 51129505521691) (lf 119310502125705) (lf 909359) (lf 13892812828)) (node (lf 12148121765) (lf 12544182333624451366932) (lf 210014909087806) (lf 138550948364346))) (node (node (lf 40134926016521) (lf 11879653521) (lf 139103053717661) (lf 3375433)) (node (lf 14295441557) (lf 4228309039) (lf 57731139051561) (lf 3416479)) (node (lf 4228112411) (lf 5436448837) (lf 1007699) (lf 123156577386536)) (node (lf 3288670245) (lf 1540282755513368598) (lf 3449251) (lf 138551887888456))) (node (node (lf 1207006483456327693) (lf 11363464594523139899412) (lf 1843297) (lf 3391829)) (node (lf 18143619768341) (lf 565315) (lf 109412288176133265261609002) (lf 12214255623)) (node (lf 53328528777233) (lf 778319) (lf 17181909208) (lf 100067638165556)) (node (lf 10994736874783114616866) (lf 119311307448473) (lf 3522835) (lf 16644735060))) (node (node (lf 1187857) (lf 104465886920854) (lf 7181475939) (lf 3408225)) (node (lf 1269787) (lf 15369609413) (lf 7315497005) (lf 109961363914776)) (node (lf 2886000675) (lf 1008921229322191048) (lf 2072701) (lf 13893025846)) (node (lf 792728653582860428) (lf 14967070875) (lf 3522857) (lf 792728653582860428)))) (node (node (node (lf 1613965) (lf 3288719401) (lf 139103322218715) (lf 3440955)) (node (lf 29138736029715) (lf 33539064438813) (lf 1062975421309026468) (lf 3482023)) (node (lf 121506572230805) (lf 647245) (lf 7449976881) (lf 15436316700)) (node (lf 1026919682631073957) (lf 119311307530437) (lf 17249050873) (lf 15033172035))) (node (node (lf 11342585993) (lf 3959857203) (lf 9298167940976811278492) (lf 3490121)) (node (lf 117110136348821) (lf 12819325087) (lf 128108608659625) (lf 3539325)) (node (lf 10805829783) (lf 14027432133) (lf 679987) (lf 138549740404776)) (node (lf 128104447385737) (lf 5973385241) (lf 3383707) (lf 15034081376))) (node (node (lf 112711552868493) (lf 99517749035156) (lf 12986944728738600452128) (lf 3539285)) (node (lf 1677893641) (lf 1613893) (lf 16040943843) (lf 15033171975)) (node (lf 10805829789) (lf 1827023) (lf 1024123) (lf 12080242740)) (node (lf 129205167038635) (lf 136904298930329) (lf 3162395) (lf 16644833376))) (node (node (lf 5436088337) (lf 3557105689) (lf 15772459235) (lf 3514795)) (node (lf 50031738724379) (lf 13826064583) (lf 139104127639781) (lf 123155503644696)) (node (lf 29140078338083) (lf 696403) (lf 14020088513050138345532) (lf 15436529718)) (node (lf 4228259887) (lf 53332555817045) (lf 3309867) (lf 4228259887)))) (node (node (node (lf 882795696851353736) (lf 3288670225) (lf 139103053766813) (lf 3547567)) (node (lf 29139004497941) (lf 68723570810925) (lf 1071984270166999238) (lf 3391859)) (node (lf 990879889489084564) (lf 1695949) (lf 7315529777) (lf 98967321215016)) (node (lf 127005338443943) (lf 990910679573217428) (lf 3162371) (lf 16912449603))) (node (node (lf 92919001391241) (lf 12282405043) (lf 6510338139) (lf 3293515)) (node (lf 2080579607) (lf 860289795624386718) (lf 136904835899593) (lf 3441023)) (node (lf 14966579355) (lf 15906480325) (lf 2056371) (lf 109962706092076)) (node (lf 1044931881915957384) (lf 53332287332425) (lf 3162383) (lf 1884367))) (node (node (lf 647215) (lf 4228309015) (lf 141302345474265) (lf 3473751)) (node (lf 119307817394327) (lf 55531042086981) (lf 7315742821) (lf 16912449543)) (node (lf 10805813401) (lf 6510223437) (lf 1007723) (lf 125356405981236)) (node (lf 1417261) (lf 1117015867454455960) (lf 3440925) (lf 138553766936676))) (node (node (lf 11879456909) (lf 94905178124558541550665770) (lf 59930162274341) (lf 3375461)) (node (lf 10404369013426501156891) (lf 44535120437257) (lf 139104127590573) (lf 138548666662936)) (node (lf 55528894308389) (lf 679955) (lf 1153060609606910172) (lf 109963645616186)) (node (lf 7449600047) (lf 51133398294557) (lf 3457325) (lf 7449600047)))) (node (node (node (lf 581639) (lf 11879702697) (lf 123709890863261) (lf 3211591)) (node (lf 10537345173) (lf 1564735) (lf 1071983720075411622) (lf 3187075)) (node (lf 1302559) (lf 1925327) (lf 1657385143260282928) (lf 109962437656616)) (node (lf 126455515512999) (lf 6375923735) (lf 3252619) (lf 123158724870216))) (node (node (lf 900812294652559497) (lf 33538661834773) (lf 6510338079) (lf 3244369)) (node (lf 100615985504407) (lf 12752126112) (lf 1049465172316979368) (lf 10200743943)) (node (lf 53328528793629) (lf 15906480269) (lf 137454121795762) (lf 125355869110316)) (node (lf 58827026571307) (lf 123709622493385) (lf 3293455) (lf 16913129596))) (node (node (lf 1695889) (lf 105015642742935) (lf 9445746397716005126304) (lf 3490139)) (node (lf 972865490711134356) (lf 125908377215173) (lf 7315693645) (lf 98966247473176)) (node (lf 10805780625) (lf 6510223377) (lf 16980599003) (lf 102266795671606)) (node (lf 90673421184014633310388236) (lf 6107586587) (lf 3309863) (lf 90673421184014633310388236))) (node (node (lf 11879587985) (lf 855786745484361882) (lf 13134568224772871192612) (lf 3506533)) (node (lf 120409073901723) (lf 99135754527527676485861384) (lf 1067481769849749676) (lf 100066027552796)) (node (lf 125905692598437) (lf 46734814781461) (lf 140754468831452) (lf 123157785346106)) (node (lf 16040468655) (lf 53332555767837) (lf 3424565) (lf 16040468655))))))
set_option maxRecDepth 524288 in
private def p2375948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22f2235c23b04c50ad6257848a832708ec15a40bd803602f200ec01d03250d86166846a85b70b1c16d42d9858e0b62176c01f05d90d2e1a18360850b0d2c142463186a218c21b4c34b06d10d9e1a583668a1308040d1444586a214221a7c34f0889043e08788aa92bb240c2b6489b86de02e41d1436b86d601622e4c00111361722460c4751181166e2cd800092b700bc0d846118c2e1842306c6b30c192566296847a8b631acc2d84957800211ac2d186150ce9174e2b182808b3b03d4000859d0ba5255613e81e68b4b0c542d285f092a70cec19e81ea92a323fc2b6494f8bfe037a4a6c03d01c9252e29c853509a5252611d8563039e0a024a3c6db02ee1bc24a2c299051a1c024a1c443088220b21bfc37f07050bd622582f50741176e02c814b0b6e1a7c2ed494180ba016c15b4685869e0d2c23045bd8a9e15b21b5c6850b790a16198836a84ff0a1429b827e927f05dc39f493d88761dfa49dc16305890dfe295837f08f9122e0bf846d091524e61a8834d093921ce1318261017e21ca49bc2b104c124d60ab8161085924ce05983a292630acc1588064925f05e40b98728925b089c42b492b806e020a218c31b086124a61b783a4924f0d64291443388da125a216c433063210b2492c03b036d248e117828d048d10de1ba8437074124862a7858882ab012c0aa811c8b2f1a7c2cb80008c371a6c30d491f8876112a48ec03d036d1936326866f0d5a153c2b4491b85f20e84328862690a7113432ac8530ca9246611082c0922f109c1eb839c922b1554202856c8c7318e418a4913920a22242b649118ac622b2433c28d10cd243e127890d8a7a0e62485c5290a5a15c4484c67d08f5241e1b783ad05aa0e1c42e8478920b0ff41c249038a4e0e12480c57111ff22241c248fd8ad623ee40f852291f312e424648f7844a087403248f58cfa11e2432c14508a519f6432867c91c30ef447045cd89ba15aa2d6c5ad0b9916e62dc805891e702a412648f1815e093209bc137020523be258854291db0f442a3463d80b218f434f85b691d7066413048e98b1e1512473c333066215fa472c08d0709238e059829f04c523861ac845291bf0bac24d46358c6a0c52410c8211199237627d88c8918b15742998497118a126a46dc4bd11b30f442a448d785aa128c24048d5813a234e1ff88cc91a311f42958386919b0edc46648cf85aa2142466c2d50715232e1e785469193163c2bf48c782ae0472462c2070a11230e25784889183026c1c348bf84f2078414f820b057d22f60ab857f11770cfc08e42e585ca123a2ffc133020516a6171848c8b4f17fc30085a70b521aa433e88b98ae2149423d48b7830a06d4004848c916b12a41ac82fc90f71554150887b0ad522ce250848102f205dc3a084b30e2922c623d85250ad522be140827f0aca04cc08048a588262292328c6b30ca122b611d82ab050522ae1f28100915312e4453c185036922961bc839a914711b416f84ad091922860c282e90919227e05f8064900f201c306489d814e0e62318c07f03fe01922ccc5990c620c5244dc6a10b3522661af8522912f0bc425a82ee912b153c2b54893845e0a3412387fb0ad522461b783a2911f156c13b488d8a521622445c75b02ee1f52444c6a90c931a7432442b583960ad2443c2df090d18ce3198314856b0ad41404885878a1522441c237049922062b085948b4b169431c485f855a217a43fc43b0b111ac62ad85af887616bc358858890fb12f441f487b8b122064351487987fa114a43bc2ab04c521d625e854890e706540324805900a091a438c46d090d21be27b848890db06640da486b8306092a434c54f09d615aa433c5550ad921660f088590ad5219634786aa90c708840bd81b890c3158414147f18fe211f242fc2af00c9217633e868f0c95216e0ca82b104cd20f61e8883c8bb316b42ec48598d5617de34785f690af087c03248558a46120434486798d4e19e2429c5a70cd121461b78386909f12cc3d1484d8532102c2b845d18d4217422f9c6a70be5212642485fe909712d425e87d890931a742fa482188a6191e4108646908f13dc2bc45eb8d4217aa422c17f0e61210e0bd873e908308e4125483f87a2152a1e6c3d1079a1f3a41ec58f0a9520ee1e883c70f8d19ee34e867a9073060c12948378eba163c3ad48358956150a419c58510632064332482f85421622416c059062a16e4350863290570984132813901810e3e29c838f091920a6213857a904f12ac2a2466d8cde19b2412c3c90a91208e22686a58d4a20863538666903f1fdc344481d90321a1a40dc4a10a91206635986b0902f02c41294815846e098a409c5af0ca20e8a408c43b0899203e1d1880d8d6e202e34e8654901313542bc46058b5a181234ac5310ada1a54403c6b30d4520162d586029007102c2b645b18d2a14c2015c059005616dc34f85b084a302bc128480187da15a22e0c0590b4a17023ffc40508991ff60a9816300c91fee3f486a88b5716ac32647f986de0e120eac1d503d51fde35386a48feb0f242a346078d66181a3f9c00100b2166c35085b88b3f00042cec59f0b391fc630087ef8d1e19f23f6c6a70c8d1fae00083150b3a1a6c31a4431864210c23f4c5a70bfd1f9e2aa856a8fcb09f40f547e38eee1e043be82d507051f8605c83b307491f7e1f984370899) (q (ReplayFast.packedGroup 6 0xc8a536c46d0935258e3bf83a912c529ae29e839694d3108c1914a6780520bfa2b7c56f103e147a532c75f0aaa1dca531c5310d5123fe04c840b11fe200a530c2d5094e233442e848094bf08040e9447788ee1cbc25987da936705ec420499782f6264243bc23704c111de23b87d709561f6a2f2c23b10ed11de25080c50f7a1e5c36b87db09621e9c1dd802905aa09bc3ae8a5f0bca19fc23b864b0c5a0bfc1368773046e265c46b851703520644415447785aa0eec04c838b070e26cc1fb852b08ed297e04c85ab10a111de23c816d08ed297642e885094b70ffc52cc145077220441ff80990cce1fb45144a57897a0f5244fc93104c2098c0cd889e942f136c50b4a5586ea0ddc3f548538772214c44d4a53931e06241298a518a76004c247481d8b0a207428d4a4f912a293640f851c949718dc2914a49846e291e055824c948b26842758a438fde1aac2b54a418ad6207c28d49af8ca220641d089af0b09268627589a0947f1ab433686a90c921a8c3288a3d8772031a103c49b092e081c0ce4a3b85aa129c51cc4790a560e0a51bc4e5042623f251ac3cb0a9120ce419844a94670ebc1fe85690d461aa435686510c9219b40634a31831a094a517c0ab0e1d28b605586fe90a30ebc4284a1b87720ff450d8568945708dc12749f586860d144fa897f05f928a61d787f8944f0ee41af814910f1031e1fe836f087624141d180c70899288e1fe85690d52192433d8a22944b0ff41ac856905fe18ac3544a23846e2644126816b011a11ec2958904944324c416149ad935a1d3250fc6490cf6120423c816b0a56094c0468386943b0ee44824a1b8d5219241c54a1986e60e1a50bc467134104b6090812d0899285611a84690b8d200e2aa82931005284e31a84690b3d279630b89ff13ca20b2508c0ab04a5283e1508586941b0dc41c14a0b8a0a161a504c0ab0e15138e20384e30ad1281e1a183490a3527f623489fc93c711b425684888da31ec43c886d11059137e32883a489af271c4f184df0c2d11de26f84d708ee18e42d1837301220e1a31ec63d069528163d583229407157c2ae86eb064528062ae855f134527fe15482a70b7127f60b6847a93f7051c22949f98e7a06243e549eb93d608c43b049f787de11324fac343069214824f9c66d08a127c61ab83fb089527be1b883ef08720f824e1c55b025a270a092c123024a16224f6c349068e16124f5c2cb059a16c24f4c55b087e270a4f3c55b05462796283858693c7271c24082d70c2d2786391832293bf1c544eec0ab13b7061c12949d9830e092a4ebc44707a9275639488270e55274e14f858693070f2c4c149d1853e20524e7c2371055273621d8584939712a449349c984de1d6a4e3c4d708ce11ea4e2c50509ae14724e1c2a50b1127064d48770937f093416ec0110495075616e84ad090d013e02781d48b3307840ee8047038a16642d949bd858a0b0c15988f693771ddc4dcc4b10f0526c64d887cc936f0bbc24f49b5893e1eda4d9c3bb11a126c61b78998927f05cc49f49af85d6140c24b46438b46190a4d6c4b10eb126ae42e847a935308dc4c889a7802209324d2c4f509de268e3a88322934305d423d499f8ece0c8a4cec7ed1331266e336869093330ee404c83ff0709265e0b58990932b0a7c4b2499388da12ac2444991846e092a4c7c1890495263624b849b040e11124c5c0950fd526262c2880d0741215610984e106b221524c3c3ef07f618e24c2c46d0c5a18dc291852109aa140c2438497059e0bac17c4983896215224c0c5a10c420bb24bfc62b0d15234625382d511a125f6258849892f7157c2bd49798f76259c3a1497784da1bd24bac439087e20b2108c211008607824b9c7ab12cd25c61b9838492df1d444b3496d8ef6259a4b5c4e111ad25a61ab882c800300042f781c692cf15ec2bf855d0abe13ec19149658ab621fa4b1c93d089922d601483bd116925860de87f292bf084c291493b87561bba45ec55b0b11225e0e0888e9127138429146b385860b140fe86a7856e1a8602d82288d3f04cc061469d8096079a34dc2ab057e23dc05f846a8d33088415f469784fa0ae40f5468f86760cdc1cd468d805e020a341c21d044a19d642f806501f609fa339c5730ad60fe420685510c6919be06180dc8cc714f41cd46618df205dc386465f853e197621d89208cb315544494641869a225a30ac20911790bc61a682f085df0d3417742ed868a0b2417645a38c2a168a309c6150c2517c630a85f08bc318542f045d58c2a175218ac6630629016633180588003198c00046338cc61902311c6630c450d8634d83608c171a6c30546218d36188230bc6a10c65166e350859a8b6b1a842da45b78d3e16da2f4c69f0bd1173e34f85ce8117185c04540718c2e01c22f3c6170bcd17e630b85f88a631a74298462b8d3a18aa2e3c6a70b8d16fe33785be8c7719bc32c462f8cde18ba31bc68f0d1918b6347862c898f1acc26343e18d660f82298c6990a61171e34b8530898f1a0c26343618ce60d822e2c67506c10f8632e83e08b8719841f045bf8cbe0f82196c63b06590c5631b83148117171c04540718b8a01c22ddc5c300e101662df80588b6f16dc02c45a18b760162000c5a10001168e2d18000917b132422242f587620bd2455c225127500ae00c802a91370ebc44d448b8852) (ReplayFast.packedGroup 6 0x1df253bc93d12411e063c086e28fc70a7c09e82be8f03069417980bd05de1e0c52e87e30f02164c2a347818efe1e0c05e82f3034a0bbc52e87e30f020d64172878709ba0ec449e854f15a51f8e3c082e50f0e0ea41e783c90efe1df41b787e294bb12ac2368206937712ac2a4465585aa246a326c7f70ca5120e32a844a817b02f42a289bb09061e045798a770dc619343a48883132202340b58afb0efa0b5452e88d695f71934058874895f3149448344838c9a1d240c6864d09052bde354864914512bce3268af194a61d2253bc0bd0a8e0ea417287870fea0f441e7877d0eee1dfc1b787e314ed2ba610988fa95070ff454149638a062732326c0bd0ef6258c3268af292c7258c39a864d8c9a1df405e854707821dfc1e287770a8a2ba417287870a9e12841ac8a95146e1c6a4b1c13d0c9a1df405e854707821dfc57482e50f0e1dec5648701080a0f044b14ae9817a0b943c3877b128a0a5c39a89bd1593056c0a789311591193605e8ae90c9a1e0457a871b15e20f3c13786e295eb12e42a24af195e21ddc57483a906fa0b943c383d515ea2b6247dc8fb0ae52bd605e82e50f0e1dec4a2829702ae2bce4de873495e319343c080bd096e1512326cae907520b943c384dd15e21ddc1e883cb0dc61dfc55d83fd0c992bc6172878715d20ea405e836f0fc61dfc1e786e304de2a723f1c2d509460bcc26e847306fa0ff43f1864b0c921fbc3548aef88f22bb6292856895d726f4160815b12612ba605e854695cf19ec354889495cb12f44424ae38a0e1414416491386de0ff44894abb86de026c4824823904615b251fc4710889258e17287870a9e258c352856c926f001400881b4899f002400a81b4817b02f43718a3f139e1d24137871b152a2aec2c9877f017a1b8c1728787127a28fc4e7874904de1c6c57186b50fda1aec31d866d018e1df42a483c505de1e0c512849b099e14ec49b844495c70b943c3854f1242273414f850304c21e0c29d84b309312aae25c817f036528fe05e86e3147e1d241378aaa947f0b943c3854f0b261dfc05e86e3046e294c51f8569080a0ff438088f10ef928fe51f8ae10ef91ffe0a287fe94a70b943c384d509ca137439a8a530f012b86058888295572aac38d4a2589661272067c4dd05aa128c50d80cf14492b7e31782fe95bb12e4110817f037200242484adb89ba128c47e4acd8d4a15ca05ec59315760b943c3877f159a0f442a083c90eee1df41fe836f127a153c1ac844b0cca199c3f68783150611b44d74085810a02f256cc36f0efe0ff449e854f0ada1a8c35486ad0ca2192456bc66d05ea0e0a566c5490efe2aec17287870f0612c425587770f020d6426e8acd127a2b4e5698ad58ad21a942254ad387da10141fe87010efa2b460518157073a2b3e00480e4959b0b942a787868cab19541d04abb959a164c55d877e959b0ea44dc854893a7274c4e6877e93a7164c4e982c0901b273440683a6959710142de4ac991ee0b02563c35908a12b1604f81128c8f191c226480f84c2099414f80b3101e162a561c993158300542434abf8b6e16cc0234abd894611b43c04abb87621dda55cc2cf090d2ade3438ab590322732559c3fb05a227c4558c64707052aa62ab8aa8955f0dbc1d04aad8ab22732555c1990f052aa62ac882c954f156443f4aa581420932551c83108a12a862098396953f0b8444e496986be25a24c5c3ef07f6262a54ec71b0f062a6e2598544952f0d6425485209513138428e4a7d8abe104c2bd4a79878a23ba53bca790f0125b64b6873494e31fb41c2448393221d22172ca770efe163c47484a115121b8c54b8a7d14e21cd426a82e50f021e0c25984b10e361ddc109817500520d64136875f0a461a4c2f381a904de06444e7874885cb29c424182e4952f2a24474858f14ee26ec1798a8b87aa151a544ca890f02163c53c4a89952e1c6c53a83d10eee0f243be83a911d2163c53b877f06b22a2432586490fde19a454d8a8b09c21cd44b683ed127a112a54dc16b02ee1d2454cc0a504a52a2653a83c90efa0f443bb82d508e60dbc1d4858f14ee1dfc541838707da0ffc046870109162a242bf4a9791d22a56259878295270c8427f4a21877a0d64410c099028a0ffc410485795222884498814f10ae0b02548c15b151f089c1624a8787fe2a061b78385074229fe3f6865294ef16342a2858d14ee2a1c39a8a7f0f022a043be8a8f07962a443c184b30e3605d4545867f0af616ac1f68a82952329fc3c0858d14ee2a1c2708734951f16342a34a878ef625b420e840f150e15e253bc77b0abe1574191858d083a15fc53b878109aa25b439a853715021df44748547079e0f2c371877705aa1e0c259871b02ea09bc46b87490cfe0934546c5ab011a2142542c85d07052a06540858d07821064542857a9517235c4dd4a8992da15ec2ae84fe950f13cc1914a858ef614d42af855d072a0cdc1914a818b1a2a02541c36f06fa1ddc1d687e295031dec2bc857f0abe157420e832294ff163453b4a698782151a172ca71090a13bc1728a690af529f6538896d09e629a2538c5790afe157453442e58ef6157c2ae8a7105ca0c8a534c77b082629a253dc9850d7129e6413878294ef1dec53b855f0aba29c4191841d0afd29de2bd8579081e29c253ac58f0a8d29ce316866a94e31dec537c4ef09ea))) (q (ReplayFast.packedGroup 6 0x12f42898a350ddd144e289880f0ab600ac11d86f3033220aa407c6f303322b943768447097a152449d843b06de203c2818abc901f203c4c4853b11bd207e26e83fd0a3a145e40f85688a2723fc37086df088e144c2c786f715ca2b64376893b0c8a1a8c1b7851695e304f416245178a9e0ff428b4ad9888e12f457288e90dda24ec58c86f6860f06140dc41ad860e06b424d48ff91fe12f456c88e90ded2b6647f8ad9168e1bba56cc8ff16260dbc1d5850d0c922c14482450d87560ff421d854f0d5219a435b8569089614344e648ff91fe06044c848ff897a2c5447f8b4715e21dac53f8ae50ed123fe58a854f0ace12f447f8181108200ac1508b4715ca2b645088b0c968f12f451a4b0d8e121f040a28b0c91ff2c5425e837d15b228d42a78a7f06de23fc5a2870a91ff2ce447f829b005626cc39e4b4581562c0a58ac4bd167e2b942a28875164e0f2c59288e908762c5444d8841101600ac5a1c6b716830a844b24b3f897a2cf64748772967713745274b178132102c58b4b398132102c4a84b3787da15ea53fc43b01930dbc06480cd019629fc48240c987660ff422686650cce19443f68891019228a255acab50bf92cd657b856c966701b415f4b3195ca00bc3e24b2f8a5e0822017c4bd0a9206640db8307005d2cb625e858f0fb60664595c007036d0826104824696530ee421d8abb14ff29fc4484b278b1e1f22592c58f0fa12c8e3b4826b0ea52c863aa826b0ed52c7e25e8544963b1994328889093330dbc4cc8b1b8c8a194421d889a9633153c5874b178a9e24024cec99d0ca52c563b9826b03021d72589cae50dd92c464ff85b9087e1622587c43b0ca22064448825710fd145e48282430ad9144e54d86f28a1f153c21d8517139a144c2878ad48a2f1ad435d87f70cda15a428b844a961b1f043e48709087610145414b098ea61d543ab84dd14652c1e3b7826b0eb12bfe3fb886884b308c4150825895b30ea456c893b92760ebc1d987c0927724ec3764af187521b8456c83b30ed52a0625e895d807a06e24acc1330181245606f800501c522a64ac82468413180c3f485ab0d5225720dac40b145103660cc84b3153615241d480d90412098429d822b0476126c01582eb05de2a741e88ae5130606d40b5817d0b1e22a448a86d90e161c2437e87130876026c1fe8a80922b2bc448a87310eae1d4c41b86df0ab61384519491585162bf412386030fd216ac35489150f920ffc3fc4afd813a025c3764af18dde1cf43e887cb0eaa025c2708658841312cc2a48abd153606641048a3f09362a7415c81b6957b06642598a2509320bbc29d83d110552ac62028822805f06642598939144a126c29d826504c204e4104802f00c903660cc823704ca12cc2a4882b01b206044364a9d860e0bba383c707064523162bf857d0a82231253bcab1089529be259854894ab1eec5374a53851e09e2509c9030ad1274e1c3852b08f124f61ac844a9213119c5094787844e087c49880650f0302fc133477781ba1d2604682468e372424434464d89aa0fb42bf45cb87e610e422545978b2e186416c451f81ca04bc07042e582ee1202036c15b00d9031e015878480db053c032406b80da01ac22840bd94aa16c2015c02b017a1d7c326826b0e921e0438d80c70e6a08840bd8253000a002c43181b103ce12cc28440c7817a1d7c326826b0e920b943c3829b157a2844380402b85ca1e1c2a7864d0f021c6c015820b04422a7439a859309ca1dfc2b58b0d0d461aa435586ad0ca2206432486370cda031a153c5050a3d00ae529829f057e02f43af864d14a60a7c587866705ca1e1c57882c10b261dfc58686b50d12172c15382a904ae09ac3a487810ef204f43bb877d160e289c43c80d306b200aa3bbc13d0b261dfc58682e50f0e153c3bb893d15fa274a529ca5305ca1e1c2a787810e36088454e873509ca15ac3fb86b50b260b9453b878694a702f43af864d04d61d24172878715fe294c44a4aff817a1d7c17287870c9a09ac3a487810e361a8c35488190c92248457f8b1116121dfa588c44712792c3e17287870a9e1fdc578856a96130f04584877c95e302f43af864d04d62bc255ec7810e360b943c3829703021d22063c777018e1df254ac205058111260a4844915c6147a3bbc7810e36164c3bf82e50f0e153c4e687830a062a54572877705de0d6424b8abd0a452a763c08a9c961b0ecc3264b0b89ba2252584cb0706de1934172878714522874205877f0e02164c0ae82c4960f1e0438d8b05811a2c0e0c0825296031a8c44a4afd8a26114256cc5930a952b4e102819c95071624418844c937302442cd497f8a4625fc17f47818c9a02f4136875e8c9b19343bb89b90dc6193446c87768c9b1b8c3c08a830e3510de2a984370c9a15b2541ca8315f92aae25c854895070bcc05e82e50f0e0ea41e783c90efe1df41fe8ad906de2b4c541838309720b3c5808749052e251439a8157044205fc34c8aab091a081457dc46d03452b4e1e4877d05ca1e1c1e7877f07fa2bec2a786450c92206435486690b0a15a42868ad296030f243be836f05ca1e1c1e7877f07fa0ea45418385011a20e257fc2e50f0e248454a854b0b2624f257eca950a912bee1e7893c95e7055c05180de95a71dfc172878707520f2449e877d07fa112a541c2e50f0e0f3c1e4877f1506) (q (ReplayFast.packedGroup 6 0x5b43ab84dd0a1e101405e86fd0416084c575873082db09bc0b6447584de013c06483bd0a820a9c3ac89bb0eae137428784050dfa0fb406787530a9e1d44254835905e610ec177881d0a0611d429c849f033601b4056839d001e047223ac26f009e150423a87588a1f153c1ac849388762b5223ac54f019212a4137802906b20ef44dd8757019e13743a9847512fe148c1678689072a1fdc40044758a1e0fb4131c39500260e5a0b6c4ab0eb102f613782a7019202f401582ab09520d641de875709ba148c34882c30cda04f421d8ac6817b153c3a884a906b21d64413875709ba05b456d829f04120a4c1618ac90df9013e13780c9095206941ac82a7106e1d743ac88270eae02f429b854d0aba28042b08263009e09840cd847509f60b04161807f045111d61de8a7f0dfa20843a983db88462322027c751053e0ac4159893102da1354270873111ee013a131c7510416084c4d68731056224c427d804e817b09bc41b82a701921d743ac88270eae1d44254802906b20ef406283db0a06141440480bd053e0aac015855b02da084c39889bd0af615e4564833b09e61bf44d1882108261d4a0b6c3590a4616bc34340bd904e1d5c40484a906b20bcc4d6897f05a602f416a8752817b26b441387571012148c34985e70d0e151c362874b0e9e0bbc21d8add0056156c131853b0456127c0c881a908ea05b405e426384c2098c24980b30a7e0db41c683a30aee195c26a8a4a95bb08ec4568ab792b2098a1edc0c906b20ef41ed86870d22194440c866d08762734228852701960e8a53fc4290afd26b610582c087b712a41ac88090a3503261ed884f01922adc1d483c50ea629fc41b89ad0a892ade1ed884f0192237e4d68548819309bc39584b10a9223a41d483c508761cbc0648724909f1c7c137874c87b70a9c062802f0e9a0f6c422c7a7109e23a2224c58f10ad0f6e062802f0a9e0ecc21d82ef07b611244e685030f46066451244498f361ad435d87f70cda22543ff828d0e0a04cc01543db89aa137427287a115ba1cda153c0c516120b4401782a711bd0b463ad826b0ee10a9e1798b09018a2c4c4748afb08921d1c58382a716460bbc168875709ba153c1688757094610ec362874b0e9e0d641de881d0a061414283849708ca14e41ed8479059e2b541f68405073602b437e43db817210ec2a786770cfe194440c866d074621fc225845107b60aa420087f3829220b2168c46d11410a9e362874b0e9e153c1ac83bd019e0ff43ab846d108a15a435186a90d561ab440c86490c6e19b42258453144e10e421f80cd07160e1416782d10a560dcc24689e515c605fc15384c70b0e1cc40f781c30fe5211626a84e5108a264a224cb0708922c240628b1311d22bec1358b150a9e15a41ac83bd0d5a19b448f444984d61d843638765018a2c4c4748afb0a9e0d641de82f3161210041f882ef0876112435186ad103219b44e68451028205245714449887609ac2a783bd08922b1c3328667103219e44e68503092e1194236876d0946137423d82411129112621d83f108021d8436387650a9e05040a4844915c62ada224c449162b137458a876c88931d943b084010d8e05241f8814115c604f42a78359103a225422484a3052e082c3b68733057e11b456e8615092d2c5626a84e5132605fc3994b13961212cc5834b0d85820b0c10f806c96132c243a3826d0e2d2c26135826f0e31033e1de854f019d2bfe394875704d21db257dc8ff0eb92b9626e856895b3001449b8013037212340fd8afa959b0ffc2294aa3954621fa55ecaff0d690d6e1ad8450946b0054331499d85a61faa47fc8ff0ded24462a7858491ff09ac3b948df8ec609ac3a648c186de102c04c890086670ef41ac8332914f15c435486490cf628e233ac29702f2091a289c4a305aa192433d89d3048a235a0cac8a105d206542378425082a0c8a199c145080a2b3422942b982d6093a0d9cb2b036506b60be81b8832b22840568539073500be0ca88ff097a00bc2a788e90eb90656017854f0a2612f413581ad15ca0ae40ca84bd168e0c2e47487d0857323a43e441ad805e153c59f41958a2600bc2a7855b0056149c25e823b075e0aac47482630f7e02cc099843b11222674389402f8a2623fc0178195035a09ac5728b23097a203c59e41ad8a2623fc01781ad15ca1d4a0d6c80f106e2a6c3ac41ab965e25420cacb1f005e144c47f81950cea06ac25e8035037206dc0b5817d03322cb41048759077208bc0d641ab897a23a411082b9035608243ae82890e89082614682910e6106ae1dc8ae5097a00d4407875d0e8a08bc04d836f114e09840cc81ab04120bc417184910616123426583330a01229e21d853b114e091c2fe89af0fb5229e29d816b02f216a43eb480f877229fa33ac4bd11d22b943a987c9051a152459882210e76139444a86a3103227342818abd0f890656015823b0556098c4ac8261032a09fc48881d304420afc09780c084131f143ed844716120a3404d8912835b026c1fe8208805f19d428988ff097a28d425e87550f5e1f3406c813311d200ac3e8854915ca1f041b783a9033212f440787cb08da00bc0d688a6901f08bc146809b09ba225432c86a30d5216c432488c08ceb144c47f84bd146a2c82099c23b0556098c13081951666088411380650cea04cc48881d28a27) (ReplayFast.packedGroup 6 0x106c213876b0ee629941488a3706b225a43b14a2d945a291a525c2ad04fd28b608289f3047209240c3800d030228b43b5815d023a044c208810300c2016c09a8229057d28b63b8810513e6061c39982390ebe28b42c7877305220bd2516c545020a27cc0c08719030e0634399876d14261d8c258876e94270b5442a49f3945a094a4f7c43b15052796174866293930ff41c549b789d605d442c41f78b1207dc2c249ad89d60b54453499d8fda1fdc5094995852e0bd24c0c29709d605e42aa89230ff615c24bfc1cb03cd25d62b280fd0505174e26685d292e7105c2bd4969878a1dc24a8c40b06de0eb44a8495b8b2629a24a1c03701b921560ba885485eb0ff42a7856d0d4620644e683ab0ca20dbc21d83a10d5219241c186ad0cda0bd443f81f7112204ac1a4801b089a112c0378980926727b44f248558952215248fc2c71339245e1d58b0e92270d245714881868625a2434c3b71565208e1a3894290430d1c4ba480d8756244a2cbc2c70b2d088e1dc8aba834f088c0d347858ab227ba0eac46d03a919c64e4872c88c31eec19143e388c20f8c1a745fb8b6219da2d7c0a50302093a23ac67708f90da616f8398854f13cc2bc426180b600dc10cc0c301c505261978368819b13cc2bf403f855a074c143403b807e032415389c90e5a03343ea843b007605220b6c09b10a1052617787d9009f066402740d189ee07b2066c43b02da03341de84a30d7618bc1ac866d158e034417f82d50f8e0b3c0a2871105e61eec22380c510ae16540568916819b08640b68447018a03343a181490f0a2654062844702921e143ec819904c214ec23a44b585aa0e1a23ac55b0fb20bcc2c28503136d052611082ab058222040a440cd82da1f640cc80cd0f0a0e46155823b04c10336270817909460d641de84470ab60a241c88ac7019a0a7c2c44391851208bc270817909460bcc06286710cce19a430286790fee144c123848110d21f1c0468097059e1f7448b8710819b08bc09e80cd048e180431b82bf0416148a10cc16d04321d0c0bc87d90332099c13285e5053e08ac3c2855b051216241de86bd0d7618143368247019a2b1a10cc2210f761f640cc82671262069e0be895a82db1e9421d803b80761f620a4c959115900ee3dd8199096a0ecc0a489310076089c0db414984ce0984059853b0476126c24c878505d6140c2ad880c819300fc3ad404f895e29b201fc2a7088e031406482f3009e11d40b6803f0e5612ac2d789ba819f0aac16140cb8aba01e62778578807f1ca4062872306b20ef417980cf01960fb40a0872f0b1e109c2a386f90fe60e4c1c88145012e00ac229822f051619c430285d9048e04340b5892f00821c5400b89bd00f200fa0a0c359077a153c26e849281970d641de81410196247a0a0c72909460d641de86650cce19ac32888190cf21fdc31b843b02821cbc26e889504820a3423d802b0a5624cc2f24141818a163c3f9802b12ca0a7c0a089ad0a45050626a88c881971ca4067872b09461c8c38e86c30e420d641de82f3043218ac40582ef034e10ec35c84510c6e05040688149019617ec17f83a30e5e0b3c169836d06ea0e5457188c509aa146a2fdc54f09ba10041f88ae3103908661ac83bd0d6e069e38e86c30e42031421d8451027a05040a481a70e5e163c3f9802b132a0b0a0d3c40107e22b8c48840cf818a0bcc2238725019e1cbc2c78a8a832b25cc39d416d81920bcc15380c502da0bbc0d3416d82da11d402780c9054e0d641de80c5032a12e43c986d30f6a1edc3e9843b104608643a081790bf61f6c22487f30e1e00ac0a28097052a08bc22882470c0a19c22fdc359077a153c56a829710d2207420083f115b61ab410a866d15c60504563421988761edc3da879306b20ef40eb897f0fb6153c56a8821103a10041f8870f0a0a141c30b81330bf600ac1468adb112a0864356814913e525fe21d87b7018a11242c787f30e1e24640158145053e156c55148238f6e135426e84e10fb61d042c78919137a23242bc829f027a0fb42a68a828fe70aac2b08adc832b0bcc06284470a920f544748359077a1e4c36987b50f6e1f6c21d854f10421c3c099819500561f4c14684dd103a2b5444a85050a0e10041f886a30d5a206433689e90fe62b1a410c145080a0a64411450b80c2030442d416d809e032417982a7018a1284251850b0e521f4c0cc82ef02d9142e25085490192013c1798447018a142c2d7872a900311b424b898d09922b0a2d7c46d07aa0bbc24b898d09920ba4243450b8192128417982a70a16066423682ef0935142e06482f3018a12842a48447077a0f541ac87b711d210ec3ed850b080a0654387450b8a9e2b54285883288eb013c06482a7018a1c5c17982ef0eb2069e259819902db126c29d882a809f03241de802904de12a402788e90eba153c0b6847504261cc41ac82f305de1d640d3846d0d76263431784f115720bfa23ac16d04de013c474875d0a9e03242548359077a0bcc17781a714f61d620d3c9cd0eb2140c219416d809e09bc474875d0a9e1b143a5874f019212a40148359077a0bcc3ab80cf09ba1d4c28783ed080a10041f882ef0dfa10ec3ac881d0a06125c232853902da25fc16780ad073505b625483bd042e069c571847b028219fc05ec66d158d013e137875101920ef4153804f08ea)))) (q (q (ReplayFast.packedGroup 6 0x25425a9c2f50e492b5e1b786b50d761fb431d8ad6900312ac4004b518de2284c36e4b4f804203725a6c01309192d2e026811c967f16443df4b3d8332099a44ec2e911391e1e0cc878689cf139c02281e0836f06643c381b696670a643884b2b82be054406b80650336099a586c2e91593062c2474aa582be05440324a9189f6280a52fc0e5149b00241cc49fb92b61c42437c17f10dd13c627c84f108c124b637c892d0e2926f61d583b10f3926d601680e4807300e40324983949a15aa39cc1990e71190624f86410931259e279846092b7105c2148460836706640d94303872e0c0c1cd493f88460c8a170c2e107391c8e1fe8722902b20543df49398f82108438449318af613cc20b8a04925b105c27989e091970b3c46548f788da05fc24648cb87da0e72462c92f127e1c5245ec4d509ca264c0bf873c80bf017c548489f80be24b2440c05f16651e1e02f878690e7017c586444980be1122099c05f0265217e02f88c490af017c42b481580be2b22036c05f00d91ff602f889e8f7f017c4de432380be0c8a3ddc05f12cd1ede02f88f68d07017c341469b80be1a6a3d9c05f12611ebe02f88728f57017c3fe479b80be217a032c05f00c91e2e089811d07ca040a39cc4af0e711dee209842308c11d9e3f784788ea30e44063473988da22da391c88914391bae1dc83bb0f3d1b2e25984ab0e511a163958aab0fa5189625984b10e3d02f609e80bc8b7b15742af84608a1f129423d44338f8e1c4421387dc80bf017c3dd4351846e21aa031c4b31049017e03187bf0b1e017c54d87b6869b163c2bc434186be27ea18fc5a30c490c760ab86988553060454c40638f761edc02f84b31536164c3d7831d0ece153c2a484330f661374031856907fa1eac1e48b2f0dd609ac3a8406380be12cc1a8834d092e2a6c2c987af08760c743b3854f0a920ea429d853308ca28943c586cb00c60c7c35186ad103219b449089cd03ee0a7c15482a10a0a1dec1a082810ea2074c11682210b620afc1ba813d110211421a0c05f063e26cc52f828080bf017c391431d80be1c8c0cc84b31271017e02f87ba862f02ac028811a85f713942b5403f807e0a0a090c157057d017e17d875100be09bc375405f80be0c5c1d4854107a20f241e7879b0f561ebc1b782fb0ea20d64254878b0d960d341a0835108761edc4348433092e1ecc232853302ee0b5423e8a770cee19fc1f683ef063a1944317866d16320e8c17f84510a0e1414090806b10590c7626a84dd0afa1efa18bc05f062e163c3df4317862e0bec3a8805f063a0a5c39c859302ae1ebc34287b309ba027c02880e5023a00cc1f6879b0762143a18ec2fb0ea20c5c02f85930f5e0bd43d58af30a9202cc34287b302ee128421d84dd112a1edc35186a90962194433d879b08f60ec429583a2862f0bec3a8805f063a0c7c18b8707102a1efc14c85930f5e10bc202854f0b7a1abc35486050cf609bc37587b708661ecc0bb88bd05ea1294545808d0f560b3c1e4839c917b137440687ab07921524250883f9216091a40ac58f00bd1a1621987b685f70bec4d4876685f706941a6806306a209543db82fb0e72276429d8b3e85f7069412a87b7165612c43cd84330f660bec02f85930f5e163c3df831d063e0c5c14d829114261c1c06387ab073f08e447842fb84aa06941a6806306a20e7c29d82fa873f095402f858f0f7e153c2c987af034a1edc2198b2b09622a8c3cd8359146e276439c42fb833a26d202fc6850ea220fc3d788cb0dd609b43b389830f3600a425487b708661ecc02f813d05f5017e0d2806300be0b145a3822885f7256c3d582d5076a0c7418f831702ba1c1c04c88510c8a193c32588190b5a18b406982fb01660e7c40a85e5053e22f43bd48cb907e232c3d74983907e1ebc4c187b6907f2a943b3826d0dd620fc59e87f50f552cf63428b3d0ea12d2616a84dd070622264448568967b0dbc1ac83b1063a0c7c18b843b0f6e10cc3d98a1305aa1ce453b83ff0e0e061c0508252954b15145528b3d0f352a9621d86850ea2151425085470f6e10cc3d98aa506b20bcc1d48447063a0c7c18b86eb07aa2d1c59687390e0e084c27081450a46266c5634aa58f6e10cc3d983590876151c1d48237063a0c7c18b87f50f560dbc16a8a7707fe2a943834b47830e2642342c31d063e0c5c13786eb0d0a1fd43d787ab11da10ec1d5836f0f3612a41ac87b708661ecc16a8a7707da0ffc1fe87070f7e055c46482c509aa082c29185130d152cfe0ce849e907f1e6c59e883e95e3082c5784b3d89621eda219c4ab08651a161e78684966308e45524b2f81622c0a596c0af11051f8e21d887f0fc61132342c1610d092cae031819d1271214e21d885288670d341a8843295232a4442f8b0c963f22141774b1991ae128c33d868b06b2146a58ac7d302ee1d62589c6010fd21fbc35488b0961f1cb4583cae30eb52bee134876295d709a43b941ff83fe11122e4c09b0de9021604a85c901092b8e134877095bb09bc37a4ac38faa13743ee4abb84d21b82064c0c90dbd2ae655184a30e512ace39584a50fa52a8e25284a90f412a2e26e848094f70f441774a6d8af20cec2bd4a4784720932516c09112e127ce10b820f104125a60828a2d0ed202bc4f9824d0a7a08e43af8187031a00540c087330eda198c1cc8719094a) (q (ReplayFast.packedGroup 6 0x16d2079c2c301e602c4129824d031a005429e87d307360e641f684570f9a1f642c783c9078a1f6c37981410f4503ce15f89a901e61f4c2df872b10d6087c29d81a3116e2fd625c87d8903f1f4c0c68bf48b7f26a43b78b850b6b09b437940f38f8a0b0c15f8c030fb603cc3ec820b13521dbc2c987cd03be1cac1108bf883bf1374205854f0ad21aac31b86a90cf61a8c40c86ad0f6a1e4c36984a513fa207c4e285230a0e0d7c1ab8b111042166c30b80ed0b7d03ce23987c505860afc1058c030fb626a43b787b50f261b4c38787d90b262fd43e684dd02d6061c1fe854f0e8215a435186af0d521aac35688190bf219ec31b8b450e562acc50b89fd1516207c29182d70a0e0d7c58888210b6a17ac2cd86170b7e011c07981c903bd302629b89be980f0a4c4064c0584da1caa601c58f0fb1300602e806102ca164c3ec4bff85621eaa5fec2c505860acc44f4bfb8f9a26c40a283ff17d319245f44bf98ff21d025fbc29115792236152888c97eb28bc1294bc9945e276a403c279100e15aa2b2c05117910a8e15181188ac715942b1832297e7028c08e4be18fee19e40ba8be096f313745bc48c387460e8405a831e917319e43fb88b887cf11b4461413787ce04da424c1730426091c42481e097e310142a84bef858a0b040af879a92c3156c13c888f01d203ac4b04abd957a19725b7c63f0731297e32e829916de1ad243ac0a302ae297a30ec3c910e917c616c81c90be21872195c4ed03c20cac2404829905215fc29a855f0aba1a3c1914a0f8ab6283a5f6c0ad05d20e725f5c40b0ad21ab404c85ab07152fa633488108fe31fc41234be782622aba47ac8f50ad118fe00480e0841f085c107882c8aa3139414d857289b3154426c85688c37186c31f4be5927e15ea525c2a504f204a42c445d38f36174a341c2050361161e0e7868303d50a8e03681cb149507d6151827703ea161a554c2470cf614b42874a9386322a4a2c2c85d119d07be2c2858b03de2aa25f1c58f0e852f8627588b097bf06344514bdd86f2040a5c5c35506ba25fa498cb8b126215e25edc19911d614ec24d4bd989ba1f0a4b3c4fb12cd2f5e26e833297ab2bb423d4bd38ad214942874929921218d405a862105da24a20dac09903692f461378726979f05e446b4b9187f62e423afc22d045e1d7a5e6c3710709042e1ff810a89e313c43a149ed968a1c9a2dfc55307ea16fa44bc9ed0a9e1ef211ac235112d0a1e2b1828695832b042444a0d87ea2832408c3b3102112460c68490962f0dbc58b481390261992446c55b01d210fc4468a528a8712cc2a14287899a0a1a5c9cb930dfd2f2e135875a8e3705e438d495592aa044a1dac3b507661e7a5e4c0ad02392f1e2288a7305f91c6e275871a85c3029c1704bc5801e04525e1c0a7136927ae13e80110d391dd63ba855b13d52dde1ef825293a713741dd8b49080e274a2dfc3710b7d2dc63968b770de921be257886e80470d0c01146238756188a4c5c3ab131525fe4bf8b7088fb129c23e4ad787622b5a21bc3f1086d008e00c802292130b344844a8787562a1a5adc13916b52b660c28ad8925b0cec4964a9f878e2a7a47bc4af11ed250e0af8942978315841a64ab985e62ae2437c46d10dd00de01b81b0977f101c2748568849f12e40c18937049e22da5dec26b0ec5274e1dd82d50946274c23c80911211233e1d688ce977315845dc4bbb883a13ec2bf499f89f6267a5dcc48510812ede2bf84fb1401137e2fe836f075e137a5dac36f068a0d241a3898882cf059c00e4bb3858e0b3423c463d90462482011c023005218f25aac09d16a9290e2518a429763001c0724baf875a144a5d6c3cf13752eae3f7896a94870b5426e8a4315152ea6205871087bf0604396437383021be207cc3df06e603e259ac09916692b963fb8ae4974f20c45634ba581561c4a5d1c0ab0e212df65be838a974306ec0ee496d8af615844b64791859a0b1c23f879086ff129c1bf4b9f847a00ea5cec5610af52e6e3928a9b0f892e661b985b0972f1cbc54d87da972b1c9c54d87cc972703643874b9185ae0e2a229c3fb06ae114a5c7c587087e244a5c6c429082e0c8a5c5c429171313ec2be4b87887601aa5c2c0a51461243e0c6890e849f14ec1274aa186f22a825c1c19104b12e06031870e96ff0fb45b94b7d811a094a5bdc6490cd22dca5bcc4a308f12dde154875a9433025450c497f86920d1c2c540e18a3e030c070421b843625fa5bac4dd094a15a433e82e496e710ec1d8893c866f0cdc27f449185c612425b8c9131552161a4b8c09512e12dbe3fb8aca96db02944ed447d876e11f246cc4b111b12dae1778a5c96d3291c063493f882624fa5b3c239131d0c7e18f82ec950b15e42bd84d507da2a141724485890a15e23b3c64b0a4a1d9a5b2c73f05aa1cda5b1c01507312d861d587c690db12bc0c2886c88df11bc2694b5f927a0424563437b87d20dea0a6c0fb029927de21c89f6950f02745434b5d8e220f24384420187a21f620cfc201033d05360a68112803f006c00f83a6955f1e2c09a81128ff30a6c17a462387fe02743fc435b828e0d6a2efc6230bbd262e21d8aae919b006c00f892888fb0b5433c87ed02ee11f41bf88d108ce11a44c5437f85aa19e43f6837f11992d6e098800701b92d662b0857896af19f42404b558a9e) (ReplayFast.packedGroup 6 0x1f641e4803714ea1f6a01bc0710eb201e43b7854f0ace0d64134872b00d60fb41d8843b16e62b5433284d509ba139440c87d30e82068c0bf80370f0501e63ec806b07da072c1d483c907a21f143d181330fb6163c5bd836f00d60fb403887590706188c16a870f00f21f4a099c06b03960f443d183ed0266067e3338b72826701ac0e583c9088e159c21687c506de01c41d483ed0eb21fb43fb838510ce090c3c1856d04760e4415581330a9a067c14041cb84aa031403887590f6a1e4c53a87db05e21cac34284dd0a9212f42da81cb04e2199c387860b0fee0a6433941cb85e21cac2a484bd0f4629d4342881b067a0ec43ed81cb10ea199429e836d0b490cf61ac87db09ba01ac1f6844700e21d643e2842d076e144c354868b10ce148c3c1820b04310bc640d80710eb2111c53a87db05e20bcc03583ed0da6151c2a484b70fa62c542a78b7509ba15a416786af0d52181433d850f13fa14b419e870f085a0a641be8247011a024c1cc859706f20c94217433d8806028c40f42f18f460d640388759034a01ac1f685850e820d6c3c182f110cd0c76356866d16e501e620b842900f1064e2b0869b03262a92178c7a30d5a19b45bf806a839701ac1f6861d05e100de110806b088e07b418e81e9067a10bc0e5856307ca2a9445686990a1200dc3cd431d8442055c18e809f00a225522dac06b07da0bc2183c2ab04760a020f7c35f042e148a0aac6ad0cfe2f4a087c66711c101ae12787d9021e1f1403583c9072e0db429e81ef0fea163c3ed8155060e16943518acb16161c3c5f687d28b4b10ec32888190746238c32e430780d61f6408787c5079218fc1ce410f80e21d643ec83070fb6163c035810f0e1e188c324866907fe151c1e882f0821f122c087857a8807055c2da435b87221794155823b0d36067c0ab88ae860f01ac17a815580e21d6414c828d052e1c3c3c1874102ae055408b879b01f61edc15f41ef83de0ecc37983b10f460ea417041ef87561f1209fc3590b962dcc21d840308a20d6c09f891303de148206bcaa501ae216a035c06b0fb10a1648981ef0a3901ae035824e84470b1416182250f3501ae18387c50fbe01ac111857b0afe043c474854709ea0a12035c62d0b4a01aa316c3070f8a0bd4035c7db044621f43d183070f8a23a425c87d305aa0edc2508359011a233c325862d05fe192433486451032194406287c5076e1ed4369843b16e60bec4488ac700d60ffc3c189c313ce176a111c3070f8a19bc111481f8cde1f123efc7db0f57169417a466f8b1e1f6c33785a580e21d6414c85a48cdf163c3ed808d0a9e20322d2c09f0e1d161614b84e515d1088e03883070f8a1d64379858f0fb614343248222897f163c3fa4307814e093a17dc5610b1e15ea178cb730f45093e379807100750866155812083b700c418341d9845e09ea0e3c4e512bd068e2ad882e83430a4417d4079821e01e41914071834601c43e989a90ede06840c18c04834301c43e98253049614ec009848d17ea01c43e981a31352068412787d881e7094c125853b169901c60d180f3053e1ed43c986d308e61f640e3874104320bc43e684e10a8a29a42a384a10f8a0ea41e587a3097e0b545a28a1f0e1e183c04c88cf120e193c325852d08d21fbc4b5816b10821e0c147888f12c207640ed8143004a0d7403844e98b0a25aa178c1a313521dbc602844704321f640d180c5165e151452b8546843303cc0e387410fb2163c3ed85930f9a26a43b7829f034608643878b451809086614d8abc838f1f640d180f3053e1e4c3698bc903be1f1404c83af04321f6c2a7840b038e164c26e87cd133a286c0a286670d6a0b5c5418a270fbe2e3a0e3c1df0f8a2f2410c87db081603cc2a781d703460a7c4d4876f0f6a1e4c17888ab01720dbc0da879b0c8a19243c186070c1a194435482310526096444d85b104ee15c4220846908ce07cc0e384e90b4908663ec81a303be1f145e4858f04320bc63e689a90ede2c6c4d842199776043c2bd8579081e13cc191410f8abe1574191403f8472291c157810f050e00fa100c1430219077e0c3881683471bcc0d180f313521dbc5b6874105521cac3ec82190f9a0bc415d858f0402084c3ed87c51426077c3d1870f07a202842dac03301c90bc637982a90fb2068c23985470a8a0a161e884be843305842c983cf058a07f4114805b00f60862100c9a90152094c0038b5b0cdd068e5c287d281e708043e980f3170a1bca079c7d904021f4c4d4876f01e61f342c98af5180903ce100881f03461f141ff80f3027a26a4429876e849f26a43b7824f180908060d187c501e6080414286f305e20af444f887302a616d2178c2850de6068c3e280f305e201b43d585b597f61c3a184c54f180d0bc616082f104a60a140798c01020a28ba178c18104010a16154820184021d041428b6d0de50a1639589a904da1dba100c72b13521dbc2da81a30f8a03cc0b087cd0756068c3e2836f05e203cc39581570e1e05843e6820107fe057c0ba847318122acc270886b011a001453083850f46192c32487ef0d5212045f882cf0fb60c2460182850af521ae4d48253000e0382100c3ff10d608043d1486b82ea0b541d4836f0b7f0e0c5d5864a834726a43b78b2f0e56068c129824d0a7a00541cc826d0de60f243ec41a3965e1cac4d4876f0152))) (q (ReplayFast.packedGroup 6 0x1f2c122c56d14f61ce20b6c17906160a5c03187c1061618fc1e8854f14861e7a041c30b0e161e6c0ad82ab055a159c025816d048a044c13e87e507ca1a744a98615000e05f41918083033a132c1b3866f0b29091638582ab0ed6282404f8755041f09ac377420788da14fa0b6c70b0f36012c0ad811d13d60a8a093c0bf122903de14687e681a72be445340b58b4e091a011c0230dde2a640b580230dde0c2c052818d030e09343e5873d047200ac2aa829100461bbc04587c10616290c01b879e811702a41e4824d04a614f45b1402380461f2c25580f3040e1f04045830b0046153c40089f88117008c3e5818d0fbd008e185854f0616081c3e084dd0de6129406286cf0f1e1eb440f87df02d624ec1b7824505ae05b432d86530cae202c31d85ad0cf218dc35b815513fa143c4e383f5070214b43f580b50116008c22181271241008e3d6878f0c721754367820f01ee147429189e71226008c03780d282db081c3e0830b09ba207c3ef816b02da031449d824505ae0dbc37984a50d9e1e3c3d684790cf627f428788c3088220ba23cc2070f820c2c26e881f0e161f7c0b5816d018a24ec12282d706de1b3c3c787ad0d5215a41fa882f141211e2417c4671251091610387c106de0c2c26e86f3094a1b3c3d68a1f15161aa433f8569177e16ac1fa8851048a0244484481f840e1f043e8830a8de7081c3e0830b0e4e2d14385854f0de61f2c40dc4dd0fa11bce18582070f821c9c2a7863f07522d1438581830de61eac1678bea900313943e847fd8fde2de23e8c40b111206d22dfc40b1359081e103863f0e4e16fc11b8800840f081c2dfc0b10499122e10984dd17c2260c52285e30a0611942df81a8840f0f14177853b046e1dac103824f1069081e5978206871f06341c7430b8f9e1f4424587550b1e20bc1f6830b0552206c39387cb11da151c3fa879f07521f0416a836f0706192c3f7881f07ab05d44b5430b8f9e1f442c785470f9e0f541f1830b0f9d0f5637783d5105e122c3aa839311061ff43b5883584da1c9a417c7d109161d543e7858f104f30242bd481f903e1cf240dc48b0eaa206c518481f93b6206e24580a50ea91ff62458b030ea9122e24587ce84c724fc13147af846a1ed22fdc7b30f5d16fe0c8805e89171f442c785fb0fa21f04201847f0f9616fc476879f0af6157c2ae83230f761cf40bc84e9011a0274245870a8b7f16fc476879e8b7f1f2c1f685bf0e7a1f34015822f06de0bcc16a83ad0706193c302806b0e4e2a8c0bb8a850abe157419184290e160274375c28b048d16fe1b7817911da1e7c16a83ad0b7d17ee59287f508ff1bbc1378b94870f1bbc137802f0e4d091626e8383070e102c046870b08f21d542fd824508fd17ee33b867b0b621aa411f85cc88f3094c126816b13da08ac2fd850e84832864484416d85aa128c26e86cf0f1e1eb42a782f30dd605b423c82410a561aa45a4864907ea274a0b6c2f30dd6153c26e82d517d619fc2d587fd02da1d523fec2d50e1627b43fe8883100309b43b547fd951a19fa120c4dd0ad2102c2e688d702d609043aa87df9412094a3edc8e114e622d23ecc29915951f4e16181fb025e01fc03247cd84462fbc0a887b6844f089c49547c5954a24ac3cd86988f6b0a3c4b047ab88da12ac2464125887e0494226462d8a82182a297c40b013a0a6429782470c061fa42d586a9120615c2297c5290a5e240219ec3fd09460b5426e833d0a4e14ac47a45858b0a18b424d403791b200da1f3c3e7006d1e8e5ef80368f272f6c01b45438a8600da3c3c8ef006d1e0e4758036809f013c01b476f90de00da3b3cbad006d1d6643680368e832dac01b4739900200da395c787006d1c3e39c80368de722f401b41b3836600da369cb3d006d1b2e59580368d0b23dc01b41b7836e00da320c641006d1896312803680c7018c01b46738d9600da337c97d006d18fe53780368c5b28fc01b461d90be00da06cc0d9006d182e4c680368bbf21c401b45b594f200da2c2ca25006d15b64dd80368ac726bc01b4207840e00da289c7fd006d07560ea80368a13278c01b44b3932600da258c985006d0ad615a8036895f228c01b44ad906a00da0cdc19b006d065e0cb8036892b125401b4199833200da255c4ab006d127e2578036893b12b401b4499893200da24dc49b006d125e24b803688e311c401b446d88da00da201c827006d0f8e258803686b7297401b433d85aa0edc1fe8b4905e31d9c1c1424f896600da0e5c49d006d007617685df0039068626e851a8267163c035ca9b006d017e24f80378fb2017c0358133006e1f340b082c5058607f40d0806501020f8c23141a182c20b0c09c89148267017c01b87cd079e1f6203ccbef0586089c3cd40718aaa0682035c0370b261f3202fc6f3006e1f34038875904d609bc3ec85930ede1cac0178a6915ea1e8c3e287d301360b5402f87db11d2233c32587ef02662cfc5ff891880bf0b541dd84dd0a9e2fac42b870e806f093c03580710eb201e43b782690fb21cac01b803d07a221f430e858f0f8a1f6c49a87ab01c900de03c876f00d60fb43d180370f8a017c3ed8b730a9e245c332405f8f4600dc3e280790ede1f642c7805e826701c43ac874109c222ca02fc0710eb209a4395806b07da10ec5b98ad70cce068c3f687830c46017c38740378f46) (q (ReplayFast.packedGroup 6 0x17f440c8b4085f309bc39642a38abe1574299848704fb13d419141d987d20fac29f41a18306210a029c7b903b21e640d087a9075a06843d480530f7a153c5da41d983421ea402987bd068e0d241a181d9060a0ff42a783ab106507661f181a10f520dbc02987bd068e0d241a282f90752153c4c441a186221e643dc82a300a61ef413e86e90342151418081d9076a1c820ecc6e90f72014c0ec87bc834309f437482a306221e641d887b900a61ef41a4834506861284127872100520bf4255862b0f621a2c0d0427d85460c443cc83b10f7209f43a78347068a0d0c1e480a9104a1284189836d1236232c241431381520f245b78b6314550c463dc830f878a083a151c2a3060b14bc3dc42a380a61ef415187b10f720f0417c84a109ba014c18287bc85f3152c3dc42a38f720f042564057893a11b44434055883a15fa029c05307961d3c1a3834906861ee42c7824b108223a429b8779094215e42ad84d51039014e029869d0f320d1c1a2834302d61ee42c7806b0a8e23a439083a90942015402b87a90fea1ba401489f515e22f1a02bc349068a0d0c16a8b1905f21354464862907da0dfa02ac3a9068e0d141a183c10545014e34e831300a6015c187831100aa1b4417783508d97163c201435187961d3c1a889a906b61ee21a8c839093e0d4456c469d8f7219561f188e884c7098c313c4190af50a1650382848c370a3c3d7415589ba055230ac555100d07d62ad81f48bab048c2ed45958ab6292a23ec3cb08f9164e14b871a8b23055c5f9458d89c22f3a097c131025d089e0af822684c70efc13142e1878e0b8222fc4191271111e223859487a7111c1e94165888e0592217c447085d10ae223842a87af111c1eb4367888e0d9a216c4470859008e22f802288bb1174011446388c6008a0b1c1630045054e0a9802288231044011440f881e008a22cc459004505860b0802288ab1154011436586ca008a22dc45b0045107e20f8022883b1074011436386c6008a20dc41b004505660ac802288431084011445788ae008a1e1c3c30045106620c8022879f0f3c011452f8b26008a1e0c3c1004505760ae802288ff1634011446b8b22008a1dfc3bf0045098e29a855d04c50f2e13e87b886030d1c1a48300876b0d1445a43a78796008a13ec27d0e420e9c13786e8874f0d1c1a28343074e1ef447484a107c612ac2c78a750f321ec43fa83a905470a8c3d443a784fa1c8412287b109ba1294182c34706920d0c2a7881c85470dbc32a427d849e09f447487bc84fb0c14374806b03b3159c13e802303b21ea41dc82a283b309f41278347068a221458f83b503b20e9c05980b90eca0664132853b0935076640581d8854709f41518022860b0d1c1a2834300c61ea423587b115561d9c1d4830488d701ac03187a90ace09f401183fd0a9e225c57286b48617164c01d8022860b008c1fe836f09050c06313881912210a8e1a3834906860ff42a7883284fb164c3dc41d98d6e225a0b6c4bd1079054624b860b0992177a069c30506020e62041cbdd073500e6111814f00da1edc15682c080471f3c041872700461d54134876b04de1bbc01c8157154a1c2c06987c102a21dfc0cd839081a70c2c3e780230eaa020c393826f0dde00e40ab870b0532102c04e80d30f9605dc26e84a5016b242c05a40d381061c9c3e780230eaa09a43b5826f0dde00e40af87b30d9615b201cc0d300720afa0a8c7cf00461d54041872704de1bbc41282a309420c2c0118755051a08bc2aa80830e4e05b40eb87ad0f1e1b3c0bb84dd16162c4c49186a30d520f8c049860d103219ec3cf81f51516271c4fe8001123e03bc0ec403986161f3c041872700461d54134876b04de1bbc0b6869b0efe0a3411785550f1e1b3c14f87b300ce00e441284a102a21f2c0bb8b0b0d461aa41f1860d103219ec3cf81f512422a2c4e382d31045054604187270f9e008c3aa826f0dde12ac412403981061c9c3e780230eaa09bc37787c104fa020c39387cf00461d54134876b05660ac4185826f0dde05b434d877f051a15540bb84dd148619643cf808d00720f4407240d38f9e020c39380230eaa09a43b5826f0dde05b418587b702a202fc34d877f0aaa0a3448a83c907a229ec3cf87c100461d54041872706161ce43e581771485020e3e780830dde05b40118b210442093c0d9408381a61c2c0b6846b02ae0b1415f8083091511ae110816c81a71f3c23f816d0442018c3e082450f96008c3aa809d0616102c14c847f08d61374297816b15021e7c16a84a301a516b632585250ff9169e04e895088ff1bbc2d3847f1641169e08280d90f9d11ae3e783a90c7d0e2616a83890a562de2097c12f08d512ee155823b0f05122e04f8051155d05b60b6875508ff008c3e742d9864e0b6430d834a88f312ec2d4438783f606720b6c16d0f9d0e06425803d036d05b60b6827d0e7a05b401b879f094605e418584e5052e153c44a8a430d521aac3e0867b0c6e209403188b30e4e0bbc0e382f70915083e1f1854882db1f3c0b686ef04de18fc393416d8f9e083c0b642a389561f2a107c54108fd05b639e816d0f9e1dac10787cb070e1e7c18584e50dde0a5c1778ae7094605e418584e508f61194137849b03321c9a107c7cf070e05b4377876b05de013c5e8416d841e1f3c0b682690e4d05b639e816d04fb) (ReplayFast.packedGroup 6 0x23c589867503ea165410a80970d9d023e3ea875b018e08bc36a87950fba1e3c44a80d708d21a8c047860d1032167c0fa8595044d046e0cc822102fa06c400181ed034e1ecc3c18221033205f40d88003000a1e0424f87d510ee1d6c133853d10961e9425d80c70dea1e7c3ee84fd0bfe13540f384cd01ee0c8c354833b0d1e192433d811b0f8e026c5d483888f3f066443b87998076054a0d3c199034d1e3e3ea87dd158611ec33e80f68f0308840d9475981aa1cb2395c2ef00bd1bae0cc86408da703bc07483ea835b00c40d6468d85ea1c4a0d5c54f035516c6159878088b705841e180e488ab1ad44b24381845e1baa18dc52f0a8d099617a87d6836f08d42e041af807a0f340714149814a045404f875b16660bd208ac0a70f8d03560cc872b01aa00c40d840d58e5603540d781b281ab060406a40d78eb6031c3ee8ac30cb103560cc80d704ca03540af805d036e093c3ac816b0e5612ec1c08015002200340be868d01ca0524222831b06420d9c2ff83c308aa04543ea875b0f4a1f1c3a1871106cb0274274414982be03940db824f03320e04320814906ce116c5fe41498a720cc41b2839b07a5035e06a815f01ae096c00880dc81af03540af872b057d035639581990a261ecc29d853d0da600543208503057e06dc12784bb070205840ab80d501ae0e644de87110f4a031c3e3855b08760ffc1ac883280fb0e740a4807d01c9117e2b0845f0af50dde1e6894c81ff03fc13f40bb86ee02ec1d1458180de168422644c59032131417689cd0c3e155c1bf44c58b0213142d84621815a1b62262c4c505da188413e447991360ff437b421f843e2a920c2c18508f101be037844c891311b4244477f827e1684563477d807a0f1c0724721838a06f41f5406f80de112a0a9c46b17fa1c840a9889f05811de63a3876b92d21bfa3b3c08d0ce905964a081648ecb1fb433c8a388e9f10642bb42d98c6e1fbc24082d90a4518c6358835a80eb01d420187c685031e6c14045838262059206dc2910fcd01d64df80db0e9e1c942c187c90f8e01d429d8537046e151c2bc8a6d0ed213fc264826d0dda29ec569805e81b71d3c39280750b061f243e382c105860c0409e807f0c6208a40fd80db0a7614dc2a3857b0af229b41f6845909fe0c84215805f0cde055c175879d0fb61bb206dc7c7058201d43a782c300fe08a40fd8725049a151c43b80db0e4f1c9c3b44755897a0e9c2a5474f80d61f1a2c1c7c70f8601d439d86cd0f1a1cf43be80710d461abc35485f90cf62e6c1fcc8190c1a0a442a784e102ea084c2528a37148a26dc50b89fd0656293c296852b00d2279c2ca8913090e170438d83f90b060f8239ec8410472269a393c26d0dd91c863d9816317f91c6e07580ef0b711c2e16082c302a6227a379ca6d040713fc190842a825f0bbc24b407580ea13544ed812f0f922f640c48a51131d04be03a84d50af214dc4ec4075825e080c392817b1232088403a82c484072db4376826d168e1da203ac1ed03d201d40988202825f1bcc3e48b6d0dda13ec2798a050abe15ec20789310e1205143e3857b07da04bc3be818713221da42a383a90ab60a844f746f38f8e100c3e187c7030e26441258a110ed208ac3848545094204bc3be82930aaa075c366878d16160a8435186a90c2a183440c867b01d609dc0fa8a0f00d6141439289fd000113f618c832109f904be3e686ed025e1da44d9826d0e4904be1558223058204bc3db46ef82a6058c03246e988da127c45b46d184de1c92101c20300c91b3e2aa828909c205e456d885906aa0d7424346b1874e0bba350c09f00a2047234ec4f3133d18e62cf82268c6b0dbc1d683848c370bbc39c46178b1e107450185fb879e151a2edc22f0bab0a2c1a2c09d06890156365805480a7014c30d424180a6090209fc053027d172602985d48b83014c3da45b980a61faa2dbc0531211168602985da8b33014c48f44f580a6261a26bc0531621121e0298abe8907014c4ff43eb80a620b21f4c05309ad0f2e0298598862b014c18a437f80a6185a1b5c0530c710cd602985c0865f014c1b542e780a616e202cc05300b10a8e02985b684fb014c31a422780a6168204dc5c90f8d01561bf80550eb50136289804d0671015613e85bd00aa0cbc11382a305ce05ac2b080c70f8e08bc04d83350e220a2c1a2c2470c0616ac31143358aba14dc4ad801106690ce602d815b0206046219ac26f066a1bd204dc55d0a6e023404d809d0dea1c44289815712b62d2a19ac51302ae2d2a197c37f0eb62b8c11342fd869e008a113c2270b79013e177804e844f1cb424f837f0eb6158406382e702fe1d0c144822f05461f1c13e805502d614cc2438339066a0cbc113877117961bd41a282fd048d0d16046809d0689089e1138b9f0de901562358054876b058c3d9437f831a0b9a1a8c72d06931bd41a3c26d0ee109f62af855d04f90b9e2af855d04fa0b9c2c7855f0aba14cc247857f066a0c8a173c5bd0a66157c52a82e7091d0d16463871086871ac432243118b1e2bd2113c2270a6e17ea180c0610d410a8e2af85370a660ba41808311091e0a8c12589a486230ba418843138726151a188c55f0aba14d4008832308460e6a180c53305f3127c45042a385d20a8c25582f906010c1633886f48603157417485350dea1dec053839a85fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7436e84b50c9601ac3f7871707aa25bc02646dd811a026437e815d023a15ec2bf833f14011b4641b85468d9f151c359c52f019200b63ab86b311be151c41b852f067a1d4c1ac84dd0a9e0ec421d8ad507da101437e8157014629ac072802d0a251ae61d685ad86de0b541c185ad16911ace2a3852f11be1d5c2a38837067a1d4c1ac84dd0a9e0ec421d8ad507da101437e815715e6028c34f8bc507391a9e14f82c08c3b1d6c38887c70baa031a2c8c7470b220294126459192d214dc5b680a504a606343b8858f011615ec379857889770b0c1628941027207f4032446f82c211ac16144498a5e0fe213dc1a504f50dce099871284f70dcc40b42518fba18fc39742098c0a19e445441f9842a2262041c1f9084e020c25d846f0eb5020e0fc8083041209440d284bb0cd10946320823d04a21b9c38f826b08921d8a128c02f0db600ec131420983f212fc0fc842701060b843d241f98106159c3ce87c7164e01d43a9813b1076151a09dc6ed005e1b42041c083009a07e4210846b02ba01d416282c304121c940a9889f164604ec376845d079e1f1a104c46b00ea1d4c13787c70bf61bb20fcc2f30ace07e439287c7164e01d43a983590952084c13782690dda1da40ab82c305de0a7c155802b12ca1ce435c87c30c6e224a0fcc7c70ace034e593806a8107082412884bb0c3a19a4051842702ae045c0738591008201343968ae302e6084c0fc80c7051208bc2ad80830d7a1ae430885f90c6e09ec0f08a9703761354270850301a61f520fcc56104320c1c03b81f90451020e0518157022e09cc4b2829f02420c0400780828cd308f4182461d834a1874320c0350c5708f4313c2d10de918762138157014603542c1c11707af1a7c01880dc84a3109c25d825105e6082425d84270c4e18741ce858307ad189e05780a30ce21b7a30ec4bb0eb6005450845838146109c2c8800f0cc623cc3ad44bb8b1e02b42c142518eb612ec1284583884e20a2238c0350ee1117e0bc848084a302bc331818104a10826082846b02ba082422f855d0abe0c8c213857f11ce0cfc01181370231087e29984710af229b427f4079843e01e22b7c197123915661e6816101c9152e202886489fb11ac20c855d0af5098e2358262899f10842bd44bb815e005412943378c4e15fc29a855d066e0e52119c23317310f2e02a857a840f015410343bd8fa60b0219dc2c1058607e4036412f898204ba104c46b0c4d068621c855913ee07dc03781250b4101363a184bb04121ccc19d874507960134062826d0e2a00bc39b83bd080a05144708665103205040d0884116821cd21dec2090e660134136871509762d1437d420986761d141e5804d077a133c39d89a90e62082406385e501662ca2267cae109770f2c01d804c877b0f2c02684bb0e760ef4596803a877b1d0c25d873b06761d141e5804d0df610140a284cf0e6e0ef41ac8bd711c20ccc39f866909aa18ac06c84ab0bbe1c5416784a914cd133e187874289770cec3a282f5079511be05788f1146a28421efc4ab0bbd0cee2b384bb0e860f7c19d443785820b144a0858287bf0f7c398843700990f7e02683df04de1c521e5c7430a5e0f2c38a804d04de1cc421bc26d13521cca1fcc3c10a8d0cee0358714856714bc035404d8e86013429786dd0e8610dc02684bb0e861b74237873b067a00dc39b404d809a152c3a184fd08de1b741fc84030e7615bc39982b30e7610ec101873516822b5c267420385f62f0419d820285671cfc1d5836f0e2a055c16182c503fa18742bd8579094a0c0415b803f0e620acc542461d82ae0b0c16281fd0ac21a9a2b7c3ed07fe0bec37d81570d6501362a5874309fa11bc39d86dd0a8e0ea453d83d10e6e0dbc2018b6506b210ec53b83ed07fe0bec37d857b0c3a14dc2ae855f009a13fa2a5c6dd0e860f3c53a84fd8dba1d0c2fd874309fa100c39f44fd8e8a11bc39d86dd0e860cf4267c8ed0e6d11be36e846f0fea1d0a237c6dd097611bc3a183f9099e022c39844cf8a5e0f2438a856d104a1cfc1f184dd0e6e0d6426782690e65137e33b86a305ca232c2b444cf904a0f8c39b83c90ada1cfc2a7843b07622b541f68397073a14f41b682cf0b4a19dc45944bb97c61d12237c0a30df602a43988299011a1d0c1e483f90a5e101456586af0c0a2094250856d0e7e231426e883e87f31d0c1fc8437848a1cfa1fcc74307f2236c39b443386de0eac21d856287f31d0c031873b049e0fe41ef833d0e890fe63a183cf0a5e152a1efcbe3079701ac3a14303874e1e1a159c8ed0fea2d9439d41b785222c2c35186af0d5217e433d83f88363010c0d3c231036d046e1ef881681a701542be846f0ef5026e063808f851a0bd2027c3af09d6230201ac72d0eb200d402787a4806b046c3a184bb018e0664425808f10ee1e0c13387930eb614ec115853d036602cc3208035126e133c105850301361c3c3ea409b85120bac37a817901a6026c3e384df048d034e0bc828905d61e541be80d306060c341f683a9077e069c2198097048e156c55a41a782f213841448555130215cc04b86af0ade10dc2fc835f06ae0f2a047c2b30f66227c492404f8e5a1d640cc89cf02361d0c179804f0dea1f543ad81790976031c11780c70eb60a243ea84e10f321f7458088190c1a031c3ad82890faa128c27086d50fba) (q (ReplayFast.packedGroup 6 0xcec19386ed073e07945dc839486870f8c2a241e586d21b8437182a1064e29d41d4833b0af22cdc36586f115260b540f2834316f907961b4833b12e615e419381e5086d0e7e2bd8a6d08550e56420818704050cee37a855d080e1bb449f80550de20e7c02684e1064e10b436c83690dc2158437182a114060c942a685350d7e1b942c7806b0db612940ba833b090216d416786e7072a0ea421d814a885b0e7c041840780aa1bc41cf804d064e1bd42c7806b0db6284c32a86e6873f101c1cf86e6880f0c9c50184fb0ac21b8c2ae853306d21b845a086f50d76232431d893f0dda0f8c4c582eb0c150e7e1b486e1064e280c27d85610dc62d0437a86bb119219b45bf4369864e1bd41cf86db0b1e29d42a286cb07520f8c37883690dce101c2a6855d0ac2280c37189d7064a163c2a284a1064e1afc372837d127e1cc436c843b02962374026414b86b21384147832f103a1a1c34986910a0a141c30688190bf219b444682110295101e19386f50b1e29d42a283e30dce0d641cf86cb06d21bc425083a90db61afc3728809080e1bb439886d90fe610ec371855b103a1414283842d009a084c147832f0d0e1a4c34486910c1a20642fc86790cda2234108832b029510b61538be4880f0c9c1ac858f11ae284c33f804d0cda20543df86d9027a2b321cfc1330de90e0e1098a8886d305ac4a389910dbd0cbe270895e82970d64197882107d6177456385cb02950d7e3d982c086770a3c11886770d02183440c85f914a616540fa81b101de25fc10a81e0864f1bd423f833b064e1bc219dc47f06760d7c02688c9152215ea1afc33b14ea0f0437683a70dce11fc2bd853714060d7c36f824d049602340b584e886bf05e4274808d013a1b6453f815d11750cee53a83c10dda0e9c37382d506de0ea423f83ed063e185c1c182a70c9601343f783d500d61b6a193c3cb01960c7e207841d064506260c4804c855f063424e85a883e3148c0f8851a81ff0abc07f40d18316123c00780d0862f18c42564313971a1b62185c4a50fa90bf640786f485030a845fb42518a9e051421d83b3156107ee4c580bb063d04d6207841d08c1044618c84910222123208ac4a90f3904460c4850081b31f1c41d8379022a0da2036c7a706b20bbc21d83b100da1dcc0d2836f0e721f5c25182d514ee0fb41ff871301b21fb4467808d0222055c2c1411186fa275c12840d987fe1c4c1d886530c52224423c82ff0166055c04f8b4e80db01b406c407f8c8e188a036c19901aa1bdc42b89cf061500e63ce83fd0f4d000e31281a50a821284036804d00fe031c01c82c505860fb4180879b00ee020408c80fd00060bf203fc07f09561e8203fc7890d9206da036c5670a822054111876309760b1416187b7026a000c20386e704d600b40888316807306942a787890d920ea401c804d042613942b486a30d521aac35688190cf618dc336851d038e141c28284030f4205d4545832700da04f40ae844d06be2082036c7890d920b1416181fd04520a7c033863c800718942a78541075210ec03f806d0f3a275c1b78157058a0b0c14f887f0d6a1aec3f6863b070a224404680b301ba01ec3cd8003155d01fe1fe879d0c4a01b61e486e70a820bbc21d87890d920c4c32e8911053e140c20182c105860cec3d0807f00da07ec10e805f009a14cc29d81b70502031a189c1a50d6a1fdc18980c7073e213a189c26d00e21d8c40a804c847f0154423417f87560dbc286864902fe241458286de82ff0ff42a7831307560dbc17a8297009a05fc2868649070a0e0c11f82cf0a62119447c43138de20cf401786e683c7066c0324111822214bc0ef89dd085904460f18313022210b422c8546822304444ed43138626276a0f1c1df0f7e10c403a82c504420b0c3db8135044600ac11e83ed098a14a4055825303c6044a294c3ed0a5209b437c45298a5211dc2a245298056026457b8802898b1dcc3bc8a6505262cd2218c2c3058a088c25d84c5085a101c21886e0898b1edc0558be703c6094a218c2c3058a1edc1118431015601445f34431844612ec1628221080e1bdc03a836f00561554118821d033a0fb421886d903fe0a4c34a846506061caa203c3cf12290e8621d88190ca22734556858b0a52149c26283a0850b00b43ad40c984620a8444740b783ee01bc1734091853e21fa016c6b30a5e100c06486b30a5e01ac38b84a90e961b143ab802d0da21b7c2a784dd00521b3c1d483c10ea61ae43e882d501220fb420383f50dfa194c31486890d6a057417f835306ba008c21a8891016e0a1239acac900991cce3df804c8d671ccc01d86df01921cd435983c90ea6091419e87568e6b1ccc01d86df0192100c3fa8757067a1d4a399c03b0dbe03241ac875d106e0ec421d806b08061fd438b87570ea60b54509836f009a29dc1f68bb7166d1cc640a8082877b0aac2f283bd07211ace2b686b282a311b40a847158c161a162648496837312e4110868502fe00240dc470f87fa15a237dc099119d1bce0178b088193237c3a683a701921d341e888de81230b541b787ed0cf2233c1c18a0d16f2024420385b68dbb1374493402d879e00b2368c83709461d7436883a907821d4c1b782d50dba0fb4207841d070628044d1864b10120a9c3f78481009a01ac0ba87168dbb1b441e0875306de0f3c36f83a9106e) (ReplayFast.packedGroup 6 0xdc38282dd0a5e0cf4045870885d3089c37c827b005a0b9e13689a90ef10b7611386f904f600b400187030d8215141f1870505ba1b641368779077a06dc01542dd8a8e17ec19e8b5c84f70ba438682270df219842a7827b072e09541a182dd0e12290c1734397844e1be413486fe86e709bc36c4325879e0c6a174c24504f50546174815084f709ec36c43118a5e0c0a13dc22704de1be212dc55f1192133c2568706844f0acc1b9825b0e0a089c386833d0e1209ec5c086d884f7089c12d87050e1a0cf4384827b0075096e12d830f0e12236c40786d884b712f44748712844f0acc11383110e25089e11383250e12096c0ef8701108200b414b81b8864b12e41138b1f04e311b42b684030c5a1a14259425b8ace1a32113cb93030600b413582450db107963eb81e50f85086626e85cd0cfa143a10bc47b0a1e07c6251871e824713742a385490a5e128444186b303e21abc35486050cf611ec091852d0cb219d418480c683e303dc063823b0a26057c4da41238a92128426e847b08ca1494091815701be039409382ef03e2096c11d825d0056017c0ef85031306082c09041f182ae144c03d807304321e2a091c5490942137423d846908e61e4412a85470a5e220c35980d5018a048c36186f90126166c30482708247152425084dd08f611a454582cf08e61e444e382550a8e14bc2b3834311620e5c35186ab0d5a1014049809d103218dc336832506b21b7416981f1042e0e64366859f0b3227cc1138aa70246113a1ccc3990a7a144c0af8bc2864b0b3c364879d0b2e0f241928399073a0de4217439784d20d0c2b382dd0d1a1c221a1c299052e251437f8309872213e40cd8aa485cf00dc38242dd814e1c4413486ff0fea163c389854f09ba1294297837d16ba137c17383ed14d60e5c1b685a507620b72173c17702aa19b41878b730e090b76187870481eb03d42e882e684930a6c128404f8536013a037c3fd0a9e10ec17a887f089a01bc0fb829b0b91079617a81df851a0a44001802c80270da43704003866e029416e824903be004c03a800306121b9c0f2833d0ded0c26009834285bb09240ef80130006151c2a285a10de212dc4eb424980260d0c00180c503be004c4eb854683130ffc0c3c14517d228a2009c24903be004c00181870ed22c9c52482371322155c384853102d61c940a2840505ba1f0a0c3c58f0492004c001823d030e1dcc3bc83fd0312210426280c68313153c0c4881b0ed9061e0c38990849316840ef801300061b84376858f0dee08dc298817f0a9e1bc436d84dd067a12943738a230752083a009c013018e061c420401380260cdc04681df000602ac05286d90dda163c18486f68027061c42080c70026000c20e83370b1e02341b7824913322e92124c55509ba1c8a009c41d0026000c2c7880f0fad004e0c38533018e092c19b8013030e000c062808d0a76123424784d5092209242aa836f0e4510760ef833701561c240c3800310822c9c063829304a10c7e2c787a685bb204433681548007000c18d42498dee11dc5d2400387820f3c19b82dd0a5e15141d3833700061e9c153831f0a51000e2a7852f078201d41e783a704920b74373881b0e0a0574001424984920cde0c38252849314bc181852f066e107439487a10bf60fe41248546883b14bc20142dd875214bc12482dd13aa0cde0bd870b04420b1437780050d050b7629782dd00d614bc1538529081e10744f042a78aba0a9a16ec52f00ea01ac4ef86f90e5e102c2d64249875214bc03a808d04920c9c37b80ab0db2102c31a86490d520b7437885331006031a16ec5ad00e9092619b852f00ea08f416e853b0a6e08e41248545018e156c1368779002611643b6881b08ee15ec1a6840f0bb9116611f848f0ee613543e843378a5e08dc399845910550346162894103fa08a2026c0d1009906e60dc804c835b06b402641d783ae0cda101c1d70405087e0eb821e8107075c041460b8d4201322eec69d0099172e5c4804c83bf077c02645b5961a0132180c1d7060116a63e6804c8b432db4026458b8f8a0132245c48b00990ad615a804c807f075c01f42a7854e01320c9c193009915962b2804c8447088c02645878b0e013210dc21b0099160e4b3804c8aaf265c02645418ede0132299cb6700990336066804c8a63263c02645298f760132280c699009913fe3db804c89f71a5c02644f98d36013227bc949009913ce431804c8097012c02641cd839a013210ec21d0099073e0e7804c89df075c28044cf89e60132265c1d709fd0146028804c84430884026422983ae08a20e9c1d703a507460eb81d083d707ac02644bb89f20132256c4fb0099063e0eb818e83d307a402641ed83da0132248c4f7009905f60be804c830f061c026418b831601320bdc17b00990896112804c88f311ac267445983361bba21bc55f12e510c63cd82be885b26cc026423f847e01320b8c6810c9e0274468407f87fe10ec03f407980f22fba000c1710001079e0f3804c8857155c505440780ea1d4a1cfc0a9121d0e562d08452870f0e1c19d840708260e7c1ca4407873e15ea1c3c36906760e7c53685790646132426586f514ea07941e28b2f05de017c0ce838715290e7e2c786f4872b1bd40f2c3430dce0cec2bc857b064e1bb40f28b8d168a13bc1538b510db507961a186e70a8a))) (q (ReplayFast.packedGroup 6 0xdbc21d8a7707da0ffc17d8227018e052c0668437119212b44f04123879e11fc2a340b580062cc41014027864a024401384dd00c6153c38786ad0cda1aa433d86490d462064328833d07fa02d4016837d0246152425083e30c4a2ecc36489bd13fa10ec4b881250b3602da091c0c507522334092843b0c4607dc2c04027864a018c0488123004d05661d5843b094a284c1c186870d220e8433689f0804f009c110824f0359009e01b872f00c6024405a802d15d60c940318091016a00b436b87970e5e1e9c23e8629094a0b541db86b50d12199c1ac82ff004e031418480c713ce27a421d877e829b056411340b5864a000c05a8123806e1e9c509810980da1cba05ac00305ea028e148829b0212031a048c06301460ea41e883cf0122000c05a82450f421f5c1ac843b0a9e0ff42728ad4816b028c1e780630122000c1e883a90b1e09143d0835906de10ec03587291572084c09180c7016a1994343893d0c9a148a05ac43b047a194440c83a31682259405989d10b21024604881a500c600b405183cf07a20ea405a858f048a1e8455183590876048c063814b04b62bfa0a5c22f0ab610ec4978289068a089c0ab8437058a0b0c180829f03fa16240328ad700ee0fb419c41238b1e2f0417d85a909aa0fb410985231336112a05ac2450169045621d8580816b028c1e78091034a018c01683d107520df43d087d703ca0d6413280b5018e0a5c27c8afe8123018c01680a3079e0f441d482450f421ca41ac843b049e23a43eb82650a9e0ff405a829715ae024428040a3806e0c6c2a3806301460ff412287a106b20edc08a84d509ca000c01680b5063a219c3ec80c7044e048c02e804b044a220427d8ac482471e6c15f84ff013e053208ac3b706b20ff42a7849282132cc411340b5827a055c43c82270cce1fdc3ec40a394ea09143eb4063822a077c08a814b0246018c1e48ad102ae2bcc05183ed01ca02cc526836d08760ec44098b7280c702d410b814b022a018c091827f044e0424063855b06b21e5c36b84a702ee0bcc1e482ef08760ec423b826907021dcc046842501be03940598a4d06da0e8c32b8651101618dc33286b7027d109621d813d154a057c228819b0a26199429d881908490426113814b022a018c05a8217024609fc084826906121dca23bc3b1080f17f43018601103219b431b813e82130d642538177034a138414a8109065d085e25f811482130ec421d835905e61a4c34486910c0a19e4336821716e611442968109048d09fe08a83c914ea04541e480b50ada1f5a0a5c115016a1fd4187831e82731a7c13f80c38272030a08ac0b50f9204541f1883c822b02d459384070f92018c062879d022a09142a387c307520f3c0bb843b029606542d4825b07da031c3b48b7310622d020a5c7c30f1a1b340418855044e080c16980c70ab6052a031c0b500c62c9c5cd441584420b12031c0b5097e018c39741df811600b205ac54f016a0f441e48a7b079e1e741ac843b048a1f0c5ec84a3103a140c0ef8725049e125c23282a9005a164c1a1c2210359077e05a83cf0752153c1e483d10f3a091421d835917b22b5420282270f861e3436681df005a000c05081b716d1077e05a83c9079e0ea42a783d10f3a091421d835917b22b54202822702ae0fb43e1878d0d9a077c14b860a83bf0d0c58540b5816a0c6a091c52f0fe902d631f80b50246031c39281df0f1a1b342b687c317b210541a1820f0f3910562a785cd0fb215a414b822707da055c305434386b212940bb86a30d521aac35688190cf618dc33689c705ca1b74169820b13e6248414f82bf027a055c259844e83bf00b40018b8516621f0c11382a9080a154439286ab006e084c25286370dba1e72091c0b50f1a1b34091802d00060aa439281b703bd048e31f80b50e4a048c0efc56d0f85048e0ef80b509ba12940bb8b1304d2248c3b4808d006e048a05ac41500c611dc2a784dd0ad20c3c35688250cda1284045802d0972095425b8177024602340518343016912e6031808b005a153c23b84dd0ad21ab4336830f16e62bec38f44b796e61c7a212c96300bd105623b8415084911de22c84770967101411344778146055c56744258a9e10942b4441589ca000c0168477084a1f6420a8226884b1ab43368b7302a20c3c3d0441589ca1354051815715e61594212841500a20c8c08985870bfd11de1f68405044e055c2b2414d80a2053222cc3ed080a0e74226c0a3044d10be14a8083044d106e20d8226826f04dc011441d842613944e544038532102c04e80b4877b084c0b984e682bb0574113439f89ca0a6c19943998f162abc18082be844f089c388439788d61d3a1b9c2df078e0e7a15cc0b105710b9e11282be85bb029401880e4853b1fdc33c89a109d62bb213dc29d0c260daa12dc733154a0ac410e82c0844f0b74201870d05ce1c242a283e30e0a089c37c825b005a000c50985fb0db226a413686fe84b709ec38982dd0a8a0f8c38284030e1a0b9c38482d50942151c1d482270df209bc36c83cf06b20dbc21d885514ee0fb412d8a8485cf0b7411386f905ce1fd41b9802c85cf0b743fa86d9047a089c17386f885bb09ec2c7871284f70b74386856d05d212ac236827b005a000c272854f02a21c2438784330d4505462558b1f02a10ba6358873885bb09ec01682e90db2) (q (ReplayFast.packedGroup 6 0x436150810c83a70574162417182e21f7207fc0c705120a12030c32100c2074c07f41d183360742182c179013a234c14a880485db055c16242eb845615fa168c4ab0d0a0f7a15bc44d08360e72158c07117e20abe0578b68850713442224281846e0664415427f8a7e0dec14142718066099604f80e4844f0bb44c5410591b600ba080c1050201044e089822682330464113425f8842089a12ec41f044d092e2088226829f053c113404b8096089a028c051044d01260248226813f027c11340ad815a089a055c0ab044d056e0ad822682af055c1134245884e089a050c0a1044d08ae214822681fb03f411340fb81f6089a0b2c28f02c90436147810c816b0a4405a40b7824a02da00fc01f1185069e14781a683630a3c0d8400182f200020ebc3cb03ad089614d85be810b08842c5401b8036021210dc2cd12ad01fe1d5807e809b12440264217875e2302102c2950779080e255827084031294197417b894a0e0a07bc17b01ed07fe37982d083f711b415741f381aa142a0cec40f0339059e0f9816683ef02c434741e78a4214741ac84e50f4d077e21185ca83b3024c2dc419d88d625ea0a8c33106cd0526531856a827b009c3ea40f583ea03d413c4121846206c4100805281ef08840f340db81b603dc2d08284823b25d411340e18066038206cc11d044d0246571872c80bb0174185805d004e0364048811184de0a12048c02700ba024406cc4a50de10246001805d15460364250831111d212943eb87c30a9e1394519405d80ba186c0ce805d822201741a4811100ba2e14583405d88da1284048871505d60172048c489002a177a02ec111094203643e3846d0e2a017424c82e3055e12341428007001a004456e819b08da1564552843b027a024454387dd04ba02fc12f822714aa0764430878a80bb12842368715022203640d28495099211140ff805d056221dc14282e3091a05ac00380110cd2144c2ac822b0476048430e4117822e089a088c02701b2128418881110dda10ec1d988e90f92052401d80031492089c5f886a50ffd052606c80270e4d0446188802708da044409e86cb0ded04f61fe854f09420eac21d84330cca1a8c22585150e1d0446236826f055e00b206cc1df02a2069406c86f5094a1f543d1867081b3077c06c8151094a1f541b98b0681b303640b08151077e002206cc1df02a212943ea84a105be10ec02b84d5095e07dc3ee854f034a036427881110dea0dcc1e38459050a0a5c44a86a30d5a206433689cd0a22113c0a4813d1761044625781a5031a19c206cc46d05be0df419080d902220c120fbc1df02a212943ea82df095e015c52a81e5802222920efc151094222120a8caa302a2067625487a482e30a44063416583c20774022872082b3105c113413181aa0024552815f0336144c29d853d0936227401384c08013029c5e180e50a260024486412385c61cd2087c46709b611ea086c27714a606f436940df8bf2196a066c17d043502be057822681071cb406f872f0b1e0334041810d0a89020e01386db01be1cbc066810f02d6163c39e80830e4a000c3948011001a093447485370c4a15ec510896b07da089c33f83990cda04f4470410f81061c940c6810f0022026412682270a6e11e2087c16b01061c94001872909d21c7c1d38a74821b015424240cd81be1cbc2c7824b1322094c11585370e32023453a88e90af60ea41f680ab044e1cf40638003051e0a8401386db01061c9406686c30e3a0434029860f0c920e2c31282d50ce5043625080030286010c08685d70c4a19cc16a8a1e81bf1cf406380270db6020c39280030d861c7414880710d461abc30685d901be092c4c8825304561c6404682a1015608d4113840b0b8206c410040df80061cf406382910ab6020c392816b031a1ca4521871f041e2d4c1d340838106022e0588a46810702c400180c701be082c09182c5027a0b0409881590e52022c36d837d019a094c126888302d614f41fc85450a8e005425083c507361c7c1f6810f0e5e020c0b2410f852222e4087412380060564394858f0a5e1cbc058888305021c6206fc003019a037c3978291024614bc0ac872916161aac18786370e3e2ae44934159831a205a091c0df0e5e000c148855b061e054438f87290a8e2b6c1ac83c081bf022c36d837d0006020c2c7822714ea0fe44d483a9078a10ec0a287190e3e2e9c5a040cd89aa1394270872f0e5201541a640b589ca21ec21d8448814b009c36d409181be2a7406e406385aa091c3f886030a5616ac25a4027804e163c0318091004e048c239837d11da03340168003016a151c47484e1018e0ea425080a50b2205c43c4815882e3138416a8a1f16850296052888282b310ec1b7855b16821ad435d86b7142a18ec50f88cd05aa07ea066c02711da018c048812308e60df403582ef019a05c43c481df02b2140c0f28203043e055c02f82c3040a0aac0ce41e580c60244013812311da05c4066878903be0564281817705de01ac23980c70ab60a241178345044e055c16182c5043e0a7c0fe830100be21fc11482b70d7a01ec12f86050eed077e12d8afa82e302440318027019a05dc476837d024626f450985a9018e077c113809d02e218141c041df80c6024401380cd0246284c2d4815709160b0a066c8ed06fa048c4de88e900d611cc312835905aa) (ReplayFast.packedGroup 6 0x5c1428295003a084c04b81750fba13843e3809d014217d40ee81bb04d21dc405980170f2a1b5404e809709c205d414a8213014217d40ee8211040a183c2ad822f070206f40e281c100a6181438d82a507d60dc41fb84410b8502ce0638561060d02863f48aa8803b007408d801d050a11c4135872d06fa1bd4023c0a7056d0076238872d0fba005c17987c7008e08f45b8809914b611ac385829f007e031c147836f075e02e400e864514520fb4413401d8c0e18343288259019208d41d281bd0039011e3e3803508e21cb43ee8017012e0a140bc8295045a027412385fd0c0e212c023846b0c4e058403c8377035e031c0598b83126d011e04b8285002e0a54238822d02f20d143e3401781420c4436a87950142057400b8097008e04e40d281b7018e001c0c0876b07220aac2f2819b057e2e8c114807712b2044a0c0c047048604e61e780478daa1e54050815d002e153c04b84e1050a05e414b85cd0d5e1aa435586050bf219ec31b8139042612944fe8a17038e05ec0db885903ba0cac2838069008e07242f485b282730a143968471076608b43b383768143028418780a1002e025c09c802703020a1410783a906920e843c686cd074f06dc0558b688743025c252854f09c2288c136876a8693025c35f86e50dda06dc1fe850d06de2da432488e483030a5c17a813a82730284052c0a5004e00bc0414105818e03d60c0884081bb10e407a40a5820a00ec05240a1802e025c3ca86d501420df406e81b7018e04e41a482848273069409c866881bb028406e811b0075028600b8567088e1b543ca854f012e13843e383fd0e1e1a8c35486ab0d5a206433d86370cda02840ba84a5038e26844fe81ef02f6043c1ab852b0a0e2084490829f07421bd41dc8723137202da1d0c157058502861d0809709c2005c2a787c70e1e1ab433686a90c921a8c32880a1147a1bd2050c0a116ed0e8600b83638f8e0cfe4ca8284802f005c188801702ba1f74235825f06da15ec5ce85bd06c6068619f8136802f005c18781a1002e02bc441876b079e090e00389768343005c1878285002e06840d2866906fa04e20d0c03b01bb1cb437a8157074d005e00b81a1004e037404181e107c623a4136876b174a220a0f0c3870ded037625e88e901b9068600b83cf000e1bd4136876b031f2e8c44140dd974a2c0a00bc03b002d01260998724802f0a140d080a5002e1bdc1b48aba802f068404b8243014a084c0c7828502f2138401381570fba1f1c21d8b6104d21dc404f803301ba02cc44886530cf2037c24080ff059e08ec2898049002d037e0ab80dd0166224432d85f901be15845d0830681bf055c06e835f0166010444880df03c1090e25280a5814a1cb20d0c3df050a090c06a802702ae00f436a87c716c20dbc21d83e50876025c0bc84e1011a025406e80b30d3e224408b86530ca2202c1f686790742199435b81a1077d090e12183df8dea04cc37b4243812e0694142817909c203540138157007a1f1c238822d08760eac1b783df07c2090c1f2c09f01ba02cc34f8891022e194c1f68a7087c30eac123808d01ba02cc34f8891022e044c32d865107da01042fc8665089614640f043df875610ec0ab85fd0ca22244059837287a310341698b570ae10f3e5d18b7685830b04162815b0f650e861fd84ed074109c6275809d109a1fec33a413982ae20ec138407b827201ea1e4c7f70cf22f521e2c84b12b90bb611082ec877f16dc23d425382b22812003c1570142291c1298007001a037406c811307ca17fa1dec72501aa1da2043c08707c10ade01e884b10761df428f889f056d0ed65de86e6876700d431343a7889a1df2096c12d087a22421d0c2d70ec909ee256827a8733077c2bc8a7d04f50e0e2bc892d0af5099e29e8a9e81830304133413784be04dc08c42618af229b426484ca84a32d6453684ca82c7058c1e18260836b0944373804f036a14944d5437b82ee129426e840286cb0ce437043278006168437a42098cb6082432942f182f20d92128c40b05360894293825084f7133c4f0425189d60b5417889ac83e30c9c37b413d8fee15cc3fb867915de15a426c82d70aa6155413d40b1812e2a8c0f840978faa0e641c187d701621d5c04b8299004e094437840978faa0c443ea839901621d5c09e837b01aa1bc404b87a107061f5c2a782990a5e0fe44a887c2873b14bc3aa4399816204f41bd839d01aa0e621cec37b027a1f540ae852f17f904f605887570eda09ac09e439980761bc209ec13d0de10a2620d83c3089a0a221c1c3830b1e1f521cac29f0f66019c1ca897e87070dec03587d486f71ca40588757027a09bc378407b82ae2fbc16181fd045201ec1b9c09f01b90db612f857e807f15845ce803f16b1087639983b504390d7e0ab80d901ba044c0ac85fe869b00540088663049901ce0b087b3055601cc08980d90496115c4a740b181621f521a4c0af148d0ce6399814f02b613fc1af421d85820b0c10e86ee865f058c54740b19352009c378876d016209b439440b18566000c19787d709ca04f43788b03016202ac3e1829b07722c5a198c69f02250cbe4df80270de208dc474876d04da19ca0f5c4190782075a0f4c1eb001a07a2192c7d509461e9218ec0270fb90c6e028809f01b10ade2b78aa485130a2415b430b848a15ea144c00f01b1)))) (q (q (ReplayFast.packedGroup 6 0x23fc024c019004e163c035807c804b006414280250a5e2e5c00c852f002e025c021804900d60bc43924025810e0a1400c8017012e163c012804900d61c942c6885d11a901262c78030804b00642c78049002e0a14012809709c201941ac806b0e4a1c642c6867b0d16148c10582c080930a14024801904d6018e01381f080870064297815d04be0db417d857b0aba010c2654049850a08b404b801900c6019404383050091018e00c8087026601ec3618062810f005c00c81090f9101ee00c82550b1e15845e0813304a2133403d807d80761b6a031c01900c61e5c099871c80c70a1407f8065018e0a842ad822d002e0064012809702f200ec03e87c90b1a0edc33b80630c1a206404a8595046a09e4553859c80fb0064063858f02661c940a586da80cb006400b831f006301ac38f4025812e128c42280b08033025c3ca86d50032009401881b7018e0194045828480cb009404b80310426069400b8325052e164c59d84650a0604ba018c01902360194012872d08e200d404b8019002e0c9427082850c4e05e414b822d162619d4046803108b5019601284710032005c3d283250daa1e5402d811b0509016e1ac854f012e13840bc82970b2608b444a8b1315b614ac23384690d461aa433a820d042a206433d84d709020b4c410837f0b360fc4043402580321f7402d846b0832009427e857b0afe132c29a81f6804b00643ee805b083211ac01281a50ce207c41e181d680b7025c27080170f4a0d6419280250426148c34486790d0e069426081750a1e1194292852b08760ec42b1402580321f7400b80970e5a11c401a811b050a00940bc8627083211ac116837d085e05841e1807908c61174063843500b6091c046807c80b717f440c81a28087239c0d04025802e1e9423880190fba0df419286d50f2a025c270828502f210bc01d80250086120423d89c705a61494295846908760ec402d83f30b6e076410480ba80b70ec421d803f16e6199432882570745010e3d283250daa1e5433b867f0cf62064336868b076204fa01fc87f10622dca012c0190fba091401a872d0dea055c22683d7022d006600b87a5064a1b543ca809709c21f1c00c854f067a0074142802502ea084c1ea81b7148619dc33d80c705362064354868b02ba138c2b481c702f627141f683f506ba244c1bf811f088600fc3b883910556066c15f8ba300ca01dc06c403f89062482012c097002e1e943e380190a9e0c9401283ad0449009600c8097002e1e943e3854f003a0f3c142401d82f20a5c52140198f8e1f7400c801d050a270404b80170f4a284c0d2825512ee11ac05c803f08dd007600b87a5012e1f1c00c8a130fba09bc0f882f1012e005c3d28a1302c211ac1348771019e0b0c16287b3010201dc09b40198fba025c00b87a50f8e0b5419286d50f2a13843968471003211ac00e823d079e2dc4197870b07761e6c14f8a1f018e183c2ad8231051e06c413b81c5008604340a18215004a0d742dd404388120d54196401d88d600d4238872d0f8e005c3d28097050a05e42c6822d0cee1a0430686050c4e058403c80c701fe156c150824704f2023404e80e704be045a00cc7c7002e1e9404b8019047a0f3c5108b7080331f1c00b87a5076e0d64238809705aa0c9427082850076163411686f50cfe19ec18281570c5e1a2c17f85230042082c15f83d3006a030c0714017802e0c3c00e4017803a005c04b84e10086153c14d85cd0d461abc35486ab0d5a20642fc85e70cf618dc33683e300b605d410984a5146e08444d089fd142e05ec0ee8791065612041a984650a06141c167866f092e06440d48019004206dc18681c907521ac42f58405104202da02dc01d0622029400e405984921bb2021c01d00860c42027cb2700e9010e00e801707c6009c47487c914b61bda00ec01705e6025c27087950daa00742a7829b0b9a1abc35486ab0bf219ec31b804306fa013c0ba8213094a06dc4fe817b03ba285c240832b0a0e17c2027c043023600743968471006a010c1be854f012e005c14d85cd0d5e18141428627045a1d9c15b4043803a153c04b80170536173435586370d5219ec35785f90d461b543ca82f309c21f1c0218175042612940db8a37042227f40bd81dd0656043c28381c90bda17bc2cf863300b20c5407887850695010e00b801d0f8e153c04b872d08e2010c02d82850142013c37a40d18132102c2a780970536173435785d90d4618341508120814305841e682dc80b708b413840438f8e00743fc8016803b010c02d801d15c21dc200ec01d12ee0954021805b01520f1c070405b8fba010c00b80a108d6067406880c70ac208e45ac82510ba60a1c02d810081a31f740508043003a06944d4877104e625dc05cc46b02c2034423740a180860284059c73d018d028602189c10ab61f1c00b83ff0daa1e54150843b16c22d0454186bd028e18440d340438fba02cc13182f3002e1b5400e828501660df41348771052a025c252821302ea1f742708043018e158418381bb03ba17d42f9867b01421a244fe82e5012608041ab859680870a140d28669002e1e5436a82690ee20f1c0198043008b0234072815f04ce144a021c43b045e156c14a8097094a084c0ba84e101420e04424860f0d1617d435b8605008a010c4468053138a07744f383eb04ea0fcc1ba85c28167) (q (ReplayFast.packedGroup 6 0x40098039050a009c0048ae2807302a419b40298002004c014828500060c9c5708346805300040d284490cd100964648a7d0bb90006000802900021b6c009872d0072013c016826b0e310006000805b02c2029c1bb401780a20362000c05b004e0c941e18013012e0584012801700c62b0c3ca86d508e21e943ee8285045a153c14c8b0b0d461aa430688190cf6019406382a10192279c30a842b01d603bc00083d1077d0196009816101aa14040b1879a80c711ac20a405b802600e402782b30c4d013e001811a8073112401a4025829a0a2200ec01d004a020c03e4025800a00740098025000600e4021c03b0dd900e60098003007605fa012c005003a0bf43e34005803a004c002872d01061cbc39286db050a163c01282a70706157c13d82eb13c1001600280130006007414281330dee08841358133049e06cc3b94025828a01fa011c22b04a5001600e80970f8e11c437a80051442008a002c0130f4a212c0128285160600142794025803a1902011c3cf004309ac142401d8052009c00e80130442159c2d08285088e0bb43538a5e803b004c2d08285012e007401180210e5a1b0c39787250b1e0b542d4825b018e1d7c38c855b05420dbc21d8b41007e21a435a83ef0fda09042e340218042034c3e3402180460bcc01280970046007400985a1050a00841ff8b7b11a900861ac82f3064a004c04b82d50442055c15f829f0072031c2ad83d310fe00c435d802115bd00e60ab879b055a027c025808502a20362018c15704c9008e0118029804e1cb2011c023108a1e92011c0130442212c0d6401d937a0eac3e387c902da1c9200cc31f0f49005e06a85af015214f45b74013812e138400b8019003a06940ba84a50026153c014852f00620a14013854707f20ea403a81b502ba074c161830103fa08a403b80810072290c2d6829107da031c08c802301fa0d3a01cc01900620a14014852f012e009c00e801307f201d400b817509c212942a383a9036a1b243c483a680630064014852f003a025c009854f094a084c0ba801709c2164c14b82690a5a0b342348895136e28dc5f08b1307f2091c35486ab065201a42f1867b08be00c42c682f70d9a1da40d481b703221d42018c6c905b20d2c04a86428053004c2a78097003a1294014803100720d6451b829b0ed6004c2a78097003a129401c8359146e0a6c01882370156093201cc031003a025c00980170d921e240db80b28063004c2a78097003a129400c8017050a0a5c01d8a3706b2009c37340298026007400c801704d20a14014802705621aac31b841d00b500a604b801d094a004c13482850a9e00a41ac833d04da28dc05186ec8053025c00e84a5002609a4142854f0ace084c0ba801709c21b243c4879d007206dc3878155053a031c35186a90b561a2435a8a470cf607e40f3808d134227f4283852b09ae28741f4859b0dce1e1407680068027025c00e84a5042605d400c80130a5e00c40318285004e151c0f883c1009e019401483d50d02179c0d481910086273c3b940438032018c14280130a5e00742a383c1009e025c03283d50cfe16ac01381f10df6010a032c01700c60a140188064811709bc1b4406f84d20a12031c013003a006413780628027025c00e84a5042605d400c80310026009c037835904021a1c34988190bce022c37b8773005206a40c8887707220a7c4b280c68117025c00e835904021a4c2f386871032006401384a5042605d400b858f05de087c1c380290352064402f850304c215344e6406f803201bc0098031002e0c7c3b185471322220c1c9834c80df00640098031003a025c00b804f142601964d48762802700c400c80270026012601d86f6802700ec0094031803a00640188285004e012202dc26d0dcd012613681e0806309a400ec019003a020c1598031003a020c00c80170092009c15886a30d5a2064336805b00ca0d6431f83a905021b842a5876a80cb1d8c11b865f0f05016e04b8031003a006402482b10d5618dc354867b0106005c27082ef00b6128c1ac851b049e140c24b84650a760ae423d405b804e1b9c05a8249055d0126018801d0106006400b809700920cf402d83bd13ae18fa02dc0970062012419e86cd0f1a0d64251801d0106138402d86ed02820fc420081050a9e0a4443d88fd148210fc10a891280b700741548082809300c42a78567003a020c00b809709c21e7401c870f0d461aa435686510c9219b4024876301aa28f43734049812e1384018854f0e1e1ab433686a90c921a8c40c80170f121b2400e8083003218fc1d4812500921b9c5138a2d00b6031c523808d120a2e445e689131266019429584c680cb06fc0e1863880b7025c270854f0e1e1ab43368a270d462064306829110f608c406882a101b901261d480c500dd00c600c801d01060acc00e8083165e007400c804f003a020c00c8017004b01ac2c7806c803b006400b8097050a00942a780490a5e0fe42978031003a2e6a024c019012e00942a78285052e005c27080270092016c25183590b26290401d84650a061b8437586da80b700ec3734049812e13841428179052e2254354867b0f22005c12a803b076a1afc251805a804b00640128049078214bc0f580190a861cba024c019004a0194024872f0ee6021e127807b83322c7c0f9858480cb0064013828504aa) (ReplayFast.packedGroup 6 0x73c0f4403d8026003c06680848043008c0104025802e00042a784050fb21a8c35688190cda09a413580250dea1cb40098221000a000405382b70f4a0ec43f140258002009c1878b730dcd008e00980030ee20c9c136811a8037004c001802d0ec208b43728001059a0b2c16487970a9e171c32987e0802f006c00b804f0045005e00d80170026008c122803d04da1dc42c780248033006438f806b0f49013e57080170076000200dc0170036000400280130f8e000c01d401b807a006c00b8ae1022100f600b8001003a004c027803a80630c3c250807b0161006e00b80c50026006c018804f050a23fc00b801b006201443b88719012e1374000854f061e18fc127876307522c7c01e4051802e004c00d8031009e0082018c0170036004c0188285015e0cda018c26f002d006e00280010ed209b400e40178036005c0188368802f006c028805b0dee188437a830f0dce004c19c8017029e056c15d81e30181005e0008359012e13742a7801308760ec456a83ed002d016e00980010672009c2234051800a007e00f86ec8037006c01180310dea163c19d830a8063008c122801302ae0c6a011c567000a004c3e38b27032a0a9c011401b8036000404b801d0072153c01886f50db6093c18784dd0c7e2c7c37383a9007b0d64251843b103a140c24b84650a7202b404b84dd0002153c1ac8ad507da0e6c167800f16f2036405e867e8063004c00080270e5a00a622382ec8037004c005832700dd002e3b880270dc1001600080130036000c016803107fe02740c3801b00260014014858f04b60da2002c0130036000c016803100020df40058005012e05dc01e80c70ebe175201ec37d003600a42c78013000600b4000800b000a16a455d403180020df400580050026006c001802d04de004c00d80310672163c0144039863a1bda018c00106fa002c00280130036000c016826f00020df40058005012e1294009801b000600b40bb8029006209cc01c82c7059a1dd423a40398072004c1be801b005200c42c78001000600b40058005012e1b84363815711da0b0c3b1829f08fa115201cc0130036000c016837d0002002c13480048063163c15380c712da16a418940298036002c01386f68037006c014809903120002014c01b00020df40058005034a00a40c78670805300041be800b000a0d1c00dc013064e0a1400d800106fa002c002888b0dea1f7401481930bb6031a014c00b00260c9c142800106fa2b8c002401b8dea0df40098327050a0004005800511161f7436a8795012e2b8c0c980c7094a00a433c847d138e2d8400d83ef09ea0fa430f80310d7618ec113800080631e9437a815700261b5400089e713d20cd403387b3057e13fc05f815700660dca00dc013064e0a14000837d001600143ca80290dea1f745718193018e09a401886bb0c7619b409687ed0ab6025c000836f0876224450a801b070900c60098327050a00041be800b000a1b543ca80290fba1bd45718193018e09a44f389e90fda156c04b800106de10ec50a83850b02006c58e402986fa00045b0800100520fec1f7800b0fba1bd4009837d064e0a140028ae30326031c35a89e913ce1a2433385e3012e12940ab888b0daa1e541ca82bf041613fc4e285b107d606445c381a88053002c009837d064e0a14000800515c60df40008b6100161f7437a80130326031c00086b513d2279c33386d50229002e00980290016000c016826f012e00a4009800b000600b40bb80010a9e00c419e84dd0dce1c3c35186a90cf6143c1f18465086500c6013800b80161bd4407800080530df400e8000801700042b380130b420a140058299051a055c2238223018d002e17a8001801600043e3852f1736000400587c700521bb4009800304de00b2014c0010016007e01387c68017004c005801f005207c4159800300a22c22014c01f0026002c001802d012e153c01484dd006202742058299109a1aa4324867b071200e41ce82170dcd00e600580290026007c018840b012e000c016809d09ba153c42686a90c9219ec1c4852f06061c7a018c52f0006057419c841516121b6a014c01f0026002c001802d0a5e025c134826f06f60d9200fc0270017004c018800b00721f7433481530c55002e01880130a9e007c238872d006a189c0148b03007a016c20580c7052615c4351860d019206ec00580f6807b007c0188035079e189a00fc54f0ace00c437a8ac30fa200c437a826d0ee206943388069003d00c600981610b420a1401887dd08d61ccc03180908063004c2d0828500620a64205809d00ca1cb41108471045a153c04b85cd0d5e1aa430286490cf6091c1c4816b078a1e92018c0130b420a14032872d0ace025c5618075018e036c3548031175e1e92018c03d079a00c203ac1610e5a140401a879b013e012c198894280cb004c2d0828502c22b8c27c80c7051a222c2a78567012e035c521808d0f4a00cc2ac401f8f2a1bd42a785670026025c11e8ac3094a15a409e86a90ca6019412e824b08c2130c1d780970c9219ec03a84a513fa1b543ca8a2d143e168c16b836b06e2110400f4075877628ea034c01307da019611b815d1746036408b804b0f662ada02dc0130e5a016c216828480b709ac37a40518a5e087201cc28500061f7423582a7026a25e2014c4dd012d000601481610786))) (q (q (ReplayFast.packedGroup 6 0x15e2002c77100021f1c3ca86d50fba0014004872d004a1cf42d080c702e208c415080390f4a001c20584a909ca084c0388615149e23ec35180e901de141c40c8b8a80730254002402586a2002601d80058ee20a1402f82850fba153c3b880010f8e1e5436a8061009e0014063828d0c4e0194150828d034a08b42a7804109ca01c443d86150d460f7409486070c1a2064064823508561674044823304b200e42f08166800b1e9403d8771050a08b42a780010f8e1b5400586270012139414b856b0d5e1aa42fc864900ca00941f6825d08c2130c1b783ad029225c4002816f02d20774105807e80cb1e9400085a70f8d0096005809f02c20092004c0a90011018603d807506320c84313804109de011a02ec46b00aa097c2bd405788d602aa020c07b0685009608b80fb0d3e227c4a18430802f022c4fd400b8ee2002c052803b0dea09b4396400b8ee20a1402f807b00ba031c2ad87710542010407f80570f4a0a141168001002e1f1c3ca8025008a0f641b7843b168221a435e86b50c22171c0648235038a002a02ec0410ee20a1400b862700be015403d807900ba15f4022807f00c2227a02ec5750049015e142877104d21cb4027c0750101010614280170ee202b402f402580ea011a00bc01700021f1c3ee80250fba0bd439e8170805310742728516804b00043e3880f064d005e58780010f8e1f741fe8075034a01ec01480f50032005c1e78023018e009426a82cf0aaa0a4c37a8571077202643548649139100f608b80d901ce010445f4029850a00043e387dd0a9e189c014809d05322032014c7dd00021f1c4ca8028803b0074027403b80f600f458140258002021c0cb8aa505ba02541e94017803201da005c03b04f900260be82210146003c0f640018002009c0048055002e01141cb8009004a015c3d2800b00aa0bbc00b804506b20ec403a843b00ca031c2ad808507da1dec419850300b902160048055002e01142be40658012009402b805505de005c0228001047602442be838d0261017e134872c80bb134c0e8805e802f00041bc84130122029c05c400b801201d405780a08013009400087dd0016019414b8009006a01742a78001146e0d4c1ac87a5002e0f1c033803306190196000802500ca00261e18161001101963ee80250016021422386ad067219b42028b730f4a02c40324085888e1f6419c401584d21b6a000c08500b601d42a28b1f0a9202d4316801500010216042825500162b742384057802e015c03281e500890096005807515c61cb403d8024810b18ac005c075001600b402d80bd0a9208dc0428b1f017e14fa05ec05b163e02d400c80bc8017002c4d48284817f01d424d849703360a0a000c2d1000102f61ad80008177048c00040b993ca000205bc2e900010016002821a816b080c00040b383720002058c18b000102be2488000815b150400040ab847e0002054c4f1000102965c2800081470ad4000404d809a0002050c5b50001025e18b8000812b07ec000409387960002048c2070001015e02b80008117032c000405580aa0002043c6e9000102161c7800081030614000407f83b6000203ec6cb000101ee24f800080ef0f9c000407588da0002037c0f3000101a6284800080cf12740004065895e0002031c7410001016e255800080a31eac000404f83aa0002023cac10001011652a8000807b2b64000403b800a0d8201cc0050b8900c62588000804b22840004023891a0002010c2e30001007e00282da803b12ec000401b891e000200cc1830001005e16f800080270634000400b850a002c37a80a914620002005c347000211b417c872c800b11cc000c013000a00043c687950016163c00c8a7d054e0c8a005c001000a1e343ca80270dca004c001802d0046006a000c013000a002c3e38003005a000400e826f003d002e005802115c20a1401d80270116002c01d8031061e009c04b8ae1050a00840bb801700020094373803909ba10141e4819e8077025c009800b15c20a140108177034a005c00086d5004a1bd418480c7051608bc01d87dd094a10ec01e87a50762011412380470d7619b45af404785de13042ad8001002627344b28503053e04bc0e5853b0336144c55282e6808b00041d88407002d00f60098ae1050a025c00b8309018e08bc145802102ee001441d8033007a1af43028045048d00f60098005107600f42c180010612031c2ad89cd0a060b840048a9f0ef62a940e6894a807b029c550403b8026002c5708285012e005c01286f50612031c117828b0ab61b54010817700021f6435186af0d56183440c86050c6e07d44f482470126129410c84dd08d207bc31c402580162b84142802384de008601a802700262b841428087061e1b6c38f80210e5e163c00c8a7d054e2782010c0170002025c14c8bd68017001400580130f8e000c0168769000209a400e4019802612b41ed400b8046000400c803b00150066011828504d2008c14280250032009c135803902661b6a00cc023050a005c01e80c705420a2c2ad8025045a000439680210dea10ec5a086bd0d7618443368279008e006401f83b1020e2b1a023c005008d00f60118285004a00f4013804f04d61bda027c0130b1e15840998398807b004c0118285004a0014000872d0fba08842b081df00421bd405382b706ce00f4452858308c2) (ReplayFast.packedGroup 5 0x2dc0038037001a0ffc0078a590ded003e00287f900050036002800b006e016c2a480b70006001c00080590f91002e002805b00ea15142a48009000a016c2a483a9016e00b4003800115fa003402483ff000a1f6400586a902d6192402882cf13910036000804280170a640d54007801a26a4002805b00ea15142a48007001329ec24b862d0992011a003c007000a016c2a2852f0002275c2a44007800a016c2a2852f005a009c003800b132a0122003c005001a009c02d85450a5e00b400e8009000e00ac0478048800f0aac00384f706450026002802700110036006800500b6004c037400d800a003c006852f00d6025a007c02700090036002802d001a003c008833f0dee0054137872e802b01b4002401180020014016876904d61bb2007c00d000a02cc031400d800a00b4006802f00090026004802c801b07fc00a86e080170014004c0010275001600489a9000900260048021001a001401a800100ba1f1c142809d052a084c0b980550f2a1b54235800b018e08bc1c085fd0c0218342fb800f0aee1354022821107b2014c1528164801f0a140028035001205cc0008021001a003c3d2805d0f8e027400580c70702180c2d583ed0c69003e0028035001a0a1413780110de900361428005006a00240b9802100021f1c00580c701fe08bc1a28025013e00841428009000a00d40b98213004a002c06380ff02ae005c2ad80230f4a12a41ac803302b215d41f6800d053e00fa006c157004200140058009006a069403a82bf0602040c089800f001a006a019c22f00aa15f426a85230d0e1a4c30686050bf21d2401e4023800a0084012800b018e156c142822f001203fc01a821302e600043e3807500ce00cc5b0843b086617f4123808d06be037c26a800d00d1005e00b80928013008402b8021004a001400480ab000201d402682bd09fe0f4c09340218fba0a14011829700421e9400087c716aa0a143ee80210046001414b803502e61e9400087c70f2a1b5410984a909ca0eb42a7889510b228dc52786a306aa0d7428385050ca220642438823124204ac4484023807600843d287dd050a000400287c7004a0c24063828d004602740028309018e155400089510f8d008e002833900461ecc025809f02c201cc06c845701c9008e002833902c20afc18d84ff08ae049a010c0250fba00e4020801180661564033807500420044011404180020d8a01cc06700ea00e201dc0250fba0a1400087c7000a0c2404d4025804a0a1201cc0210162008a012c6f5000a09bc01a400b80aa000403a823b055609fa004c075015e02ea003c23b05560472002c00b000a11ac02a819d008a)) (q (ReplayFast.packedGroup 2 0x1e9c04c814506b22384333866b0fda0e2c16780510032020c10984a9006100461ff80030a9e2fc414d84e50d461abc35688190bb219b400886e702fe00a4041401187fe0d042a78099028a2ce45f583330ffe114c085801f0d9210fc30c85cf0546279c07c400f8f921e741cf86ec801b001402d800b0a92) (ReplayFast.packedGroup 1 0x500fa001402d80750a8a1524004800d000a016c0058549075202dc0008003000e003c1ff80110dee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375948 : (runProg 6 (evenMask 217) (s2375948,get4 s2375948 0) p2375948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h43 h51 h56 h58 h60 h63 h64 h66 h92 h94 h96 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375948 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u71 Z1167 71),Z2343,Z3568⟩,⟨(R u71 Z370 71),(R Z1495 u94 94),(R Z2567 u58 58),Z3783⟩,⟨(R (R Z647 u69 69) u73 73),Z1845,(R Z2803 u120 120),Z3964⟩,⟨(R u66 Z904 66),Z2135,(R u63 Z3226 63),Z4059⟩⟩,⟨⟨Z141,(R u96 Z1219 96),Z2371,Z3645⟩,⟨Z478,(R u63 Z1566 63),Z2647,Z3868⟩,⟨(R u7 Z710 7),(R u101 Z1901 101),(R (R u56 Z2884 56) u64 64),Z3988⟩,⟨(R (R Z967 u67 67) u81 81),(R (R u43 Z2191 43) u59 59),Z3325,Z4108⟩⟩,⟨⟨Z247,(R u28 Z1299 28),(R u63 (R u43 Z2394 43) 63),Z3694⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z2699 u120 120),Z3897⟩,⟨Z765,Z1958,Z3095,(R Z4012 u51 51)⟩,⟨Z1028,Z2261,Z3390,Z4133⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1389 u92 92) u123 123),Z2486,Z3741⟩,⟨(R Z596 u92 92),(R u66 Z1753 66),(R u56 Z2766 56),Z3943⟩,⟨(R u96 Z803 96),Z2033,(R u121 Z3138 121),Z4036⟩,⟨Z1102,Z2299,Z3506,Z1102⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u71 Z1175 71),Z2347,Z3582⟩,⟨(R u1 Z398 1),Z1505,(R Z2589 u122 122),Z3827⟩,⟨Z665,Z1866,(R (R Z2856 u120 120) u127 127),Z3971⟩,⟨Z908,(R Z2142 u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4079⟩⟩,⟨⟨Z161,(R Z1231 u120 120),Z2375,Z3653⟩,⟨Z482,(R u63 Z1572 63),(R u56 Z2666 56),Z3876⟩,⟨(R u7 Z720 7),(R u37 Z1909 37),(R u57 Z2925 57),Z3993⟩,⟨Z993,Z2223,Z3335,Z4114⟩⟩,⟨⟨(R u66 Z284 66),Z1322,Z2450,Z3710⟩,⟨(R u28 Z549 28),(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3915⟩,⟨Z776,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4018⟩,⟨(R Z1049 u5 5),Z2265,Z3424,Z4138⟩⟩,⟨⟨(R u7 Z338 7),(R u28 Z1396 28),(R u57 Z2497 57),Z3760⟩,⟨Z602,(R u66 Z1758 66),Z2770,Z3949⟩,⟨(R u1 Z830 1),(R Z2060 u120 120),(R (R Z3179 u58 58) u64 64),Z4041⟩,⟨(R Z1124 u94 94),(R u101 Z2320 101),Z3517,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1194,Z2359,Z3596⟩,⟨Z444,Z1509,(R Z2593 u122 122),Z3831⟩,⟨Z691,(R u37 Z1879 37),(R u56 Z2865 56),(R Z3977 u60 60)⟩,⟨Z917,Z2154,(R u96 Z3306 96),Z4091⟩⟩,⟨⟨(R u66 Z181 66),(R u57 Z1248 57),Z2380,Z3661⟩,⟨(R u66 Z486 66),(R u96 Z1584 96),Z2681,Z3880⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨(R Z1017 u92 92),(R u43 Z2228 43),Z3351,Z4120⟩⟩,⟨⟨(R u66 Z290 66),(R (R Z1339 u94 94) u122 122),(R Z2460 u64 64),Z3716⟩,⟨(R u28 Z563 28),Z1723,(R u101 Z2740 101),Z3927⟩,⟨(R u96 Z790 96),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4024⟩,⟨(R (R Z1070 u69 69) u81 81),Z2269,Z3443,Z4151⟩⟩,⟨⟨Z360,(R (R (R u28 Z1419 28) u32 32) u60 60),(R u121 Z2525 121),Z3764⟩,⟨Z612,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2786,Z3954⟩,⟨Z873,(R u57 Z2070 57),(R Z3183 u58 58),(R Z4047 u60 60)⟩,⟨(R u7 Z1139 7),Z2332,Z3525,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1203 u32 32),Z2367,Z3632⟩,⟨Z453,Z1519,(R Z2642 u123 123),Z3837⟩,⟨(R Z702 u94 94),(R u101 Z1891 101),(R u56 Z2878 56),Z3982⟩,⟨Z952,(R Z2167 u122 122),Z3318,Z4103⟩⟩,⟨⟨Z185,(R u121 Z1268 121),(R u63 Z2385 63),Z3670⟩,⟨(R u43 Z503 43),(R u96 Z1641 96),Z2688,Z3884⟩,⟨(R u71 Z748 71),(R u101 Z1938 101),(R u121 Z2942 121),Z4007⟩,⟨(R Z1022 u92 92),Z2236,Z3384,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1367 u59 59),Z2474,Z3722⟩,⟨Z581,(R Z1734 u2 2),Z2758,Z3939⟩,⟨Z797,(R u56 Z2028 56),(R u63 (R u57 Z3117 57) 63),(R Z4029 u51 51)⟩,⟨Z1077,Z2276,Z3458,(R (R Z4159 u51 51) u60 60)⟩⟩,⟨⟨(R u71 Z365 71),Z1470,(R Z2562 u58 58),Z3776⟩,⟨(R Z625 u5 5),Z1839,Z2798,Z3960⟩,⟨Z882,(R u121 Z2096 121),(R (R Z3206 u94 94) u122 122),Z4054⟩,⟨(R u71 Z1158 71),Z2339,Z3534,(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u71 Z1169 71),Z2344,Z3569⟩,⟨Z386,(R Z1496 u94 94),Z2568,Z3801⟩,⟨(R (R Z651 u69 69) u73 73),Z1846,Z2806,Z3966⟩,⟨Z905,(R Z2138 u58 58),(R u63 Z3231 63),(R Z4060 u51 51)⟩⟩,⟨⟨Z158,Z1220,Z2372,Z3649⟩,⟨Z479,(R u63 Z1568 63),(R u56 Z2659 56),Z3873⟩,⟨(R u7 Z713 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u56 Z2885 56) u64 64),Z3989⟩,⟨(R (R Z969 u67 67) u81 81),(R (R u43 Z2193 43) u59 59),Z3327,(R Z4109 u51 51)⟩⟩,⟨⟨Z261,(R u28 Z1300 28),(R u63 (R u43 Z2401 43) 63),Z3696⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2700,Z3899⟩,⟨Z769,(R u37 (R u7 Z1962 7) 37),(R (R Z3099 u122 122) u123 123),(R Z4014 u60 60)⟩,⟨Z1030,Z2262,Z3394,Z4134⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1390 u92 92) u123 123),Z2487,Z3756⟩,⟨(R Z597 u92 92),(R u66 Z1754 66),(R u56 Z2767 56),Z3944⟩,⟨(R u96 Z804 96),Z2048,(R u121 Z3149 121),Z4038⟩,⟨Z1114,(R u101 Z2304 101),Z3509,Z1114⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1182,Z2348,Z3583⟩,⟨Z410,Z1506,Z2590,Z3828⟩,⟨Z675,Z1867,(R u56 Z2860 56),Z3973⟩,⟨(R u66 Z909 66),(R Z2143 u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4082⟩⟩,⟨⟨(R Z164 u2 2),Z1235,Z2377,Z3654⟩,⟨(R u66 Z483 66),(R u96 Z1580 96),Z2675,Z3877⟩,⟨(R u7 Z722 7),(R u37 Z1912 37),(R u57 Z2926 57),(R Z3994 u51 51)⟩,⟨Z997,(R u43 Z2224 43),Z3337,Z4115⟩⟩,⟨⟨Z287,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2456 u64 64),Z3712⟩,⟨(R u28 Z552 28),(R u37 (R u1 Z1677 1) 37),(R u101 Z2732 101),Z3918⟩,⟨(R Z779 u32 32),(R u101 (R u71 Z1988 71) 101),(R (R Z3104 u92 92) u122 122),Z4020⟩,⟨Z1051,Z2266,Z3433,Z4147⟩⟩,⟨⟨(R u7 Z339 7),(R u28 Z1397 28),(R Z2511 u51 51),Z3761⟩,⟨Z605,Z1765,Z2771,Z3950⟩,⟨Z864,(R Z2061 u120 120),(R (R Z3180 u58 58) u64 64),Z4043⟩,⟨(R Z1126 u94 94),(R u101 Z2322 101),Z3519,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u56 Z1195 56),Z2361,Z3604⟩,⟨Z446,Z1510,Z2624,Z3832⟩,⟨(R Z699 u94 94),(R u37 Z1880 37),(R u56 Z2869 56),Z3978⟩,⟨(R Z940 u51 51),Z2156,(R u96 Z3309 96),(R Z4093 u51 51)⟩⟩,⟨⟨(R u66 Z182 66),(R u57 Z1251 57),Z2381,Z3663⟩,⟨Z493,(R u96 Z1585 96),Z2682,Z3881⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),(R u121 Z2939 121),Z4000⟩,⟨(R Z1018 u92 92),(R u43 Z2230 43),Z3372,Z4121⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2461 u64 64),Z3718⟩,⟨Z568,Z1724,Z2748,(R Z3929 u51 51)⟩,⟨(R u96 Z794 96),Z2011,(R u57 Z3111 57),Z4025⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2270 u107 107),Z3445,(R Z4153 u51 51)⟩⟩,⟨⟨(R u71 Z361 71),Z1447,Z2541,Z3769⟩,⟨Z618,Z1818,Z2788,(R Z3955 u51 51)⟩,⟨Z875,(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64),Z4048⟩,⟨(R u7 Z1141 7),Z2333,Z3528,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1209,Z2368,Z3635⟩,⟨Z456,Z1520,(R Z2644 u123 123),Z3854⟩,⟨(R Z703 u94 94),(R u101 Z1892 101),(R (R u56 Z2880 56) u64 64),Z3983⟩,⟨Z961,(R Z2168 u122 122),Z3319,Z4104⟩⟩,⟨⟨Z186,(R u121 Z1274 121),(R u63 (R u43 Z2388 43) 63),Z3674⟩,⟨(R u43 Z509 43),(R u96 Z1642 96),Z2689,Z3885⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),(R u121 Z2943 121),Z4008⟩,⟨Z1023,Z2238,Z3385,(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),Z1379,Z2478,Z3724⟩,⟨Z585,(R Z1735 u2 2),Z2760,Z3940⟩,⟨(R u96 Z798 96),Z2029,(R u63 (R u57 Z3118 57) 63),(R Z4031 u60 60)⟩,⟨Z1082,(R u37 Z2281 37),Z3469,(R Z4160 u51 51)⟩⟩,⟨⟨(R u71 Z366 71),Z1472,(R Z2563 u58 58),Z3778⟩,⟨Z628,Z1842,Z2799,Z3961⟩,⟨Z901,(R (R (R Z2112 u73 73) u97 97) u107 107),(R (R Z3207 u94 94) u122 122),Z4055⟩,⟨(R u71 Z1161 71),Z2340,Z3546,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u71 Z1172 71),Z2345,Z3570⟩,⟨(R u1 Z389 1),(R Z1497 u94 94),Z2580,Z3823⟩,⟨Z652,Z1849,(R u63 (R u56 Z2808 56) 63),Z3968⟩,⟨(R u66 Z906 66),(R Z2140 u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨Z159,(R u96 Z1222 96),Z2373,Z3651⟩,⟨(R u66 Z480 66),(R u63 Z1569 63),(R u56 Z2660 56),Z3874⟩,⟨(R u7 Z714 7),Z1905,(R u57 Z2923 57),Z3990⟩,⟨Z970,(R (R u43 Z2194 43) u59 59),Z3328,(R Z4111 u60 60)⟩⟩,⟨⟨Z267,(R u28 Z1302 28),(R (R Z2434 u107 107) u127 127),Z3707⟩,⟨Z546,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u37 Z2712 37),Z3903⟩,⟨Z771,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4015⟩,⟨Z1032,Z2263,Z3399,(R Z4135 u51 51)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1391 u92 92) u123 123),Z2488,Z3758⟩,⟨(R Z598 u92 92),Z1755,(R u56 Z2768 56),Z3946⟩,⟨Z806,Z2052,(R u121 Z3150 121),Z4039⟩,⟨Z1115,(R u101 Z2311 101),Z3514,Z1115⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u56 Z1186 56),Z2349,Z3589⟩,⟨Z440,Z1507,(R Z2591 u122 122),Z3829⟩,⟨Z678,Z1870,(R u56 Z2862 56),Z3974⟩,⟨(R u66 Z910 66),Z2144,Z3302,Z4085⟩⟩,⟨⟨(R u66 Z178 66),(R u57 Z1239 57),Z2378,Z3656⟩,⟨(R u66 Z484 66),(R u96 Z1581 96),Z2676,Z3878⟩,⟨(R u7 Z723 7),Z1931,(R u57 Z2927 57),(R Z3996 u60 60)⟩,⟨Z1002,(R u43 Z2225 43),Z3339,Z4118⟩⟩,⟨⟨Z288,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2458 u64 64),Z3713⟩,⟨(R u28 Z558 28),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z3921⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),Z3105,Z4022⟩,⟨Z1053,Z2267,Z3439,(R Z4148 u51 51)⟩⟩,⟨⟨(R u7 Z341 7),(R u28 Z1402 28),(R u121 Z2516 121),Z3762⟩,⟨Z606,(R Z1788 u51 51),Z2772,Z3951⟩,⟨Z868,Z2064,(R (R Z3181 u58 58) u64 64),Z4044⟩,⟨(R Z1128 u94 94),Z2329,Z3521,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u56 Z1198 56),Z2362,Z3613⟩,⟨Z450,Z1517,Z2639,Z3833⟩,⟨Z700,(R u37 (R Z1888 u5 5) 37),(R u56 Z2871 56),Z3980⟩,⟨Z948,(R Z2164 u122 122),(R (R Z3311 u120 120) u127 127),(R Z4097 u60 60)⟩⟩,⟨⟨(R u66 Z183 66),(R u57 Z1253 57),Z2382,Z3665⟩,⟨(R u43 Z497 43),Z1590,Z2683,Z3882⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),(R u121 Z2940 121),Z4001⟩,⟨(R Z1020 u92 92),(R u43 Z2232 43),Z3373,(R Z4122 u51 51)⟩⟩,⟨⟨(R u7 Z315 7),Z1341,Z2472,Z3719⟩,⟨Z573,Z1726,Z2753,(R Z3933 u60 60)⟩,⟨Z795,(R u56 Z2023 56),(R u57 Z3112 57),Z4027⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2271 u107 107),Z3449,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z362 71),Z1461,Z2551,Z3774⟩,⟨(R Z621 u5 5),Z1819,Z2796,(R Z3957 u60 60)⟩,⟨Z877,(R u57 (R u43 Z2076 43) 57),Z3198,Z4051⟩,⟨(R u7 Z1145 7),Z2335,Z3530,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1210 96),Z2369,Z3641⟩,⟨Z459,(R Z1521 u32 32),(R Z2645 u123 123),Z3861⟩,⟨(R Z704 u94 94),(R u101 Z1895 101),(R (R u56 Z2881 56) u64 64),Z3985⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2169 u122 122),Z3321,Z4105⟩⟩,⟨⟨Z187,Z1288,(R u43 Z2389 43),Z3689⟩,⟨Z514,(R u96 Z1652 96),Z2693,Z3886⟩,⟨Z758,(R u101 Z1940 101),(R u121 Z2944 121),Z4010⟩,⟨Z1025,Z2241,Z3386,Z4128⟩⟩,⟨⟨(R u71 Z321 71),Z1381,Z2484,Z3733⟩,⟨(R Z593 u92 92),Z1750,(R u56 Z2764 56),Z3941⟩,⟨(R u96 Z800 96),(R u56 Z2030 56),(R u121 Z3136 121),Z4032⟩,⟨Z1098,(R u37 Z2291 37),Z3472,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z367 71),Z1487,(R Z2565 u58 58),Z3780⟩,⟨Z635,Z1843,(R Z2800 u120 120),Z3962⟩,⟨(R u66 Z902 66),Z2117,(R (R Z3209 u94 94) u122 122),Z4056⟩,⟨(R u71 Z1163 71),Z2341,Z3563,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u71 Z1174 71),Z2346,Z3572⟩,⟨(R u1 Z392 1),(R Z1498 u94 94),(R Z2588 u122 122),Z3826⟩,⟨Z656,Z1853,(R u63 (R u56 Z2815 56) 63),Z3970⟩,⟨(R u66 Z907 66),(R Z2141 u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4063⟩⟩,⟨⟨Z160,(R u96 Z1225 96),Z2374,Z3652⟩,⟨(R u66 Z481 66),(R u63 Z1571 63),Z2663,Z3875⟩,⟨(R u7 Z719 7),(R u37 Z1906 37),(R u57 Z2924 57),Z3992⟩,⟨(R u28 Z981 28),(R (R u43 Z2195 43) u59 59),Z3333,Z4112⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R Z1313 u58 58),Z2435,Z3708⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),Z2722,Z3905⟩,⟨Z773,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4017⟩,⟨(R Z1046 u5 5),Z2264,Z3410,(R Z4137 u60 60)⟩⟩,⟨⟨Z334,(R (R Z1392 u92 92) u123 123),(R u57 Z2493 57),Z3759⟩,⟨Z599,(R u66 Z1757 66),(R u56 Z2769 56),Z3948⟩,⟨(R u1 Z823 1),(R Z2058 u120 120),Z3158,Z4040⟩,⟨(R Z1123 u94 94),(R u101 Z2317 101),Z3515,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u56 Z1189 56),Z2358,Z3593⟩,⟨Z443,Z1508,(R Z2592 u122 122),Z3830⟩,⟨Z685,(R u37 Z1873 37),(R u56 Z2863 56),(R Z3975 u51 51)⟩,⟨(R Z912 u81 81),Z2145,(R u96 Z3303 96),Z4089⟩⟩,⟨⟨(R u66 Z179 66),(R u57 Z1242 57),Z2379,Z3658⟩,⟨Z485,(R u96 Z1582 96),Z2677,Z3879⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),(R u57 Z2928 57),Z3997⟩,⟨Z1012,(R u43 Z2227 43),Z3341,Z4119⟩⟩,⟨⟨Z289,(R (R Z1338 u92 92) u122 122),(R Z2459 u64 64),Z3715⟩,⟨(R u28 Z560 28),Z1712,(R u101 Z2738 101),Z3925⟩,⟨(R u96 Z787 96),(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3106 57) 63),Z4023⟩,⟨Z1058,Z2268,Z3441,(R Z4150 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),(R u28 Z1408 28),(R u121 Z2519 121),Z3763⟩,⟨Z609,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2784,Z3953⟩,⟨Z869,(R u57 (R u43 Z2067 43) 57),(R Z3182 u64 64),(R Z4045 u51 51)⟩,⟨(R u7 Z1137 7),Z2330,Z3524,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u56 Z1201 56),Z2365,Z3620⟩,⟨Z452,Z1518,(R Z2641 u123 123),Z3835⟩,⟨(R Z701 u94 94),(R u101 Z1889 101),(R u56 Z2875 56),Z3981⟩,⟨Z950,(R Z2166 u122 122),Z3317,Z4099⟩⟩,⟨⟨Z184,(R u121 Z1265 121),(R u43 Z2383 43),Z3668⟩,⟨(R u43 Z500 43),(R Z1605 u127 127),Z2687,Z3883⟩,⟨(R u71 Z746 71),(R u101 Z1937 101),(R u121 Z2941 121),Z4005⟩,⟨(R Z1021 u92 92),Z2234,Z3382,(R Z4123 u51 51)⟩⟩,⟨⟨(R u7 Z316 7),(R u28 Z1347 28),Z2473,Z3721⟩,⟨Z579,Z1729,(R u56 Z2754 56),Z3935⟩,⟨(R u96 Z796 96),(R u56 Z2025 56),(R u63 (R u57 Z3116 57) 63),Z4028⟩,⟨Z1076,(R Z2274 u107 107),Z3454,Z4156⟩⟩,⟨⟨(R u71 Z363 71),Z1469,Z2560,Z3775⟩,⟨(R Z623 u5 5),Z1831,Z2797,Z3958⟩,⟨Z879,(R u57 (R u43 Z2080 43) 57),(R Z3205 u122 122),Z4053⟩,⟨(R u7 Z1149 7),Z2336,Z3531,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1213 96),Z2370,Z3644⟩,⟨(R u66 Z477 66),Z1553,(R Z2646 u123 123),Z3866⟩,⟨Z705,(R u101 Z1896 101),(R (R u56 Z2883 56) u64 64),Z3987⟩,⟨(R (R Z966 u67 67) u81 81),(R u43 Z2188 43),Z3322,Z4107⟩⟩,⟨⟨(R Z192 u67 67),Z1294,(R u63 Z2392 63),Z3691⟩,⟨Z525,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z2696 u120 120),Z3895⟩,⟨Z762,(R u101 Z1941 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4011⟩,⟨Z1027,Z2260,Z3388,Z4129⟩⟩,⟨⟨(R u71 Z322 71),Z1384,Z2485,Z3739⟩,⟨(R Z595 u92 92),Z1752,(R u56 Z2765 56),Z3942⟩,⟨(R u96 Z801 96),(R u56 Z2031 56),(R u121 Z3137 121),Z4034⟩,⟨Z1099,(R u37 Z2294 37),Z3505,Z1099⟩⟩,⟨⟨(R u71 Z368 71),(R Z1494 u94 94),(R Z2566 u58 58),Z3782⟩,⟨Z641,Z1844,(R Z2802 u120 120),Z3963⟩,⟨Z903,Z2126,(R (R Z3210 u94 94) u122 122),Z4058⟩,⟨(R u71 Z1165 71),Z2342,Z3566,(R u71 Z1165 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375948 ok2375948)
