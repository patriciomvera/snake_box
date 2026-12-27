import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (lf 11476983971) (lf 12175328519692063703106) (lf 62129856929839)) (node (node (lf 253959) (lf 94568469331996) (lf 253959) (lf 253959)) (lf 7449485359) (lf 1531270608053633044) (lf 69826975096895)) (node (node (lf 30238247673875) (lf 109964048269376) (lf 30238247673875) (lf 30238247673875)) (lf 104465886920854) (lf 15101304989) (lf 3277089)) (node (node (lf 990879889489084556) (lf 14228111444) (lf 990879889489084556) (lf 990879889489084556)) (lf 1597507) (lf 108203214755541699262988326) (lf 3473749))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 15906611405) (lf 62129722499121)) (node (node (lf 3288473609) (lf 10470015004) (lf 3288473609) (lf 3288473609)) (lf 62125695688749) (lf 119311441649815) (lf 1157561459784024256)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (lf 4228341803) (lf 1843297) (lf 3391797)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 97926681079912863791333380) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (lf 15637733541) (lf 62128917192781) (lf 974899)) (node (node (lf 1543675923) (lf 11543756844) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 136903762043033) (lf 3383707)) (node (node (lf 88520954929301) (lf 13422420040) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956087) (lf 9445746397716005191840) (lf 3350935)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 136904835899593) (lf 3408231))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664867) (lf 8855378520966094717072) (lf 206716307161192)) (node (node (lf 46730922074117) (lf 12885426234) (lf 46730922074117) (lf 46730922074117)) (lf 3959840787) (lf 6241869907) (lf 3211543)) (node (node (lf 10404224882845128286226) (lf 15301640271) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362592289) (lf 13134568226422340206660) (lf 3457353)) (node (lf 123708011454621) (lf 119310502125765) (lf 62129722662957) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 6778298403) (lf 5436448837) (lf 69826438324327)) (node (node (lf 1302673) (lf 10469531676) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 120960776315076) (lf 1720444884563509310)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 14832738461) (lf 3309861)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 811075) (lf 130857454854342) (lf 3408215))) (node (node (node (lf 11074084997) (lf 12885426183) (lf 11074084997) (lf 11074084997)) (lf 10846928735012479320070) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 5436219409) (lf 11543273516) (lf 5436219409) (lf 5436219409)) (lf 62126769446929) (lf 118761685827734) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 15033172035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362559533) (lf 53332555735073) (lf 3359031)) (node (node (lf 14966841503) (lf 16107159664) (lf 14966841503) (lf 14966841503)) (lf 117111478853765) (lf 66528037642313) (lf 3473761))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 15637815461) (lf 62127843385361) (lf 1666396739890462770)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 16174817457) (lf 136903762026697) (lf 3260681)) (node (node (lf 119307817394327) (lf 123158724870216) (lf 119307817394327) (lf 119307817394327)) (lf 69823216705591) (lf 6913040483) (lf 3506497)) (node (lf 87046200935750735069642768) (lf 8486430125394151096454) (lf 16175145161) (lf 3359083))) (node (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 3288703013) (lf 5704933395) (lf 206716307046456)) (node (node (lf 86321931657363) (lf 647226) (lf 86321931657363) (lf 86321931657363)) (lf 3825508373) (lf 53332555817045) (lf 3375385)) (node (node (lf 10604478619) (lf 16107044943) (lf 10604478619) (lf 10604478619)) (lf 4362543153) (lf 130307497435301) (lf 3244363)) (node (lf 123708011454609) (lf 128107668906181) (lf 16175177957) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 10773348923200854310916) (lf 7315497029) (lf 132507192058031)) (node (node (lf 1433735) (lf 13892812828) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 990910679573102740) (lf 17249018081)) (node (node (lf 84023517438318590189256710) (lf 131954281152576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639543) (lf 69825498701911) (lf 3326247)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 1071984270166769830) (lf 3539287))) (node (node (node (lf 13221601413) (lf 1597575) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 909391) (lf 141303419363561)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 119311441764553) (lf 3293443)) (node (node (lf 31338296188951) (lf 15435874371) (lf 31338296188951) (lf 31338296188951)) (lf 3959791645) (lf 1585320401323032608) (lf 3359035)) (node (lf 35736342749209) (lf 125908377182341) (lf 15638257893) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 16107044871) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881714614408) (lf 123709085556937) (lf 8121147447)) (node (node (lf 1677893651) (lf 116560447045686) (lf 1677893651) (lf 1677893651)) (lf 450611) (lf 123709622395033) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216672799) (lf 6913024035) (lf 3195205)) (node (lf 123705863954589) (lf 40136939708425) (lf 7449960547) (lf 3309933))) (node (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (lf 130303739076749) (lf 102157552558725185994768402) (lf 17181909208)) (node (node (lf 117108525703317) (lf 15033172026) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680279) (lf 53332555767837) (lf 3490073)) (node (node (lf 51129505521691) (lf 1032271) (lf 51129505521691) (lf 51129505521691)) (lf 141300197744801) (lf 127558718357668) (lf 3178833)) (node (lf 1335331) (lf 128107668906121) (lf 132507057627309) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 10469212167) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185285) (lf 15906513101) (lf 1974385)) (node (node (lf 927837191354318982) (lf 125354795368476) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 12618104422856248672326) (lf 17248821441)) (node (node (lf 118207768879251) (lf 13423370312) (lf 118207768879251) (lf 118207768879251)) (lf 4362543129) (lf 105784551419033653416149022) (lf 3244337)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 66527500755045) (lf 3277149))) (node (node (node (lf 7231862348606289805445) (lf 1105999) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 1958095) (lf 9445818464106941382832)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 136904298930391) (lf 3449251)) (node (node (lf 10330428900450345598996) (lf 16643981379) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 368669) (lf 141302345441441) (lf 3277117)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 16712016103) (lf 3424613))) (node (node (node (lf 10268778629) (lf 1032199) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 123709085524113) (lf 7986798679)) (node (node (lf 5704425491) (lf 126456051843126) (lf 5704425491) (lf 5704425491)) (lf 3959873587) (lf 8265118743802991411352) (lf 3358995)) (node (node (lf 972865490711117960) (lf 14362001487) (lf 972865490711117960) (lf 972865490711117960)) (lf 105565935485086) (lf 59930162520101) (lf 3342663)) (node (lf 88521223381137) (lf 12101424440460528091144) (lf 62129722712165) (lf 3342703))) (node (node (node (lf 918820095555379332) (lf 126454038577176) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062944631225090188) (lf 46734814781461) (lf 2105565)) (node (node (lf 954846693886673028) (lf 16643981370) (lf 954846693886673028) (lf 954846693886673028)) (lf 93696104703966975552176150) (lf 123709890928845) (lf 3277083)) (node (node (lf 121506840682637) (lf 125358553464916) (lf 121506840682637) (lf 121506840682637)) (lf 140750441922720) (lf 57731273482311) (lf 3342675)) (node (lf 6644097059) (lf 8560262138234951729288) (lf 1080994217999302828) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 93469629776035) (lf 1679555) (lf 69826572574823)) (node (node (lf 385055) (lf 100066027552796) (lf 385055) (lf 385055)) (lf 4228243499) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 12885549120) (lf 47830433718291) (lf 47830433718291)) (lf 12752183462) (lf 14832804045) (lf 3359011)) (node (node (lf 990878240020267148) (lf 123159664394326) (lf 990878240020267148) (lf 990878240020267148)) (lf 565315) (lf 108203214782563847118569510) (lf 3490133))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (lf 30239724199971) (lf 14832738445) (lf 62129454063665)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (lf 62126769446959) (lf 122060287959238) (lf 3162371)) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 53332690051153) (lf 3473717)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 66528037642341) (lf 3375457))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 11879637129) (lf 53331750395921) (lf 811091)) (node (node (lf 1812111379) (lf 12214288438) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 123709622493385) (lf 3178761)) (node (node (lf 84122774184073) (lf 13893173320) (lf 84122774184073) (lf 84122774184073)) (lf 69823350956079) (lf 9445746397716005126304) (lf 3375425)) (node (lf 53330676293657) (lf 98531217821735768159698950) (lf 16712016101) (lf 3424615))) (node (node (node (lf 13490069641) (lf 10201022488) (lf 13490069641) (lf 13490069641)) (lf 11678343330) (lf 8855446076609906966672) (lf 1693419988264484920)) (node (node (lf 5704458261) (lf 548922) (lf 5704458261) (lf 5704458261)) (lf 3825623061) (lf 6376087579) (lf 3227927)) (node (node (lf 10404368998033204142098) (lf 15302516836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356228145) (lf 13134568226422340206628) (lf 3490121)) (node (lf 106113677861009) (lf 128107668906183) (lf 62129722466349) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 3020201989) (lf 6241787981) (lf 69826438324271)) (node (node (lf 1433745) (lf 13087506460) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 120960776315028) (lf 1720444884026638398)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 1826911) (lf 3211559)) (node (node (lf 6375612447) (lf 136353804124246) (lf 6375612447) (lf 6375612447)) (lf 1614019) (lf 130857454854310) (lf 3424599))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 663631) (lf 13577312605488242360368)) (node (node (lf 9731940489) (lf 13087637548) (lf 9731940489) (lf 9731940489)) (lf 11215908654132681342992) (lf 999917878962077846) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362559517) (lf 1585320401457348688) (lf 3424567)) (node (node (lf 1318945) (lf 16644030584) (lf 1318945) (lf 1318945)) (lf 125907571875973) (lf 132506789404901) (lf 3490145))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 15637717129) (lf 62128917192721) (lf 8523817079)) (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 16174686353) (lf 119311307448473) (lf 3326217)) (node (node (lf 119307280507017) (lf 125357748158536) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705583) (lf 7181475939) (lf 3522881)) (node (lf 87046201075363972919820304) (lf 8486466157489704943750) (lf 16712016073) (lf 3391851))) (node (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 59926672416805) (lf 6107619411) (lf 141303956185305)) (node (node (lf 117108257235091) (lf 1695802) (lf 117108257235091) (lf 117108257235091)) (lf 303125) (lf 53332555816989) (lf 3408153)) (node (node (lf 10604470418) (lf 16107823216) (lf 10604470418) (lf 10604470418)) (lf 35737953509409) (lf 129757943210180) (lf 3260747)) (node (lf 8264866511433774596240) (lf 119310502109321) (lf 132507057823917) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 11611185315) (lf 7315628109) (lf 131957436235982)) (node (node (lf 1433759) (lf 116558702215196) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 1761367) (lf 17249018049)) (node (node (lf 84023517546408279781031942) (lf 136352327729216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953558553) (lf 69825498701855) (lf 3244331)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 55530505183301) (lf 130857387475110) (lf 3359067))) (node (node (node (lf 11074183301) (lf 13422362631) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 1712335) (lf 9445818464107210014896)) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 136903762043093) (lf 3326211)) (node (node (lf 18143619751945) (lf 15436636262) (lf 18143619751945) (lf 18143619751945)) (lf 532525) (lf 141302345474257) (lf 3440955)) (node (lf 53328528793625) (lf 8412670172896167502018) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 9739988966106397196292) (lf 16107233392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127554490237064) (lf 132505178579145) (lf 8523800679)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 483379) (lf 136904298930329) (lf 3260687)) (node (node (lf 972865490711134356) (lf 13422805064) (lf 972865490711134356) (lf 972865490711134356)) (lf 96111964126363120197550110) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 106113677910169) (lf 44535120453641) (lf 7449960491) (lf 3211631))) (node (node (node (lf 95118293049477) (lf 117657945423896) (lf 95118293049477) (lf 95118293049477)) (lf 792728653582860428) (lf 1744981) (lf 16712007896)) (node (node (lf 117108257235077) (lf 15301640250) (lf 117108257235077) (lf 117108257235077)) (lf 93694038668630720082395158) (lf 53332555702301) (lf 3522841)) (node (node (lf 6241394717) (lf 1695870) (lf 6241394717) (lf 6241394717)) (lf 141300197630113) (lf 129757741613220) (lf 3342673)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 15906676941) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 15369347237) (lf 14832738501) (lf 62129856946257)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 12618104422856248672278) (lf 141303956250817)) (node (node (lf 100615985504407) (lf 1695811) (lf 100615985504407) (lf 100615985504407)) (lf 8120705081) (lf 105785658223678075989245982) (lf 3309873)) (node (node (lf 12819112095) (lf 131956697071716) (lf 12819112095) (lf 12819112095)) (lf 46734412128261) (lf 57731273498697) (lf 3162463))) (node (node (node (lf 1105927) (lf 1695879) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 12953460909) (lf 123709622509721) (lf 3482023)) (node (node (lf 10330428896601853558792) (lf 16644595832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1423172670513840156) (lf 141302345375905) (lf 3309885)) (node (lf 53328528777233) (lf 1630279) (lf 15638257865) (lf 3457381))) (node (node (node (lf 110511187370117) (lf 1106046) (lf 110511187370117) (lf 110511187370117)) (lf 58827831877675) (lf 132505178546321) (lf 7986798647)) (node (node (lf 1946361877) (lf 131953610063926) (lf 1946361877) (lf 1946361877)) (lf 3691405347) (lf 9150593986187843141784) (lf 3391763)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 105015575691422) (lf 55531981545509) (lf 3375433)) (node (lf 106113677893785) (lf 12101532526851584983048) (lf 62129722712109) (lf 3375473))) (node (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693858444) (lf 51132995510293) (lf 1941725)) (node (node (lf 954848892909928580) (lf 1032250) (lf 954848892909928580) (lf 954848892909928580)) (lf 93696104730989123407757334) (lf 15101305045) (lf 3522845)) (node (node (lf 720662262378037388) (lf 126458065109076) (lf 720662262378037388) (lf 720662262378037388)) (lf 1153027620231053472) (lf 61029808136231) (lf 3375445)) (node (lf 87650737709102135901454371) (lf 8560262142083443769480) (lf 1957999) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 13826097346) (lf 62129856897071)) (node (node (lf 9961593105864873607174) (lf 10469457948) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 1531274456545656852) (lf 1720444884563640414)) (node (node (lf 30238650343447) (lf 13893107776) (lf 30238650343447) (lf 30238650343447)) (lf 12752183446) (lf 121510330736797) (lf 3457315)) (node (node (lf 990879889489035404) (lf 125358687682646) (lf 990879889489035404) (lf 990879889489035404)) (lf 581699) (lf 108203214782563297027211302) (lf 3539285))) (node (node (node (lf 4630814725) (lf 475143) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 3288604689) (lf 11543199788) (lf 3288604689) (lf 3288604689)) (lf 62126769446957) (lf 999917878962077846) (lf 3187075)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 11584834533905444192282) (lf 53332690051105) (lf 3506485)) (node (node (lf 12819095703) (lf 15436071014) (lf 12819095703) (lf 12819095703)) (lf 125907840344261) (lf 62129454227529) (lf 3408225))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 15637733513) (lf 62128917192777) (lf 811059)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 136904298930389) (lf 3211529)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956063) (lf 9445746397715736690848) (lf 3440961)) (node (lf 53330676293649) (lf 127008023060679) (lf 15638241481) (lf 3457383))) (node (node (node (lf 13490135177) (lf 105563317338136) (lf 13490135177) (lf 13490135177)) (lf 1417261) (lf 5839167571) (lf 206716307161144)) (node (node (lf 5704491029) (lf 1597498) (lf 5704491029) (lf 5704491029)) (lf 417829) (lf 12765570287955625000986) (lf 3277079)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356228129) (lf 13134550210374361710628) (lf 3162443)) (node (lf 123705863905425) (lf 119310502125705) (lf 59930162339885) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 6778363941) (lf 7315529805) (lf 69826438291503)) (node (node (lf 1695889) (lf 109961632350236) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 118761551593620) (lf 14093884494345342271550)) (node (node (lf 47832447049751) (lf 125357211287616) (lf 47832447049751) (lf 47832447049751)) (lf 4362543159) (lf 53332690034775) (lf 3227943)) (node (node (lf 2080595991) (lf 14362329174) (lf 2080595991) (lf 2080595991)) (lf 1630403) (lf 1071984270166769830) (lf 3473751))) (node (node (node (lf 10000375941) (lf 1597447) (lf 10000375941) (lf 10000375941)) (lf 12282290339) (lf 647239) (lf 13577312604388730732592)) (node (node (lf 10805715085) (lf 109962706092076) (lf 10805715085) (lf 10805715085)) (lf 11216124826914795126800) (lf 122060220711062) (lf 3260675)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 483373) (lf 1585320401457348640) (lf 3506487)) (node (lf 18144022470681) (lf 125908377247941) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 96768164659336) (lf 101553310987325458780586000) (lf 8121147495)) (node (node (lf 84672462880915) (lf 12214460470) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607889) (lf 136903762026649) (lf 3162383)) (node (node (lf 119307280490633) (lf 126457259802696) (lf 119307280490633) (lf 119307280490633)) (lf 69823216705567) (lf 6778806307) (lf 3547567)) (node (lf 88521357631641) (lf 1646665) (lf 9150666052579048063176) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 5839151123) (lf 140754200363224)) (node (node (lf 117108525670547) (lf 14227767354) (lf 117108525670547) (lf 117108525670547)) (lf 1387139474911428628) (lf 51133398294557) (lf 3424537)) (node (node (lf 1286173) (lf 16643981391) (lf 1286173) (lf 1286173)) (lf 11806208975238511067168) (lf 129757943210148) (lf 3293515)) (node (lf 8265006124671624773776) (lf 128106595131529) (lf 16175177933) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 15369281699) (lf 14027432133) (lf 131957436039342)) (node (node (lf 1695903) (lf 117658213859356) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 52232641470487) (lf 17248952545)) (node (node (lf 87421443301523) (lf 12885934144) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023607) (lf 69825364451415) (lf 3309867)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55531042054213) (lf 1908841) (lf 3391835))) (node (node (node (lf 13221666949) (lf 13422878792) (lf 13221666949) (lf 13221666949)) (lf 15503646887) (lf 1695943) (lf 8892402629997261095088)) (node (node (lf 14026940553) (lf 117659287601196) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 119311441764505) (lf 3350935)) (node (node (lf 31338296188937) (lf 16107044931) (lf 31338296188937) (lf 31338296188937)) (lf 532509) (lf 141302345441489) (lf 3522875)) (node (lf 53330676293663) (lf 7822338331541218279556) (lf 16175145191) (lf 3375461))) (node (node (node (lf 9740205138888510980100) (lf 16643981319) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127555161342088) (lf 132506252353741) (lf 8523800663)) (node (node (lf 1946329107) (lf 123157516910646) (lf 1946329107) (lf 1946329107)) (lf 417827) (lf 136903761928345) (lf 3293455)) (node (node (lf 972861642219094152) (lf 14227767375) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691372719) (lf 1876069) (lf 3227975)) (node (lf 123705863954585) (lf 44535120437257) (lf 13355938164705535475754) (lf 3285391))) (node (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (lf 1062946280693907620) (lf 51132995625029) (lf 140754200363224)) (node (node (lf 117108525670533) (lf 15435874362) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730989123407855654) (lf 12839366271999406604316) (lf 3195163)) (node (node (lf 6241361941) (lf 117661971955796) (lf 6241361941) (lf 6241361941)) (lf 106115624206496) (lf 1062977070777794724) (lf 3227987)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 15906676909) (lf 3408249)))) (node (node (node (node (lf 1409359877) (lf 11543085063) (lf 1409359877) (lf 1409359877)) (lf 15369281669) (lf 15906480325) (lf 62129856913457)) (node (node (lf 1140957193) (lf 131951865233436) (lf 1140957193) (lf 1140957193)) (lf 8781505959783715651750) (lf 12618104419007622332438) (lf 141303956119745)) (node (node (lf 118208171548823) (lf 1597519) (lf 118208171548823) (lf 118208171548823)) (lf 8120639513) (lf 123160269275294) (lf 3326257)) (node (node (lf 14966595743) (lf 136354743648356) (lf 14966595743) (lf 14966595743)) (lf 55531042021381) (lf 66528037642343) (lf 3277151))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 11879637157) (lf 53331750395977) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 136903762043081) (lf 3514795)) (node (node (lf 10330428900450345598984) (lf 1032259) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1564735) (lf 9445746397716005191888) (lf 3326269)) (node (lf 53330676293661) (lf 56630687899719) (lf 132506789388489) (lf 3506533))) (node (node (node (lf 13490004101) (lf 85772107743256) (lf 13490004101) (lf 13490004101)) (lf 58827831894059) (lf 132506252353681) (lf 7986667575)) (node (node (lf 46731190542357) (lf 136351656640566) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 9150593986187708924056) (lf 3424531)) (node (node (lf 32437539397651) (lf 15033172047) (lf 32437539397651) (lf 32437539397651)) (lf 1581121) (lf 57731139018789) (lf 3408201)) (node (lf 123705863938201) (lf 12101532530700077023240) (lf 59930565189677) (lf 3408241))) (node (node (node (lf 918828892453707908) (lf 136349643374616) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 1531274456545771588) (lf 17248919773)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 93696104730988573316399126) (lf 123709890928797) (lf 3522847)) (node (node (lf 8117288054694580748428) (lf 131955623329876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1153027620231053472) (lf 108203214782563847118798918) (lf 3391829)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 62129856929895) (lf 3506553))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 3020202019) (lf 1679437) (lf 69826572574767)) (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (lf 4228243495) (lf 119311307415701) (lf 1720444884563640382)) (node (node (lf 47830836387863) (lf 116561118134336) (lf 47830836387863) (lf 47830836387863)) (lf 12282282134) (lf 14832803997) (lf 3178789)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 680003) (lf 128108608413863) (lf 3359063))) (node (node (node (lf 9463472261) (lf 1105978) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 8707854109071898083468) (lf 13577312605488510992432)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 122060287959190) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 14362894422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 532539) (lf 53332689952801) (lf 3522869)) (node (node (lf 14966579351) (lf 136355548954736) (lf 14966579351) (lf 14966579351)) (lf 125908377215173) (lf 66527500738633) (lf 3440993))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 11879620745) (lf 53331750363153) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953460881) (lf 123709622493337) (lf 3227913)) (node (node (lf 88520954929289) (lf 117661166649416) (lf 88520954929289) (lf 88520954929289)) (lf 34638576148511) (lf 9445746396616225063072) (lf 3473729)) (node (lf 87045020344130017658339344) (lf 7896134315035445444742) (lf 16712081641) (lf 3506535))) (node (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234859) (lf 6107603027) (lf 1693419988264484920)) (node (node (lf 5704425477) (lf 13422362682) (lf 5704425477) (lf 5704425477)) (lf 466981) (lf 1810525) (lf 3326231)) (node (node (lf 87421711769747) (lf 15436734566) (lf 87421711769747) (lf 87421711769747)) (lf 35738356162593) (lf 13134568226422339960868) (lf 3195211)) (node (lf 123708011454617) (lf 128107132035269) (lf 13429720636300764741676) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 6778298373) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 1302663) (lf 10469629980) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 120960574849172) (lf 17249018097)) (node (node (lf 84022336846697872777953286) (lf 126456722931776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825655833) (lf 69825498701915) (lf 3309863)) (node (node (lf 6375596059) (lf 125359358771296) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 127558852591782) (lf 3490135))) (node (node (node (lf 11074117765) (lf 1105987) (lf 11074117765) (lf 11074117765)) (lf 15503515811) (lf 778319) (lf 141303419363565)) (node (node (lf 14026940557) (lf 11543371820) (lf 14026940557) (lf 14026940557)) (lf 11879702701) (lf 123709622509781) (lf 3285391)) (node (node (lf 13745439023113) (lf 15302418532) (lf 13745439023113) (lf 13745439023113)) (lf 483357) (lf 1585320401457250336) (lf 3522871)) (node (lf 53328528793629) (lf 125907840311429) (lf 128108608659657) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 40133852209157) (lf 40133852209157)) (lf 127555161342116) (lf 101553901283135817486237712) (lf 8121147479)) (node (node (lf 1220629) (lf 13893025846) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 136904298930377) (lf 3211535)) (node (node (lf 720660063086346376) (lf 131954818023496) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216672815) (lf 7181492323) (lf 3178821)) (node (lf 106113677910173) (lf 44535120453701) (lf 7449976939) (lf 3178861))) (node (node (node (lf 112710479126669) (lf 13892780056) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 6107586579) (lf 17181909224)) (node (node (lf 86321931657349) (lf 14362001466) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 53332555767885) (lf 3473689)) (node (node (lf 18143888236565) (lf 16644694136) (lf 18143888236565) (lf 18143888236565)) (lf 141300197744817) (lf 1062977070777794724) (lf 3342667)) (node (lf 8265006124671624741008) (lf 128107668971721) (lf 16175177901) (lf 3473779)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 14832771277) (lf 131407076245678)) (node (node (lf 1695919) (lf 123155772080156) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 52232641372183) (lf 17248952513)) (node (node (lf 100615582834835) (lf 13422362691) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 69825364418591) (lf 3178801)) (node (node (lf 10805829787) (lf 15033417824) (lf 10805829787) (lf 10805829787)) (lf 55530236715013) (lf 62129454243941) (lf 3178845))) (node (node (node (lf 13221798021) (lf 1695751) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 1827023) (lf 9445818464107209818288)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 16174686383) (lf 123709622509769) (lf 3416479)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362444829) (lf 123709622460577) (lf 3244349)) (node (lf 18143888220177) (lf 8412634141899923931268) (lf 136904835915977) (lf 3391845))) (node (node (node (lf 9731907717) (lf 16644104312) (lf 9731907717) (lf 9731907717)) (lf 127555161325704) (lf 132506252353737) (lf 8523800631)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (lf 417811) (lf 9150593986187843240136) (lf 3326223)) (node (node (lf 972865490711134344) (lf 14228774996) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691372703) (lf 57731139264549) (lf 3260743)) (node (lf 123708011454623) (lf 12101532530700077023300) (lf 1941613) (lf 3309935))) (node (node (node (lf 112711552966797) (lf 125354526933016) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693907596) (lf 51132995624981) (lf 2105581)) (node (node (lf 702645114753925252) (lf 16107044922) (lf 702645114753925252) (lf 702645114753925252)) (lf 93696104730989123407855638) (lf 12839352759550854397980) (lf 3244315)) (node (node (lf 85837127537679366701088780) (lf 123159530176596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 140750441922736) (lf 1892455) (lf 3277139)) (node (lf 3422871587) (lf 8560226109437932765320) (lf 15906480301) (lf 3424633)))) (node (node (node (node (lf 2483101701) (lf 11543830572) (lf 2483101701) (lf 2483101701)) (lf 1026915284114751620) (lf 13758931085) (lf 62129856716849)) (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 12618104422856248573974) (lf 141303419248833)) (node (node (lf 118209782161559) (lf 1695939) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 122609909481630) (lf 3375413)) (node (node (lf 10671579287) (lf 15301853284) (lf 10671579287) (lf 10671579287)) (lf 97926090784102505085681668) (lf 62129454243913) (lf 3293535))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 11208532105) (lf 62127843418185) (lf 974931)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 119311441666201) (lf 3547567)) (node (node (lf 10330428900450345582600) (lf 1597566) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 69823350956091) (lf 8302034753247350751392) (lf 3277119)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 16175145189) (lf 3359079))) (node (node (node (lf 10268844169) (lf 94568200896536) (lf 10268844169) (lf 10268844169)) (lf 10994736874783114616866) (lf 8265082710607389065360) (lf 2039929)) (node (node (lf 1677893637) (lf 12214845494) (lf 1677893637) (lf 1677893637)) (lf 3959840803) (lf 6376104027) (lf 3162391)) (node (node (lf 50031738707987) (lf 15034081376) (lf 50031738707987) (lf 50031738707987)) (lf 4362592305) (lf 59930162274341) (lf 3424585)) (node (lf 106113677893777) (lf 12101532530700077006856) (lf 62129722662989) (lf 3441009))) (node (node (node (lf 253969) (lf 10201579544) (lf 253969) (lf 253969)) (lf 4228259887) (lf 1531274456545771540) (lf 17181802716)) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (lf 105015642742935) (lf 15101305037) (lf 3178785)) (node (node (lf 990879889489084564) (lf 136353669906516) (lf 990879889489084564) (lf 990879889489084564)) (lf 140750441808032) (lf 108203214782563847118798886) (lf 3424597)) (node (lf 11476967587) (lf 745549) (lf 69826572574827) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ec1698405164a2b3c4d485a9165219fc34c8669132e1fd43fd84450d6e1aec390876115b6267c2b6856b040a107c17680cf01c606140ed887e95b70e541eb83bb15b52b3e34b8ace964b2c94594c8fb127e25cc2028b278cee2c3a592c5950ca2237c31f8953127e25cc4da806f131a29c433f86690fea1adc3be85b1133e0e5411a848106060c1c067837102462bfc0bf4b23963a2282590c64d163f16843334b1d865e23ea586c11f060929c64b9885b127e0c4418e831b11be21fc48a811f14aa0c1c182823506ae02640f1805f02ae12ec25f851d079212b2037c8fb00de1fa619788a080df2c6433c867711f60b4c49f8973080a216c53880cf0fd20c4418e88df10fe03bc0748019063608b448a8303060e076c0d2835515fe026403781808fd3119432786650fe61fd436086b70fd21c843be864905da291c102838f161929c658c86790cee193c47d82d3127e25cc2028327065a24544608077030a0dcc0ed827b10fe081418e80e314e20bb258dc29f06e92c6647d893f12e62c3c2024b1783b619fc2128184962b0b2431d4b13828e0932588c56b133d2c3e4b9893f065e0cb445088c1136a17dc33f4b0d8ab615cc4cf4b0b8be615b2584c22d06052c1e49f897311f610141968b05918201dc3b5c2bb04f51abe20086af0ed52c0e03b827a96030e8c258848885230a44100826295ff067c0b54afd8cd204e43fe86f18f5a1bc257dcae3043a094c2b68571083a00ac1da4af9888a0f7257bc11f060d2bd61e285af0b1d2bce01f804105f12bc6567841b08092bbe32c86030a2218ac24c87db0f0f20243c34aed83c60b1c1be473f8da61f5439f4aeb8b862ba610e825295cf02dc04c4ae5874e16bc2b84ae3843a0ec42b84ae18c96199256fc11b01310ade15b809895bb0f1456dc2350b1d016e02d83a907f12b66332864b11410b362e4863a85730b3415c80988ecb192c33146a58d4a1d942004ad78c0614443454ad58a92158a569c8030d4d2b461e585bb078d2b3e33f85ed08092b36050809f06d92b2e2e785d10ac12b260d1851c958f119424d4ac5844208d44d18ac38a92194c2bf4ac18c821a2255fc6690cca169c325899e957b076c0ee890a8eff1fe43bf453b833214ea55dc2bb15512ae632b834905ed29be0f38a6e956f0a5c12a4ab58c061892559c3c509592ac63b38400955f16ec4874aad91860cb44514aab921a168c4884aa984260932553c0f1154b141c2454aa38a221a22550c33d06d92a0e2e58a82953f084c19c88be953b0ce44534a9b8a02077422b84d10a8d2a663278664952f19443324a9586662a4e19388a4952309540fe82569423139c29847bf94221efa547c5cb0ce52a361188098951727b42404a89897a12042328872950f0adc12a4a85857e086c12b4a8389aa19d2540c21504a529fe2fa856c94fb17a42b64a7b857e17bc31d4a79857e095a53bc7df0d731ae43fb866094eb08d41294a2789a6289a3abc7d50ead29ce1e284a8945328a4532453b8a7607b2538c7210d6e1fd43324a6f8d320dfa536ca65121929ae116830694d31944168831113bf277c1764a6785a20c441764a658a9216642b24a6383ce134c0ab4a618032297e1c5838d07f1272617689c90ac91eee3dd87e30f0129561188a5494bb08b41804a5b8f6e1adc3fa866094b30a3c52bc19b013129561aa830094a70ad4118825494a310cc21a83fa8df71afc37d49bd937a1eda527c2b5013129363ee8a4b900a1eda51cca391465292610a801887730fec1fc84150771291e2328480948b115c34f863a94531edc35b87f51451290e2a4890e94830f142c74a3f8dc21bd640186f4947b190c2404a3b8a622816502877c947328b43334a37946e0aec15f8910946f229c16488bc93c327843db4a35899603ac0aa4a3389e21212518c2bb049928be1d28572945b270c3fa4a2b8d1e19d2514c5990cc5248e4918018944f1a4433a4a258b3a198a511c83f12ae02623dcc7f90f7123964728827003128861648254943f135425f898a943b0b2431c4a1b8b8619d236fc74f10021b7a50cc5c30cdd285e3428a15900e1e8a509c4b30ce1284640487da941f0d243444a0d82721ca440486e89417021420086cf10061d9a504c303060e069409447ab8f5a1eaa503c4cd0ce5281640287a49407201c3ed47c38ff21f0a397c6bf0e5d201e404880694031f0c3fc880c93ff1fe43fb49fd8f7e15fa4fdc5b10b1527e60cf80cb024d27de288852c93eb2034395c7f90e5527ce24d89f1901a1e2e3fc878a8e4f1afc39349ef900a1baa4f6c6bd0e4927ae075848a93d3081412b49e78fd219224f2c08500aa1b3440086c293c701b413d46d78eb21ad604286b50dad278635b87f50cc5277e39386670d7e1ffa4eec38f09011e0e26089468d7b1af43c149db84f609dc0ff826293b3133433849d78f6a275640487be93a71d0c4e8c8090e51273e2e3866e939b1fe43a249cb800a021435388030d9d1aae00286a98d561aa24e4c723138f1f8c3dd474b8d7e1d2a4e2c5030809270e402877c93830e644dfc00508021aa43f887688d67001435a86b2937b20143fa49bb900a1c824dcc6cd10021c5a4dbc5b5046a09524dac5090809181611386050afd26ce24d864705ed26c622084f30a6126be1d38488935b26b44cc859d133526b62d185991341) (ReplayFast.packedGroup 6 0xe861c183a08c1f10c4307451b885e146a28cc42f0a310e7e1c1839e80ab00f402a4053807a014a1e1c04307850f0602183c0877f010c1df444d88561132089c03f0225044601f811087db01141f643b587160ed2033c04500cd1186219846088bf10cc22f44638866118a094c047025104ae023812a824f011c093423b809208ea28ec4370a390ece1c583b2876f0e2c1db46138872184a30ac4390c29147e21b851e87970e341e543c7871a0f1a30bc4390c2d0f261c683c8959310dc56449f9808e27e260ac603182715242bf4c1191ea16844734c0f843623ca606c3c50b112de6232810909352b4e1e28b788da71b4c042473f800a2b4c37043538e7e0d4a605c5b10ae11a9e35380049813015c1264c078ff6271c2b347358e9a1cd2398c8090e61296605b8a588e0f048c18246a3800a084435188010e0d279e32282ec8fa7168433042c59012279a159c2c505660262354c163000a1aa437b47678802183c3b388030fa5301640387f2980701640ab4c0180be2eec0ac8423005a01f25ffc50b09452ff6092830497f71084211827697f312ec2534bf7843209325d7c8eb175d2e4e20b84210c6d1c860718721100a1fd433286410c7e2e4c1764bcb8c9a2f2a2f5c5eb0ae92fd62d3866697e7017c0a74bf188ce26fa28bc5170a2a282a5f7c47908f91bfe37f808497db02140e386ff8d9a200437f4beb8bf618ca044c08b01120d6a5f4c60311e92f9e21b84330a8912ae1e284aa8e7f1cfc04246d38faa1b4a5a2c64b16892f9647888fb0a2223ba5f1c311063a21825f0c21904ad2f7e0d5837a93fb20244fe4bdd878a128a516c465145a199223cc64308f215922b7c21b0add2f6e08f84a697b3119423f4bd7887210d42c84a8d860a0c0c08d8a8c97ab08c41814bd3822e03a40a74bd18b3a16a44a64bcf867a17ec3434add8c962b725e6c11f097e01940ab4bcb8b3a19825e4c06502b12f1e1bc837f034a293a5e2c35706aa02625e1c2c7149d2f0617f824c977f047c0ab4bbd8f0e1fca5ddc05f01792ee60728b50976f10e42198638976b119424e4bb3805609325d8c4450c592ba602e8ae8975f209c04c4bad81fa142c2534bab843a15b25d4c3950b520c7435b4ba785962e9603182548a1b11ac2868498974720043518004974309f43134b9f862223125cec64f1737168c3304b9980ca09523fbc7f70ff21f7a363c7f10d8d28b6516847c972f167c1de83d709321e1c3ad4b9585760dda5c9c9ed08fd28ae2e38a2a9723141c247476f8ede10025c7c2d105f12e362648672971713245474b8989622a925c3c4b109152e1622383dc94af0c1c182829714ad2e0e18e8b8181c604fa1f6c02b07da019a5bfc04d040a09325bec465072a12043dd856096f713542e58b7980ca0fe25bbc54f0aa226fa5bac1050202272a5b9c2d105d92dc61108306967f0e5459f477d888a0f7a390c7210efa2dbe176864708fd2db634e8b6b897219c25b4c4bd151d2d9e34d89ce96cb042432e82f696c70ef42c04b25845a2822158c2c1056202624dcc2ab13720212582c1b90a612b6e3d387b69493131434e86708ddb1fe437649c591f625cc49f840515b601bc4c08973127e1bcc4cf88fb05a6033c58c8677080a0cbc19388a1122a03c4582869710fe26a418e85a3164a0bb2379cb190cee25cc49f806f1302271420288fb10b60eb42b9848f0066292407687e88d7f1afc3794b6186322452367c6cf01092d7e1de8b5d8a9215f25adc1a302d509e603b82788e5317dc58146c18e521b043f9866496b308d41814b578b962d56349866e96a7106420b867e96a3193c2328667145a11fa5a7c41f0ae52d3619e830496971a3c4e74b498d22265a4e6c44503860f7c1b689cd0ebd1ede22285308d6f1edc35b87f50cce18f431f85650f7612025a3c123060d2d1632888de8ed31da420047b78efa1edc51e4a3b94762c3a4f7c9ef0ef92d0e232847c9683139c33f4b3f8a921582037c93f12e6101447d806f15b72b6c4d54b318cde16242c7868f16612cf608f84a8966f13543394b358a4a04e2596c3950b4a159a594c1c302712bfe0658afe962303945884b27872a28f651e856496430e545234b1189e22c3e1ca848495b70c9c5878a718d262452517c33d060526d626086708d771a4c33f406f927e25cc20288fb00de26345388b23136a1aec597891515b61fd435b872116522c441028b05145e267a588c2d305da0cb406780e3118221fc03b8b0783b60612582c205041a2c1256dc06f131a29c456d85950b76199c56ec64d13492b6e332864d0ca2269456e88de959f17142b646bb927e25cc591806f131a29c432f88fb08e6216c4a986bb134a0f2459087f50d6e1c845948b0716591aee49f897311f61014593895316462b6c037898d14e224fc4b989b5165e245456789a90b52199c3fd86bb0ec21fd435b87210cbe11cc33f8699132e11145888b0707760f5c1ca85b1133d2c1e49f8973136a19fc34c88fb05a62cd40e78b37159205fc5838b3b819e2ce610282ec966f128c256811d09b92cd628e84a3095a13740a2814902322cce0b5817e962325cc58883d70776163c2c48b3185321852588c38f072a2c42597c32711f52b6e47d8adb165b0c9c48a4b2b81c61202592c7210d6e1fd43344adb8ca2237c4a9893f12e626d4037898d14e2)) (q (ReplayFast.packedGroup 6 0x11fc3cc84f48c031a9c35586cf0c021da2463cc8505b2231a656c4e90a5932ae34c89969953102c2048484994f17d44cd473b800a1cea416c76f0d4a1acc3a782df105a0e82652c42b085e14ba651c44109de14aa3ccc47f081e120227ac6af0f3213d228ccc950d9a1b4c3cb879d0a321194523847f081e13d2650c6a70e15327e34c86971325327664a851899370e1c1c1848099331a5c4d44c979916317409c41b18362064c09c4c9588ce137c23f4c938a22044a272c46709d2143c2724c9188ca11a4647c73f022532262718c8898bb064c62e4c8d8d9a1b3c3a786a708d211fc240840f0741322e0c4818b0d11072e37f81ca991303143544c87886210bc3424c85870e0e241624c838a26317261bc62d0c4e110461b4c81869631fe303868698fb318c2b383990f2931ee2fd858a98f31ddc4064c778bbe1da263ac33f0d1131ce19f8c3298e319643018c3e98df0d5c15c4c6d8b8212f43394c6b8c06194c3424c69887614ba633c52f18cb187c3454c638bb2152c2b14c6188ce13a423f4c5f8bfe17643134c5d869a1a2262dc96f0cfe31662f6891c98af0e942d7856a80e301c44ed4805801a201262ac37f06f20d5c1584c1d920a3072493c00d124d314e01f803d0275310e62184a898a30eec2fd8588989f1d5444583bf05da15f43bc8722989b0d0c1a286b09897113c352877098930cfc551412986060c1c0d280c90251311e4678017001a00543f046e98f0e1ba2622ca4d0c4d310e092851d0945310606e84f108fd16b62d6856c87c30f842b542998b12163c14c8614987f1a144f88498987b0e542b24c3b8d6630e627484ef0edd10f6223843d184930de2ff8794986b1d843c9862d0c56175c2fd856b0b120e3c1dd83d6954719545514c338ca6180c3434c318d621d541e04b358212119438f87250f0e1bc435e8b34985f1d7c3ef4c2d8a92160259ac7f9166a11fa615c75f101924ae006892a985317bc33f491d801a247249bc96f156224da613c0850da61c5437c825f02c60c92612c50f0a26282a063c4690202031a491c9571562248a611c8b1117a17b451fc00d147d308600a87c4983f11a423f4c1d802e005400687d4900319fc2fb89051562005c4004c1b93ea1a1a497c8eb125d30662f08b2c982f1d84377492f956224ba5e3c44114152de62e98ad1800a1c5412f4ab18cfe17dc0064a3f802a005c3d849cb818a058c51f8110927f0f7c49dc47b0a6124de33f85f7123924ce00b80150fd524be33f85f71257005c00a88e4924f005c00a87c8924719fc2fb8805802e201248fc4e30d51247600b80150fc52466349869112150cae21686d707850ca619588810652221219bc5710ada10741da432b86560cdc45248ff8cae0bd2065c19f019604aa464c3810f3e272a455c2bb06e9222e16a82d70d5521a62108bfb04ee20ee20f848e8843108420e848e817b015c05e48318a1e14443b786af0db61acc416c54d0589206e16882f690130b4417a4805802a1fc2401c38b091d200600a87d48ff319745bc401990a600623f6c8470fd91fae40b87ea8fc7215c3f147e190461f823eac82b0fa91fc641f89228f9b210c3e647cb909e1f2a3e4c81b0f911f1642587c48f67216c3d947b1903e1ec23d6c8350f591fbe21a8ad0880b20ec202479f90721e7a3a0c03b0e810e36025838c870320bc1c0462f853618ba1e5c43507950f1e21a83c6879310d41e447a190761e821e1c42d07850f0621683c0877f10b41df43c3870a0f0a1e0c38507810efe1c283be880b20c42024017802e1012006c00d0809005600a8404803324dc00c47ed925600623f5c86900311f8e49d80188fc3232400c47d591fe00623e6c92700311f2e49980188f93222c00c47c5925e00623d9c93f00311ec645580188f5b246400c47a1923e00623cfc91d00311d064168018871b0e3400c438187020062201c40300310e2e1c580188e7b1d0439e471d8e821c72388c7410e211b9e3a086e68d971d0436544018f421002042c7a1010900163d080048f371e843cf46ad8faa1ab2364c7d50d91154e3f8855288e31fc4238470d8fe21c32371c7f10dc51d563f887548f2b200c55846a790061a9a3a8c8030ea11b3640086cc8e9b20043cd41958e9a06523bbc7f90eed1b563fc86d48ebf1fe43af4775900a1dd2382c8050e091bf640286fc8da32014368478f8f5a1e3a3b1c7ad0ec51b663f186d88f271f8c3f047798fc61f123b0c7e30ec11db6404876c89cb202427241fb901207ea063c809018d19263f786488eef1fb432447758fd619222eac7cd0ba91db63e485d48e0b1f2c2ea45538f62154a381c7b30aa513963c984e48dfb1e5427244718eea11c236ec77908e11b6e3bb847088031db420041fb8e0607ea36cc70503f5065637e8194818f1b6406346d58dba031a368c6db018d021636a80848d9b1b3404246b18da20212002c6b100091ab635680048c5f18bc30a4ba9808e2f1a5cbc659172d2dd601f8b7495f7003457d4a8989aa2a225bbc0e317511d9e218876695e30e245bb4a5f87162bc21dcca5f0771279601e89e4962f142458b46058cb618125d3c5c9174d016e265805a95ab166456a4ad1871a2b4229dc0b90a752ae616c8ab8950b16fc5424229808208a2087c03f021d08ae020822a88e30e1c23845538712154a227c42b089d) (ReplayFast.packedGroup 6 0x12f425988e711da07dc1c7839511e6344c2b544778c56189415285d70ade22920fbc8e911c620945be88f11a661a3c47b88fb1a522f9425e88e7096623b43df88e10982218c0e1866b0fca24fc222850f0a2627340fb8761138e1e4c1ef862b009a0a7c15282a304ae22943678205043631f447941f78ca611140e1882511c623a43a387a9101e345429886b10d9e13bc38687951866153c19e83411186359c1ef804d03ee15fc4ea87db0c56189414f82a50bb2303c12b41f78dde0884114830903ee03f432484770271359e2a7875b0ebe27543ef857f0c561894110829f054a17641278c0f981e22926b1c3d70afa27543ad49cd91d2238c412893f088a144c28888f5139a1d1c3d4853109de34541958c2507ae1d7c3ef862b0c4a0a942eb85d9114a23cc695c21b0b5934561a182a306d927363b0879307ae18ac151832a927f111428985110c06181c2ff832b184a13bc1c885311a2a0f5a3f2c44503860aa402887e50c56180c34188f506da27343a38395186a23ca3f2c7e70fbe1f9435f875f0f5624fc09f4d298ce634ac6944c778bb231da695c6731a560f3469988fb0f7e23846b18b7d0d1e19cc47b88f1104e15dc1e48d670a16128c5f24d678ca6180c22285950d0a204440787ab0f2614bc1b3862a9ac734cc5be87bf11c21a3c339859511f623dc478882511c623a42dc85cb0b8623d447388f30c06194c2a484451ac60aa41518d651866204440787ab0ef21e4c2bf8625044217646aa8c25071e0e5429588ed09ce12226b2c4450a92177c1c98ab5149a15826b1c8e71ac31114301862b1abf1f6c6aec8071865356e1c983d69ab328542974d578f8620346194d55901620444078a4b0ec61e4c2b283df0c5608140268d53853e09326a8c8fb0c0623c44778be515ae0ef4408880f0f1e1de424c8d4f8c8615f26a6c0f3091a00ac0aa4d4b8f8620343424bc788962f1a4f4c9e90ac935262e5866e9a8b16e43374d338f7e238419a8a95110a351469949d386da274c40d4d47866a22126a2c8eb0bee24aa69cc92f114934864e1847e972f144429547bf96aa34ac69c88ef0cb21a4c5cb8d210bae2d9c47b8b550b2a2df447885c30b9623cc4738549088a0ef447d8603156a1efc2be4b979a722df45cb8b550d26172c26c86709a8723ac69085ed12552e5e69c88ef1a821334476846509aa239c5aa8b7d11e2170c2e385b911e623dc47a8395088a2f945cb4d418d2619c269fc57d1a7b1f0c69dc80d19e534e63498d39136a218a69ccb550b2a1a4c5be88f10b86171c2e585b911e623dc47388f5142611142a488ed072a339c4428d330bae15843dc87df156a23ea699c8eb1a6619fa673c4451477037451d49ed93da2c3a51dc1b909e228ea527cd3919ce2f140e78a4f06ed34e60ef82c706fd34de69a8d130cfd34d64758d338a1224aa698c8ed1a5f13344314d2d89e2119423f84991a33270c3c44b7d96fa345e348866e96fb345c2eb86910b2a2dac4778d2511da346447985b911ea34a42a4846516fa0e5427385610f7611f25bec3bd0cb211942a4839516fa15843da87bd0f0e1d8c24e849907ae0f6c285843b025e14f426988629a4b1a446924d178d22345a695c5b911e934a62e588e69a2f23ac68b4d2789fe24aa692c4c50ce1348e688892e9a43344433f46e989361ba409c4d1191d6344268fc1b9027134762f48a5f0ad5346e3c787c69a3323ac6898d17925613fc33f4d158ec21ea2689c8eb0be624aa688c503125529f62df8a7c9a1f27446428af305f20bd435681910dca0442686c7930e8d342e25984a29517037c545813f0dd626ec4e182ed004a2caa684c20f05d92a2e00f802115151cb65b2872d0ff10ade16582b69a0f194c1de85110afa14bc3d587c69a0b0b441a082f69a070e542a48659077a2df4523877b0f0227543b0857d0c360f5a680ccbd0ac12a2e54582ec99ff0efc3aa876899fb1bc43d58139175a14b267dc6d7077d33e62bf8643188133de22b83fc95bf12242458035076d08e65e28303060a08e456f4cf588d611b44df42db85b60b743534a038d0a280c3124cf38caa14443424c518caa1e1c403849918a21a12678c48518c20e4450549ef890227bc09d4cef8ac2190c23e472d8f1e1cb2676ca030c55285e50b852a99d7038c23f4ce98ec21e024fac34905b22a8c4fa8b6499cf2f141bc4ce580f60612671c949078a260a4f1c2c113c53386234848095eb23cc57a88e699bf30143444187830e064c29642df85be15343ba42e185c211a43ba4cdd8ab60b1266dc54b0ac132fe16c8105197d3366321858099af1da42a686aa98ff1e546588c7f14153306660837499ab0b646684cd386921a1a668c3490649182e3058686999f17fc3434ccd885610bc2954ccb870e0e0c23e4cc995e62082663c42b086218922d7c5af0ad9331606789dc998717f42be4cc193c62f12637c37f18de0de265fc34705ed31f66318c7d0bbe1e5207fc0d301fe2bf265ec5df0bb2157c3b786b308d2034c240480592ae2012499c86f001a24ca65cc38f0ae5308665c8c20997717bc2fb8cb6997317a42f98cb792d6005c0068015003130864cd89630bda005c0068c20994f17bc6534cb58c9e2b1a659c29f06f5200640088a699630d441a786ce926721bc4994caf837614c261bc62d186e112c3674c95992a))) (q (q (ReplayFast.packedGroup 6 0x31e32883170cca1fd44e187f301ba11a408080c708fe05c457e4d7583b60dfa6b9c01d11f216542d485710756239a6b8c0a3013e14ba6b7ccd9093135b64f08ad49ad7018c1fb4d69888a27926b3c4b30ce5354614f82549a6712cc2454d318cae27443c388070936127c6798647077617ec17c82210af6163447a4d2f89662e2c33985b907923482695c69d0ce934a61de849e942b1a2450a852c9a4312cc68584a9034e1472617cc2f07bd306e32b858f0b1208842fd8c1b1011346e07884909a0f1e1c5da4d018b8e1a6c33a4ced93e623da674c7c1138611f2633c7790f01319616b86a6982b11ac28a86550c060ef461f4c0f846a23d25bec6070bfe282a5bbc02b006e094a5b8c4450b3e2ad25afc21900e6098c1394aef8442160a561cce907bd2a863b183de941b34843d24a058182043a4f9c5970ca6180c5ae493f8b2e305249dc6550c062d7a3e7c5c30ce51efe07e81ab02ad1ea668d849e8f2316a41ca8b7704122cac32184671a011d26506881a8e5712a425181a70192049a36bc33311490d9630f868683ef007c09f41078f0e1e2c3d1880d18cd0316395880d1545007600e87bf11c203145be87bf11c234cc34788f7003a1b5c47a81f70b2a1d244738365104e0f2433584a9023e041a3a4c5cb03ed0d9647d865306c907de69988fb0dae23d4329801d0d1e23dc3df88e116fa19cc0fb88e70b3e0c6443184c106cb35441b2859f11e2111447d86530c0623bc6a883bd1a0e0d8c3218aee83ef00743df81f711c11d1e502852c8e870c0c183833d01fa27cc34546ed879612f41e446d7803a1efc47086d711ce16dc0fb86728daf007469987bf11c223ac1e686230cd62cc441383c70982041a311c5b90ce518761ac83048b5b239c23bc4450a5d07de26a81078632218a062c30d1185007669988fb0d1e23dc3df88e116fa23c4694801d020e07dc06283450a2606d423b852f0c46359c3a1836c88ef1e8c3d788070e961a2c30e836c83ef00746998d290cd62df43df88e10d1e23ec47b88f1088211dc5f284c1097a12cc43188e711da070c2d2859f09de23cc47a85310dae1ebc0fb88a50e960a941b6447796fa23c4699868f11ee110469487bf11c211dc651852f11da070c6974477803a34cc694866b0f7e238434788fb11ee209c3d189d1100e11dc47684b30992239c1e3859f11ea1ea42c744778f4a270c3d18807003a34cc694866b16fa1efc470868f11f623dc47885ad11de119423b879911ce135407188628b5b12f4473859f08ee23d431f81f70d11041e00e8d331a5219ac5be87bf11c21a3c47d88f711e2143c08386ed0f461e942d689c311de12f425988e711da1694274846711e611f468986ef871e15aa376c52f0a56070c2748d308b5b11ac287880719e6180c62888f4820f143c2228d6711ce1e8c26a84c910c623b40e18cac818b00746948b7d0f7e2384699868f11f623dc47880c511ce135425e84c910c623bc5f288ed03861954083860319e6204c408874b0f1e1eac56387f90a5e03f4461862315420c12083c8e7099223b425e88ef08ca135443181c3104a238c47481070ed21d541e0893f0f221e1c3a587a31a2a2f1c29741078caa17fc6798c3f102620441e0874b0f561d5468a852f08961ac2062c01d1a6634a43358b7d0f7e238434788fb11ee23c422285a50b3e23cc47a80c50bfe041c36b88a5054a18a43ed880719e623bc26081f710c6070c2d646d78bea34aa2d6c36d1a1a18a2083c5d70bb616b410d88a4818b23d44788445079a23ec41288e311d21da435287950eaa1f3c0838be50a22130425983c310c623b40e181f70dae309430382a31a2a03143a346d783861114154805106da1d143a486ed0ebe1eac09f893b07b107de19e8341118608d418484a10b1d041e413882511d2041c36781c5055214bc3d187af13a2201c3a587a906da163c19e8341078e230c2508308820f0d0c30382a30d16203c062c7930c520ccc2f3401d9a6634a43358b7d0f7e238434788fb11ee23c441288e311d207dc08381b5038606f40e2886309aa130426688e711de23b4222846508ee1b5c35886cf0d8e1bd400e80c50f291b5e1a18607054633b4345447789de0e446518a0508f9031632a84e90a561e8c3c384e5158e03140b0401d88ca11142ff8cf31016204440789c30ec61e4c23b83df090200740294107904a238c47486ef088a112c22088e709aa12f4264886311de23b42328d670e861e8c68a852d09d22dc4083878b101a1b5c1a28c6506d91b5e32a8ac314160f042ff8c3e820f239c25e88ef0caa132447684d510c62094474893f158e0f0408386d696e3195441288e311d2180c6078811101e1e3c3bc87f9158e230c07e81071416153c5b8857e9acf111447384bd11de195426488ed09aa218c225882511d21e1c403893f158e041c56183c1181f180c6794ac38eb21d5435a8c4d139b181c34546ef8a5e1e8c4e888070dde17ec30188f50f52162a49fc4bd099223bc47686550fcb119424c47a9844208d4461865706822b0417a46ef8a5e1ebc3d487930f4e1d7c35f87a3100e2754345862b06820a7c15288c3114a15bc02686ef11ce13542648863170223b2377c3df08ee23b42598cf311dd15be12a8257044208d410d88f5158623ca23bc38f072a11dc47941f79a6634a43358b7d17ca) (ReplayFast.packedGroup 6 0xd0466f4a118d2e2872413c4af09f62b7a37dc96f0be6247236dc19715cd18064b78c588b2316ec1e285908adf10945a744eb802a003407b43d381a20bb20bac4810c8615820b2c55f197a119c240409d8c821914672866680eb1bec478833511c2007447c882511c623a419c88a500ea218c18e80db037204543348afd0fe61ffc3fe87270f5605d4461865105a2059453481010212342434b82090d5a1aac47d88f7013a26c427587690a960f4a275c4eb0a1e14b21e9c6db058905d600e88f900ea218c18e86fb11e206e406d81150cd21ffc35f813f009a1ff43d587f313aa2bf407e833511c20ce445282bb0aaa23ec325817511ce080447a85490ade08141268257044217342c0869707a62844614456f866a238400e88f900ea218c18e80db0df623c408a81b915fa03f433487ff0d7e04fc10088f502ea239c47d87f514961fcc4ea8d7714ca1a5c1e88cec840308d41834175803a23e419a88e10672229447d864b00ea218c18e86fb11e206e406d81150cd21ffc35f813f009a1ff43d587f51496270c39387f313aa0aec4758827104a238c1e68bdb11ee26c42b785bb11ea15240ba8603040a15fc110824c82eb036c18e8a6505da008432382d505ae31041cf4075866a238419c88a50576007447c88eb104e01d4300817500ca080433087f313aa23ec5ed88f70ade16ec47a8549147115be12a856f046a2fa25edc2bb0d2e17bc2e4863b08b62f141bb4a398c020aec301857f0442093455d821911ca24ae08b83068403007447c85950b32303c12a4175866a238437d88f100ea180400e88f911ce169c33087f50ffa270c3d58175162223b20bac8e711e234dc34b88f7088a24ac0b9820102ea11da495c8f1125614ac0bac50b17b62f9203ac8c302ea23b4688807482eb0b4400e88f90622194419a88e1025a0ce445282bb0df623c407284f1022a199451c8b5114d21fcc3fa8395073a081410489c311ce11fc0328469049a08846874075803a23e418886510df60cd44708d370d2e23dc2d186630ffe1fd43fe872714961eac0ba8075125723c425a84cb17ca239c2d6c4450a5501d600e88f9066a238469b869711ee168c19c88a5057601d44f34175803a23e43288311066a238469b869711ee168c33187ff0e4e0b4419c88a5057605d41768075840a01d2100c8f1096a132c5f285ac80eb23ac33b892b04ea09ec03a841f091e1224075814d11ca08041264cd78a96335a6bdc2c7056a2f1404c8d7982360c22693c117146924be08f84b50951180600e860111f11bee19a88e1003a23e437d831d10c6079c18888c311d6209c34c8c551a4d1bee37d801d11f22b8447d46fb803a23e449785950b4e168c47388f708ae1bec693492f9af224bc4314d79866a23845378d2786722292537c2bb14dd24be19a88e10d32036c6bc820d114a24bc4758d269af31fd452589c30ffe1c9c1768d370c8a191c476856308fe175c5a04d7781b61ffc3fa872713860bb469b8647188223b26b9c4eb1a8f143c29549e78912122c1c780cf13ce159269bc3391a63348c452439f97461d3c1cf4ce5937a158a5f5c11b02ad2bd60ac819902a92b96140827d0afd1e461ca84808df71a5453d463584121aaa276c1df09d9045600e88f9022a180632588fa835b08d430041158b2a007447c8115035a23cc2d185a70b3223dc31a85ef152918d647a88e711ee23ac49584531a8e2a5415f80770c6a18444ed46f9857e2c0a2d7c8eb125506b608a801d11f206b447b85a90b3a239c47a8a950bea086c2d741ad952a086c53e41158b2a007447c88eb11c2045447a859d0b3223dc47986971a39045647081ad0fe6274408a8221046608d44618809067a1be447986fb043608f44528375067222140e781df175d1bee2ca8d130ad91be6470801d11f2168c0bbc8f70d2e0b241bb411591c206b43fa89c30ffe1c9c3f987870df2229419c8885022a05dc2ca801d11f21a5c47b85a90b46180447388f311de2b942d78d730ae223b42f9867d071e093c1298a4701660dcc0678ce4822b1e1c2ca801d11f223ac413820502ee1a6434b88f111f623dc2d485a30c02239c47988ef17ca085410e88e50f22095415a82c706e60dbc04c8af51186299c37d80cf10c604540a74af582420c223c8c8eb104e019403188630df6230c3b8cbc506051bee0848d3082ef165400e88f902ee34dc47388f30b4623dc16486fb0ee218e43088ba7175d1dc6475882708ae116c04c86110b1a350c1dd83c511da23bc5f287e48df7073c1bf46f991c2165400e88f911d61be410d88f30b46169c47b88e70d2e29ec229892a8df3238415d8595049d180600e88f90b52168c57a44ed839e0262226c17f02f6108c03d41ad803a199447c41778b2a007447c88eb0b4e16a44798d1d11ed059619a88e105760b4400e88f9062e194469188ed01ba209447188e90cca1ffc3fa87271386342453382050412027447b8c290bde139c13a847f090a0964321846908ce0e541cc855f0d661dbc4738705018f17245f5409d81ba194418b86650ffe1c9c533820905a234243fd87930fea292c4e186fb0d7e168c3c880c717461ab436187710df213b423f848508ce0e642af809d037206dc0d6844d0c02189204ec13f02720154082809d02ca05da276c0dd02e613b409f8cbd00aa05c605080a30c59)) (q (ReplayFast.packedGroup 6 0xcbc00e4d8d8bc235f45268ab498db012c1e349178116019c529429b853608d448b4bfd978a2ff404c429b8536245e5aa8d82816702cc033825285370a6c5a7402b8056095a26cc5090cfd041e2ea8521025a041c4a1883518da2d5434985c30b72252c4a68d7f111a06e426c89450bfa251c5928511122e1e8c3da852d09ce35f445686bb156217dc00a87ac9afb08342f0836a922f2d542dc894d0c06194c2e1894b13aa201c6768ad7044228ba26cc943106a35fc4468b550b86252c2dc894d0a92180c32986930ce2165448b883312821484096847301c6136424984f11afa2e5418188ad044208342f08ced13ae158a6bfc693149d35f62a48653067a0074619880b101e270c52582e10ef2121463089f3073a0efc3a986a7041231f22fecd67096616e41e48c428bab04b469781070bfa1752697c30f063a23722fec12d1a6e2d542228d7d025a34dc29085950b8616e42fe86530c0636ac6bf830f1046235c6978d8d072a28ec54488830d2636b419e8c329aab30cc544c549101e35543bc8a889b5b0ddc1bc82b509d936ae2cf8603143935666ac8aa2985b166c6164b2580262c926d4c3b7091d369e09184ac987b166c2a48c3c888f111c2974b638b3615245b14da5888e0f7a189c90510de0c4c4674cd9860e0694181481799b2205a6c3c1a9095934fe69f886e9a6f34dc6c34da3959212b26d0c0671521341e07e8d068bfb0c3c46c45d5861e232a12dc5fd04b61752561c395088a2b0c5874d9f8f1e1ef26cac0dd1a05364e2d283950efe1ee40ba82e91659361e6c388609aa708146a94ce5891a122c20d83b699b3003c00380111a7931c60238049060d0b3e12780b3059d31b618c890096c3093c014825496af0af402b8be08e87032424742e399b21272083c5cb05c6041c5aa8b60820f0b8c0838d928af301741d583f6820f041c1718ce51a922d5c00e8b8b06c62da46c084650a22195418c8d970b960b4c3a1890d18da360c3018c7119e6202c40789c30eea1e4c5958579071e189c2eb856a98db08d4636474385a62e2c1b18b691b02119428883190b9636543bd8b2b073a1d0a6cac655058a1524628890e8e870c64481882911fa2e2c1b183cd1b2e2da46c0851108ca36544878235169e17ec3a14d9588ca1954071860319e6202c40689c30eea2cac3cc8c610a9236526cec06d030136660318bc49b070c644874ce585c6172c672831916aa242a672c5cb1b052a261108cec8dbf0c6448642e38b960b8c6c1887485c721fc1718b4b0dbe21ec43b8a8910f208d45c588710b962da4439851108ca31b663d87438caa1d0a544cb8b10e22da409888728dbf339443043e18ca60d0c306868685c72864171868f10f50b8e2e58ce510c221fc5c5887118da21cc2328673143214441f0823510f2180c679880b1022270c3d582e287c3195440b8743060e0c0c30183e110f10b8e2e5866f0d1e21ec43f860316aa21941868c6d10e614445c588711946119433986550aaa205443683cd19e6202c408878f158e1b7c27482e315120e3c19985710436217a6cac3a10e9e1a942a7877705ae0b545d142e381ce03641718af10ee91b7e23f847d030e039c06c83a10dbe043a672c30d16ae33926c5c05d1aef087412b44198832118a506c1bd09e2283269dc5cb099e34aa634c04d04ad1bb62fd858c86d3242415288b48263119432c85111b36180c1108742820f36546a4810706d20a7c0988d7687cb13b41ba4131863229c418c8b8b1b22038c2e58d8b0d2619cc5b489191b02144432a846507ca243c37686031b3234ec19e8ad7101620444e1878f0f56291c563838f026231a41fb4d3b8caa144418280fd158e1e2c69d4d9b8caa343a6ccc655047e1d0a1f2c5cb0ce608d412a83e515bd365e349868f122136560838d939a921a4c69b4d918d26241a6c7c3491865363618788d09b170114024825486c70c64483410790fe3524083836310c1362632b8cb10d9e2806289868886d715242cb856286c71a4c6c3410786c6041c43b436386d2352410d885f0d261a3c43282a510f5041e5c588711a921a4c347869116d2219443d887510e60d8c1b5865508ca1444083849b01fa0c1c110823510f2180c5008ad69b0f0c344324a0d941a14b26c2ca9104750da62e583690cdd0fae2fa857486d30fac3498368927f194c49f436986d221921f5c5cb0cde0fac6bbc6930d1e303e18c891087d7172c5ab829f181e093c12b8d770ce60fac5c5805d009234dc69f822d046208d404c8d3d02420c1419e8b69003a36042b8865506320b4c483890d121e11942a48c791865360e26786729b030c644844d7f861e234a6bec30f119d31665e28c589aef172c14f825700ba093c0248c0f12e62d8418788df045a08c45e28c590f6534fe18c89049a6f0c6469b4d3d86321f5262ccc59013134de67288c49a1f180c69e8cec94032804676c5490b2e15fa672c30f10c931660908304987f019412b4483870e0e0c2414c0f8b962fa603182568c3f2f1c30f876c94bf17a452f857297b7162c1f185928c5f03c42658490846f08dc18345878b0e0f221f0c58f0b16128431783e1078d02ce12780b304a50a6e181829b0c292d3e11a85b90b152b9e10e8215071a163a56fc235147316e42c749279122249a50ec3bd0caa144469f8643187d0c56325831515c2) (ReplayFast.packedGroup 6 0x142c5628235168e25bc42b861911f20b4c67d87e31612084c55d833d178a0d54101804d015602c412c86150b260eec1ee875b0e620c940ad832f04f60dfc44f867d030133ee11a896f10ae0b9c3b84ac58aaa25bc42b861913460f242e68d8d1b4e00a445f82bb142e08b46d987e28e8701ac2d28445079a155418e86190e86203c3bc879319f6268c2e686031b563634562862b131622fc14f8b47142d33ee18e85a510221d8c22287ab08ee04d41ef839512fe0f741dd838f0372227c18c89130c322e440768b7f19f303d43f14b7f846a2c241aa8a418c2a164a3a1c06b0b4a111418e896f10ae0c644898743117e0aec47c82d318d6268c11a8a41067a2f143458aa30bf6262c5a382e70fc6084c55d85930406013405580b1077609641ee875b0ebe1cc43d383250a560cbc0ad84e70302227a520cc6b16b2268a3c8c0e30f211d0e18e8742941322fc3a1c32d11f10cde32986031a9633b2173c219181101ae18e83191226254403582a11346194c301859705ce1ed46be88bf1482262c5bf83070542268c3018597025a194c17387b51afa22fc520898b057615244b78857060628240988bc512fe018c12682050aca0e3c19b874297570cbc44f4b7f8ca608846874a419346194c5208d4b15890b9e4038684854325bc42b82350b760c0c5e28063058e0952035c95112da21542888513131601ac1738a41117e0a844fe89a28543180c2cb8d7d1b1a1ed43dc844b13aa1f7c4f982a119f50b9e11082351346194c3018ced0f82292c173836a87c70f8c256406b8a22262c289850f12a225bc42b896d1272175c2f085df0bb222fc4ee876f13fa268c4f987c3148208c4116806b101a1f8c329896f10ae25b442a8c59013623e464086b480d708c415d821904f601ac5fe43e387c6129a520c2bb12de215c5a38a410fc62ba602e8bf694832c246cc8aba942f2d8412782130fc527f611a85bb14812776288850f19fd20fe2e28ae8902f08f41ba43378a060052150c5e10542189a184c0f517210a6e2d8858e820f0cf4551404f89ce2c3a015c29b13ba041c1e685d50a4200ac18483371b5e013c25986df8bfa04de023804b0951013e2cf8daf0aee0c6422283cd009e20fc4bc8d911b6e0f246c681b9116636d45ca87a3067a3572027c0411b56167c3018653088a0bbc07186df1936205c2a48d65072a013c5878a890902358c55a862b08d210b42ec827d0d0a30e461285130a4a1b9c028811307be305c09b481781c6167c6d786030ca615dc22283cd1096258c6dd83c90c8635fc44c81b909e214c42428a170f461ebc28589d50d7e12b42be80fd07a204da36fc59f0c0611143c0877f0ec2271c3c987a70c560a7c36f884b12c6205c0dc8cf8902f258c425853109e233e236fc549072a27f219bc309020e36ac2cf86030ca6277418c8445079a1754290812d102e1b7c48485fd120e0e54544833693fb0f7c5bf8564866f28bc619404f8fba1f7c4e18a4b0ebe013c6c94309820e167c30189dd088a17542e18d59168e360c184829f0c5628bc6af4309849e2d8410a8d3c824b201c343402b820e27742ea8bab024a360c2ea89dd020e2eac0928d59168e170c6b3859f063211141e6890701c600ac69e8215066d049618c83091b7204945aa890c8613180c329804710960c04676833d1aad04966d5859f063211141e68db9130a258c48689fd058e0ad45e28099024a0c226dcc577079a0f246d5859f0c06194c18c84450a4236e467689090f821f1c2fe8a4b0ec6241c0278b3e93fb15dc1e48521130a24342fe89630c06194c4bc8dbb0c8615fc3e1880d0d0a1a1c285833d094619ac1be81ab13fa33e26ddc963188233e66bf88989757180c32989dd0baa1dec4038a2f0d0d27760838445079a17540248235045a0f2414d86530c06167c67c85c31ab236ec4ee877b0f02201c3c98ab50bae1a145d5850b1b4e34f24eec3191b76175467c8a190a42041c1e680491ab217f46c880e30b860a6c2cf8235079208b41108445005634f40918da7060a06a428e402b8c06194c10e89dd0afe27543ed8ab50c56175c14f802b0ae9277632189dd0ae127f62788c410a62190c4fe87a29b7733e46c1c5c316a933e6083829b1b56167c30186530092088418c8445079a17542908d83130a258c4868d7f0bfa22644bc81b909e214c43d187a513aa270c67c4d838536175411a8107079a01241e482211b0636e62d28319088a0f3429086530c0636bc6c68ced0f821f1c4ea89c314961d8c3d587db156a013c6da81b90bfa36de4ab8d7f112536d6222853108ee139c2858d0b1b22248e49188b2809f15242d280e3072a326c6b183df147a010c216804e9b07041c2d285d5046a01241108319088a0f3429088fd1052240c6c186530c06356467685fd0f821f1c48389c314961d8c0718395167e0f7c51e804f809e059610481649b672d5c5fe491780d609ea014ca5304620ad448b8029049d0a6e6d98d59020e0f342ea85210c32213c6c185fd12f636d44cc85c3053536d64b3884f088a28ec6bf889a9b6735642ea85b9046a19cc6d8c58f09420c1a6acc107079a17546ac8c6d15bd356618c81070baa35644848dab1b0535666d7884f12ce356445d8d7f0672226a6acc445130e14444b3884f1afe1a4c44d8b9503720cf46ac4daf9b56256c4218d7f112a)))) (q (q (q (ReplayFast.packedGroup 6 0x286433789630b9627cc4a183bd12b6342c4da8b6d12ae21bc4af8b3f00ae0b4c0b24deb861225bc4b987f3100e1f4c21a843918e637a64b385b90b11379e4b98de5867e23aa6e6c5bb1b990c264758309064e2412184c30912e532be2258cae9baf0c5c5b2430986120cf43f988070fa6025c04a835b1866259c11a8dd69bc71194072847e9bbf1cf419d4be781fa0c02184c30911d5160e359875886130c2446787f313a210d421b82d91bbe160c437831716ca0bdc4ad80fd0959160e197832d112222c42bcc1db11550c2632f87f3100e27543e98435086610dc4b98b0916b2259c2ce8603060631ac475822119da160c4b18be71bc6369c251832f0f4222442bc8dcb09ba0ec41844de3886610dc4ad851111d6257c6e5832f11212f9e5ac896712e62c344ad8511077a257c4a1869909a22f9a35cc6b9101937861de849897af08d42dc8bd69bbf0d244b943d387a61aaa6eec1db06e9376e6d5894283f715340fd4d0d9a1a18aa6ecc4d317cd25ae07e849e8fa71f4c19388ea8fa71f4c4b584330872241416486970c6d343e10c8d0e805b0864016827a9baf10d421c85929b330b646cc4dd38c9625ca603c395180e199a6e4c4fb0a792f9e0f38be68fa732ec4b588b10fa61a5c6e94a5180ca29425dbc31d15c11f4e458896b086610e46e4890505922edc31c89630b6a1f4a6eac5991ad91f4e3e9896691ff0c34168834111fd1f4e2eb8dd50b92171c4b7864d041a2b5452587f50fa5375621984391422374e1998904976f16fc1648bb68fa71f4c4a14dd185ba040417c4dcf8622233a6e6c23517ad187e313861f0c49372e34c81e10a02150a4f0c59d0c9a0c444f08d7c9b930ccc4584dc7842a084c2fc43698c060da445b82a518890da63018369188a371c45a436986ba0a941b48dc79b5622b2310c9990c42263a622c5e11afa165c62242cf842a170c1674dc59ace2e346364dc3899e12e46364dc1832204e217dc97901c621da179c2fb0c820bca6dfc39511952ffe4ea880713e631ac1dd8bfe975b2eb43444a059996036435347d181c621f22f3c4010fa2179a39fc73f140936f613b82730bae08142b14dbb937a2b526dcc2d116c936de4858911120224546d5890e9b6b17dc00b4db3874614142444daf898213546364d99869223fa6cac09d05d905960718d0902ca0bb2069c0d3183d364e30d86070a6214ac0e08c249b17143c342861b0a55359634b83769ab3169c6a7c39502e9352e5a286629a7b0b241bd4d0f80e609ea682c68905161a125b7c9c316dd340e164837e8dff1bfc67fc5ed188d1bfe34b84d9188d072637f81c899f7195c6824c7b844231ea67ac76307ad20c6642883098ff195c63f4c95993632524eec38513b92bee1c38afa945b193c5164cf18092012c2c64831885e20c2416c3831059323664d8c8c98ff321c63f461f8856187a241c48319e114662178518992b10bc64a4ac58cb22b12561c5a5158510f6217843c96fb10c45be4bc788562f1a3a4c30f0e9126ce32e89b28a2f10bc28b48c98e822322612c42f1849106610e841893bb10bc4ee4cc38b2e365262cc00f18b10e7e1c1839e96bf002c5af4c91870e33d2592c59f1a052bee01f8c9094af31c452b483f907e2bea573c5b115cd24ee0088b248df3165c49d45f18be21be2173c2bd05cd2cfe2cd8b3e8af317142bc4cb98b8a362a655c12d1a6d0cae021832a984732ec6114c6999562452633c697185128fe4588a3e923b25bc48e4c11982223e23f7c04b0fdd0f2e02583ca8793012c1e448f9803a23e2314c973001a18a2604c46708d21acc3ac876f077e330a5f4cc6709012b161de84650a92166c1ca85650f6a1ef43c387630d7a12741ed848101fa013406781548a7701940ac83fb0a7605524e9c3bd12a51d0e14f8c688e5b0e5c10785648c5325cc00b80150f6518864a58dab1309187e310861e8bab0c9c00e45758a221cb21e3c34113a501ae2cf83bd00d50a8605380a50c5101ae3c389d51a9e127202bc02b063a23e4015831d0baa01ac4ce88570632244c290861900ae0f1c15083cb0aea0c742c345758b8a215c09686d508322c943f1885712de2f14181823118b110662e283ab0af210642ba43c79316215c4a883c71b56268c09ac2350535015e02b802b063a1754035899d0632244c30c812d0cfa268c3a18c6b0462204440787630f561e4c2c38ac512a211142cf8477156a04d42eb8cb907bd2b164b788570b8a2ff436ac2c717d1015e015831d0baa01ac4ce80570b0f086c2a8c32d117d015e01585d5063a0c64489806b133a14444c58743046225bc42b8bfd025a1754015831d0a1614444c5806b133a0c6448982c70c3219f43a1822d00ae095c2e288570b0e12b407e8da70fc6006c4a884450b2a026c11089a30c06194c28982d312da215449c8ac5076215cc2eb8ab50fb61f7c4ea88070afe30cc64086430aa21b3c35380d106461b52562c02b0baa148418e8319122601ac4ce8511131604b430c867d0e8608b428582c700ae095c2e288570b0e1374251405790ae018c02b83c91b4e1f8a3a1c96f10ae1d0c5848215178a0b1c12680ab065a22fc3b8c5f504f51d0e5a3896f10ae1f8c10e8771058e302233ec23513fa16c401486150b1501ae18e8319122601ac3a188f9065a22fc15d8511131604b41e684450b4a) (ReplayFast.packedGroup 6 0x2ce071831916510236325808d016610a4489869911f20cb441388be8853192c18440b38cae192c04688dd0ca6268c11a865513162d1c05989a70b6a23e419389130592285c2a840b38caa192c046898b0cae237432989a301662654096861900ae10a4489867d133a009c07186570c96023446e8653134608d432a898b0c7e1904638830719b227f407e8bc312a20e543c889ef0f0a01343938b39049910a6046864b132a1864059896d06ba10e419986a109ce0fb649b88be8167195c325808d0ca619544c5897f0a7a0f341f684af09f6122448e88f9075a1f4c34c80b287db192c32986570caa023446e89a3131610a436f83ed134d1b7e11a85b51b610fb6325808d0caa23e419389131316195c46e8653134610a44bf812d0c3208d45a3832d065e22fc44f83070576128450b8b7f0fc60b9c10c80f5049a0fb45c84429811a192c4ca88f90caa192c046865711ba194c4d1823512fe14f41e6812d064e244c21489a70b6a1a5c16489b716c2019c058837e8853192c0468655131625fc19389130cae2374329853d079a268c096861900ae19f44ce85a5065e26744bf843509121e841b183b7040a083420e841f0ed622fa1b1c489006a122a059c32712250256281891c811b023432b865311b216e43258b550dbd023632980b3085219544c384bd129a12e44c884b312f624c44b2864b0c7e18f41b185950cd602342e18095088a26643c0877f072a1d844e387a707ae15841e185d70bbe17643a9886f0cfd0d8e32980b30c962d54189c309121d02ce21480b31b862b7a059c64b0b7219bc05983091b2d02ce09684290b7208d44758b550caa192c31f86410626038c1b184bd169e2d1c2fd80b311f20c9c485890d1202015c2d28395088a1e443c287810e4e1d843c982ed07be18ac102874286c7192c32a85b916aa0c2448443138b7208d4096836312ea255441e8921120e25dc25e8b4f168e070c4a285fb088a02cc4bc85a506261ebc3f384770c561894287851305460aa42ef85d9141502ce573883f016523ae6e2858e8dbf0c2446244298852194c31186df1456268236fc6530c46264402b86df12f6038c4758655130e18fc3388b69129a0f243c884a90f0a03f435f8b29119f1a4c48740b5816a02ec12a44398c7e33ac3bf87a70f0a1afc3a5805701c619040e18d15165210e4545813f0a62061c1548d688dbf194c32b8655119e1b7c48288d88dbf194c32a88cf0dbe1a4450949058b72359a36fc6530caa233c48283cd0dbd24163118b8b129923ae3e78998919f188c4c347a18c7a190424488cf091514f64c58951096214f427d87a10911233e067838f139122c61b88304912312c44d7486f8f2a139c6a34827926e13fc48e47d3904e107433f47a187462472340c3351129187619a889a8a7b268c4c588dd12a20f146214439838618fc67587850efe1d2c3d3852d0d020db221bc04b14c110d64bf8507113d10ce296840b0a5d0f1e2838503124d0c4e35f874b060e0c0c07e833d027a0db40268d5086130c9c47c40959346261c50c85cb142626644a6879112f502364d185c71341009e013808d12de25cc329865712ce2f5c467408d9ba6009e3e98309004e25bc3328661179616a44b389431b9a373a013c433086e02544af8691004e255c2628dc8804f02544af86911a8a259c013809512be345c046886f0fa6170c2e5896312860a960718b24811b1a444b987d3086610dc269808d144e351429e89430b86259c27384fb077a258c4ab89f3072a11946744095886a10e404a8de8812f16e45034095804e25cc3e98dab1286172c04a8b8d12ad025604a89731122379448240958fa625cc4488905004e36ac4a1808d10de0a9446784650a22025c04a8ad710221e3c24d80fd0c390a9628883410ff227c456b408d8b9613545284027886a10dc4ad80270982128a015cb3f149a1892013c435086e256c6858957112225cc21c802700562d3c4b38b69128602344af869116d502363e9859f0c06175c4378905088a18943ee8a4b167e258c69f85f5054900ae01385d712b625cc3e98891120a233c1a0802b097a250c25c895f088a246c301859f1abe1892015c435086e128a013c95b11d61a444af886f12e61f4c448890516d2250c48d85770c06167c189802b0fa61a444af8b691286111443781c3054a009c14f808c854b1f4c22281c311620a94046cde7078d009e21b84351b4e2da4348808d188619ac0138da10f41009e10c8257004e09ea1e3cd0d06d90c4e4488313119e2da443789050d22257c0e18973086a025c04a808d086e12b425180fd024e19ac004801300ce08ec12a829f078d246e21a84391bd123ae5b5895f11d635144b348eb96d2250c3e984450b3e10d421b8d0b12ae25cc3018891120a28644b18395151231cc475489192e61f4c3498d4512ce22444ad8b6916da28645aa894312be258c2ca844512360cf45ca8d8d116122463498d4512ce25cc3e98891150637646aa48918d2635144b389730fa610cc21b886f1b06258c5aa85cb128636ac4af8dcb1122330c52489569aab376c4af491b8fa625cc3498d4512ce180c21a84371a162db44ab895f072a11146aa4309861223aa41bc4d308531a443384309861225bc4b987f51496270c3ff87270fe627543e9891b106e10d421484371bd624143498d4512ce)) (q (ReplayFast.packedGroup 6 0x200c3ea80e915912d36087890f097e24042d086610fe6201c5a68688900701640778ac8839b073418446b98b420ef43308bbd093d1a062d086b8839b1a0408781cd01fa047c5f288031c060c6c33287f30f0e201c344833f11ce34a447741cd8d02073425f8be5899625d418d86650fe6201c62488ec839b0734285810f079212b4401c32717c907365bf810f07921a046aa84d701e2141c6c3831b039a199406687f302ce201c2fe833d0d1107360788d87063619943f988071006053c0e683270bfa041c4774803808a016453588029b0f017c0ec814e9aab12d45358de51b0d31d619f88f89593053c0e68d548d032b2434080fd18ea287c6edc5111a7f37c45634c7595921a0425f80fd18e9337e5de866498eb337c63a85111b9d31d63f988070f0e32d463a88ee99bf0c6c3324681959201942398681143e14446ed889f060e37a41168d3e8bfb24142fe83008d0312fc0328307045a38143408305067a144418d8cde9c0b37a40a780e901de2daa564c10f166211cc26b811f159203a40778307045a2daa564c47309ae0f245644e03934623d418d833f19bf337c3324d87823e31c418283071bd20a5c0a7805f1b0e0262564c11f060e37a4564822d029e01645b54e01913e13344494dff931613344ba4dfd8cfe142452f4dfb870a0e1c49285110931378e04f81c89b5b00fc021849e99d701146754d238a2232d266cc4f11bc528e64848807046d043e51c810f1216245411a8dad121208dc408880d0f1e27fc33085950536132c4838df70776163a14dc90118da169c14d890c821f37e40878b3099831fcc3304a2f80ea23ca11bc235145e2a8a087c32711f60c9c11b8a390cbe043c5a484cb18da2a546918df30d41043e18d86650ffa1eac3f982350cbe15dc177812d08e6135c1e680650b76043c12a82af057a163c0258cd9013108de11a811f168e368411b8a9511ca086400380ef00b2330412644478376111a6fcc32711e137de28887e4986310b461845d1807e010c5da8840821f0ccc4038787116a22a4457851108ca32d424c83c10ea61d643738df70a5a10cc274879519e62a8c2e88345058a0b5c0874df786c22a8a6fac80718912fbe1ca8a4b13862fbc58741b5836a14b24f8c511154627c45634a399472330a6f9c2350b6a163a56dc77f15b537c63c5880d189223e251cc2351b5e28e26f7c9471bd622326f6c985113237ae2888bc29bd3052456e4de781d203bc3e6468f8d1e19ba6f2c0e901de1fc26edc97f178711945064add83b214f2564c123019a2b246d3408d9786023456e4dd9864e23d26e9c32711ed353608f84b5125e35341c64a0d81ca28326e7c32711dd373619388629b9721ac1ca877c9b93140c4994b458bee09ea046cbc30c96023443f864f131a36b45a24dc5846a256a6d8c1e30f420c125e1cbc31b62268c32989aa9b8708d44ad82549b632f0c6d889aa9b6b14742564db1978602346d8887c9b67033c0a74db18cae237432a898b1b5b047c1004da1846a0c02637c1e303a602625e1cc6f011a35145e189b50cb931be3498c6e9aff087410a87e29af7086c53f4d69896a2a9a6aac1d9013135460068015002e1f126a3c1d91a7f053c68ec0ef01d21f8a68dc2b7136d2aa617382bd15521f8a68bc5071a3534562fa8572950308b45404d0d843a01a401c4cf9811607b2675c061013133a643f865710c131be6378cc38612244a660c743029d300e02c8c0302aa1d0c019824c98df02342ea8865122a194c32a890f121213043114c59823e31562548c438ce62ff62dc85cb07912f5e0508c248ddb08841dd86ec978b1754487465d8cba194c32a8986978721fc329887897531c1c3f147ef8b261fbc2c54b9181da33e25c6cadd13552cc65988b7f866a0c9c4424b6b864e23925a4c90716730c9c4764b3191c20cbc4434b29867222ea56fcadf0c9a193c4c34adf931619644d14273864a09641394a8d8a062962520ca411336169c4a74a418b52168c4a545fd84620262250c17f0306066405681ee811b02342fe89ab168a2a34327898d15ba08d458c8303060e259c34b83550942290256bc06f13012ac62588db2951b0234545cb2f12292a261e183d689d713ac2464a5f801a005400b87cc94b3005400680170fd90eb61d883ad14af1014528c015002e0e2a527c015002e00343e54a4d8672227a513c3a9092127be00b87ac92e70eb42474905808e012418045fd8bfa023458c48eb931e2cfc4c8485b92ee1404449465d92e626922fec08d0bfa2604046806e8bfb02342fe88df0cb619744d28905131917f60468b8b1692148442d85fd131a19644d285b9046a23aa4e4c221135f0cf418049738cb226324b7c50318391d7e3af83d692cf01bc4e2867909162602448c4fd1121009e0138bc292c7009c6da495f804e33021f2c02707c91b6e01386da92b7009c6bd4957804e36b24a1c02714bd24de0138d7e89d7009c275491b804e3162437c02717f920fe0138a4e89db009c2764827804e347211cc02704710ade01382b68fcf009c63747d3804e3152006c0270019005601380148f5f009c55842b1804e0ac200bc027002d1e860138bc48e87009c52c46df804e2ea233ec02715190ace01382b28c83009c598453d804e295a15cc027057102660138098887305ac0bd4429865a23e218cc32f11f1) (ReplayFast.packedGroup 6 0x8dc56443b58cc20eae6028c6a856f28d4079838c846f006c11b891310560adc11a86d71212144451c87f30cc20a6c0328419110e0eac4838ae7022e0ed220cc82b14ea17c41dac11b076a346c55542b78036243c20c83cb12122a1415b8886875713c466c877b0efe1e1c3d38cb50f7e14b215bc5110bd6240441583ab121a166433087f30fea201c4e18cd9120e2b9c08b811b056e31ac4884ae780ca29ac0aa8a35157f03cc3ea4a858a2217ac480806510560eac53a890d01fa166433087f30f0e32d455389068bd716841de85ea94eb17c4535815501de1f5220cc01b167a10dc20c83c88d031a043304237846e2cc21dac2350b622b9c53a423780360ed433486d7046a08dc183898b01fa376c553897e846f0c6c57087f3100e08dc6e746d7846a047c59e8b471b4229ac601838c886f28340748436856f01942e482b700b61b5a540c2b704a92726022815492d7127c1de8944876b0ed45bf490581e61f8a36bca9114c10ed636b8065076a006c2f88437154e24144d1898b12fe152423288f905a631e4624490580ca17c418d8ae10fe61e1c4038dcf0a2231244768cb501fa29ac0aa80ef11c91b5e5bf801b07922cf436b801b154d17ae2f586608daf24144d186d71315241618d8ae10fe6201c6e785111892380c4738c11077a25aa1dac3b516fd0eae03285c515020fec1fc83ab14c2045c0ab80b90a79106600d8065023e055c67c8b0c876b19a400d83b508320f8221bc11f141a2cf453580ef0719106603285f10b8a2a04530843701de0f2c57a84188cd3023c0488359120917c608b80e902a910de5068b3d01de03a421b43b580360f2459e83b5130a26744cc894b0a220c6c2d08abf077a17ae4b587f2876b006c334821b154e17d41da86a113910ed610d85bf150a17c42f58059076919a600d83c9167a2a9c6e785111c06373c36b831b153219a43f98df518211b5e4a8897f1a5223e2334cdcf0dae254433488e68daf373c1de86d70cd23124686897e97d336ac3d64b578b7a22ea4e4c67f0a1215cc00683b492d71e1c4b589c895d70f246db8b3d12111ea65b183bd0f512b7644d889d1b56223252ecdab12e916f645a88ad1b5622f21f9c3a70b7a0fca506c11f02aa054c058853c8cd3312460286688d7302a4297468f8a1e32b21f0c32711e5006e00d8a8a839b084c12682af057a0262087c9a91afa230200dc1cd0036043c4c8890b07c229ac52e81cd0036043c4c8890b07c21a3c35c484788ca0e545f486f887c313044c184d512920ef42668977108e211449480fd022e046c0a58bb50f1a1e2c3bc8793101a283456e829f056e264c2cf86030afa18ac2a78449087e0f8428b8c6a95bb2a4412a82570fda088410e8b63131d28362e185c7131e1be44c9468f8036211c6c3868f060e08c404c816782ce0332347ca6b00361fb402c8adc8c931be43bc86488037073426684d50982043c00d814514d61a3c48789091202241c28886c7077a34b4443468f899a1304347897b130e11942888a0d113603bc07487ca8d1f13543478b310d8f03bc07487ad1b562d2c00c468f8982379c598401b839a133426a84c1021e35bc07e8047022e046c0a5801b121e24244808db7120e14441de85c7056e2b1c548825504ae1e343ea8221043a1de4616890c8037006c59840698b8e37ac28884651bde28346d5889c803735bc07e81cd099a130432f810f003625ec6ed8986803735bc0a5811b022e011c07e81cd099a135400d851100d225146d583bd12fa127c2e382b70f1a2a4412a82570ef21fc4110821d16c625e2034c51101fa197c69f401b8296046c08b804709aa130432f8dff1bda0b3c58487cd0036251c4208959025a19f404d8b5700d21a3c12b8039053e0adc575838f131231342cf84450c061b1c3158053185d1a3e10e868f17792bae14f82b71312167c6b042cf808e0bfc12a828f056e026415e8bbd059e2bac3e64ded928e165433585c30b8e26144c484450c0600ac2eb8dfc9adf073426684d50982043c6b7890f121224044838dab077a37dc3c68779060e0884616890d1b2e2862696c0e51a592b7656e814e9bd725146f4cdab12f92b6e2788adb162137963e687f11bd61f226b7c5d5039933e60cd8cf906b135566f689789a5331241de8d0d90221e3c6fb4be59b560062310c62113352ef64c283691311200e003805910060abc10c8b4d846209320e6c1cd159110661d58d0d08320adc65c4ac99bf2242a52ec6b901de297254ec6a70e1608a24e4c8071391297607487ec8d730cd444b46818f561ff20e6c10f039a1a0428585111212047c25f83c909591a060e68913021e243c34080fd023e045c08d814b1212297448384cb0d72240252ec9091056244c2398cb509ae1e1c3f98661179616542cc8911121a0adc5408cb90fa91a060e68913021e243c52e8887169a242454e8907099624042d083bd0d0219843f989c98f0e275424c86430d1227242c04a9d9212244c23984f101ca119426b847f00ca270c3fa866117961664488890d150a2a7252ec1cd1226043c4878a5d120e12d42658909120216841de86811546198419e87f306021e1c4ea82211add29760e68913021e243c2398b4d1212135c0328bbd0fe6201c551833d14ba0c041188ac8977b19845e585950b3224444868a81159208c45434ac99056))) (q (q (ReplayFast.packedGroup 6 0xecc48882d1105620a447e8903003600e447087d5069207c4619880b14960b8409541c58182020c26084d51b5e24245a58db70b721902060c5d5010500e610c803881072d240e2871b01821efc04147098b322d72186c5a717dd020e48983110cca1fcc4038aa30105088e0f9822a8107244c18886650fe6274440d80fd10121fd44e187ff0e4e201c41488fd120604b4484878f114e088c18684f101ca160c5338a33004a020a186c8a712260c4433287f513861ffc39387f3100e0b4441488fd1206221c108890d0d16020c06c846907c23374533422392260c4416881f3044a088c4878a7312010ab61b682ad0a6107160e28308836b144c0da42ad84fa0ab20e2c71b038a1c6c1868ae10fe60d0406085f88d17039c684448d8fea0d962d3866081832d243ec871b0182244c18886650fe61e1c24684d7121237dc3df8364891b244c18886650fea270c3ff87270fe6201c4e8882911fa240c168812d092612fc480822305e624341ca8209041e0f840418ab911c10f8606c8ce081071ab435386e50222020c03f8d8885e7084459842239496244c41488fd12060bb407280e701b2221c108890d0b4e0e545f7848d0ac908462fa821b124a142460e40c18612030438d81c58cd2373a060c309097e124c38d87d9025a03041118211038a0c9c47341c5861a2b843f989d111fe33ec3fa89c304ca04b417981c501b211a4240839507c10bce1758c9a8423083c1f041c583e60d0457087f3100e0c544e882f3038a00142d387090421088e1a0830d15c21fcc403831513a223fc67d87ff0e4e12fc24982d1064e0bb407380d90446239a18ac431085e1a2a111c12d022a2b843fa8a4b038a0e0c1c48565125907161a08ae10fe6274417987fd0ec61ffc3a581c50a260c520e2c1110dc21b9437186a70eae088c11283c30d622b345c240c1861a2b843f989d111fe33ec1a082650bea086c0e281f30fe6274417987fd0f561fd44e182eb124a139c2c18187090a044401280c10dc107163f989d111fe0c3467d834105e61ff43d587f513861ffc393874b100e0b4417680e701b224942738ccd030e044437086e5140a088c36981c506da0ab429849258ada19fc2df86a08fb31d9c3e3c3330f1d0d96288880713a2202434583650af62aba3dfc34911c10d96288880713a2202434583650af6243a3c7c32d11c11d9e54988a68e7f180c62246d7843a1b5a1d9c11918a907665fe84a882571dd43968bf080731f3c02c80ef00e62bd40ac815500720764095809916d20abc5a283b28e37006c46286ed864e230a36bc2150fc11b1e0758abe8d7314442d645f993a2201c5d6881a883b10742fc46698a220c52221cbc70c1e1d9c3ec84430d691886062881a86cb27443c3880706c918765be86868be3119423481108b07036460f453d8b6e2cda1b2c8091bee1bb434542ad815202141b2871b05590ee61dc803707f10bce01f804105e514ee1d6848e806300c41db448d8a9a152c61d44378b060f0220cc399145a0da620985668393029c0e44359814a1ae216dc43d07ad0b3e3f98807154503063fa89c319961fcc4e886a705b611a417b80c108fd0a8e45c8395115909161a0833f118508de6d180cc806b339401b848c803700d400d81ed92ce2c620dec7f502b2270c0678b2080d3201c635403580360bbc11b87cf0c4600d448788fd105224340f6890700d2013403283c912022cf40de890883db188c5038b8b0b8e2baa034ca8f0c46316448489070f9e24344878aeb12022b14102820d00d2229a0dec3bd0b3604b42328395158a0f6c104820f0eb61d743c389c3176a1264240819301821cfa01ac01b046e188c01a8df880d3171c53c4035846e006c3e7803500b201940348a07048a0c1c0a18ce480d3006c11b803500ca0f2459e8059059e1f3c6aa81bd01fa045c6f28b0914560cf4339843700d227c44bd41bd860e09143394035859e08dc334801b0f9e00d45038b8b083216542e3862106b2045c08d81bd03da18741518dab1b360da43d68221039907b63e78b8b140e16542e3862106b2045c08d81bd01e605640f68bc50546366c1b4822105cd0a8e19a889c837b188444a8959108224944c38947177a26240de87cd045a07320dec4450c0615240de80f3043205640f6809b015a0b9c01c8221071e33b43e087c713aa292c3d587db0ac211dc4d88d730c56176428982a314150d660aa8a6b01d603cc3e687ad17ca1f2a01ac2cf046e006c3e78c5907960d6454185cb16f614ec01a83b886b308dc00d87cf059e31646aa8a2b0ce60d6421bc89512ea251c4c481bd15b50d66288806912f62f0c44d42cf846e006c167804d00b2017c032835900ca01643e780f119c90d6600d8437046e1f3c1ac80fd003a0cfc51586730c4216543c7898712ea251c4c48395088a31cc61583de86b329ac1ac853d02a50d660748de70d8e1f2a167c01b154e006c11b8a8f003608dc33484370dae046c07e85f10f9e1efc04c81d902b203bc1678a0d0f960d645844a0d8d8e08b40e6896b06662d5a3dfc231003a0cfc4b58a0d0f1f144462489f1102225ec3c787be941b261c5de81cd055e2fdc3e6496b8b8e2a023dfcac712d50b3e08d89871bce08b458481cd059e171c5de46d78be20f2c0aa8a6b01de379c3e5838b16f61b1a20cc11f141a29ac0758d4c846f) (ReplayFast.packedGroup 6 0xb142ab85590646139461b40bb8f4a02ea227c07f12160b94041801b0f9e241c43280e3105223f4481891307d61fcc3fa87fd0ff6270c52587ab0f2631844708b3106960d34190832d114e08444868209041e168c65e8175186e156c4dc83590d06187a179c5f718390b9603f890705ca1bc400d890b0f9e0bca1f5c66512250b9603f89070036242c3e782e507d613c444384e701060cf443280e30226243447082d306920cb417688c5114e1c7c39189c7089e175c1b58b2d140d113e584848304320c143ea8aff019212821f5c01b05e7219407189130cca1ffc39389f085cb01fc00d890b05ca241a05dc5310a5a111428880ba85cb1f3c43287211226038c089890d11c20b4c17687250d7a09765ec8b0f0175044e470832d114e086c1f5408380fe020c378807f1216241c00d87cf0aea020c08984f110ca038c48986650fea270c63087ff0d7e1fcc40387311222081441488fd05ca23841968c830d12229c51b85250bde0bcc13a813f121a096400f82090d661aa419241138036219448580e30f9e244c33287f513861ff43d587ff0d7e1fcc40387311222081441488fd08fe121406982e5004a1a2428980550372238419688a7146e17bc1798275121a096410483250d561bdc3644055890a14c409f80a319520f5422780550d961dca041c11300fe242c00d87cf0aea0814483886505ca0974470832d114e0fac4868209041e12f440589c30412083c25e880b149613a4277882911fa240c65e86b319ae1dd42328475121215842d280828d670b842ad83e0897b038c41488fd12061a1c49286890bfe23142928c390e92040435944839056307403b827916060a341318013001603e40c286db03050fae2e18a7e84bb0b94485801b0f9e219441488fd12062384196832f04ba1dec3bf89d10e62201c3d38c8319021a1c49286890bfe23142878bc715720bd4080853103e60704613425d914e0814071882911fa240c630847f090a034c5ec84830c860e3c012890910162044407879307d624341048b0f197a0e642ae86b30d5624043b78719097a17fc3828c5f19fa09740e082aa87d7170c1f547d98e6e0cea362c2091381120e2428c330d0e249450287d9121e17ec46287a3120227441ca82f5121a08844fd411380fe242c483801b10ca1f3c2ba89130cca120c27780e30fea270c63087ff0d7e1fcc40389d1154630cc484890f0226088411a88091189120e07187f5138631843fe87ab0ffe1afc3f98807105223f44818bd912121a243438c330a16144c30385ff121e110c29881c109061b14480813b01fa2aca3e7c865063a015c6078b4b122515d603f801b10ca242c48387cf0aea1bc64888d97139d15d600d886512161f3c500871f0e4a274440386f10d7a1eac50688c505a2006c432890b01c61f3c50284ef18c215d417a89090442044e41488fd18661a243438113121e14942fd8591027e01444804a0d900e2492503c901121e2da451c4a0598c220a447e89030d121a1c28986070bfe1f645e389010a6207042414a018036219407189f185da0b4c4704967873a222a492c687186617ec5a7890e82271a1c08986888fb32f644848689186612f42858bdd121d1f3e071882911fa244c33287210fe61ffc3fa88070e4e1afc4e182ed16e6191c16a82d715822a8c59585130a4a2e0c09c8021191d1efe6b8813c8e3711a4162462182121882364c46708d2058a362c01f01c611fc24284670d0e181c5be839113c911063b485ff0e090ab61cc8484838713bc22085308227144c5be40b58a1224ca03fc5d500fd02ce4dd8b6e80ff0c246fc801b063619943fa89c302561ffc35f80b502262d242738327063619943ff86bf0e961fcc4e8801b10c6045454a81c31706038c02680b311e601fc1a088ff14d20db41108d528167086c2fa892480ff0c6c33287fd0f56070c07187ff0d7e02cc5c187f513861c9c3f9807f0d160bb410486c5068a2bec15646c5863619943ff872701c60bb4104868b0d7e02cc3fa89c30fe6201c1568a0115f50ab666e8b2a80ff191c16a82d70f222cac1ce86a70d8a1b8402a807f036b324c6b84113864e0ccc00d831b0cca1ffc35f80b50ffa1eac3a587f3100e2744089834111fe06d40e18862836b06d466682ac8227006c18d86650ffa1eac0da83270fea270c3ff86bf10c623b408a81c3170602cc07180d30e422d44298801f0146121408983d50dca1b2402a43698a1e1a22095c3870706248459588668183103c1b440b5807e20f405988148037006c5454039842608bc128401b9592030401c801b0256242438d84cd012e28ac62180b51b6d1d5e2d38aca8e37030400d812b121223143df8913062219a61678664825700e425a812a8c472b7444a43b3833a14720e2c8db11a636ac46540b5899a01942e58b7b07f60e8c05a40c1818200e4095caa71661030601c80c1096a0c9c477866911f1030600d86ec807300e45a440bb9212020e5b48900807307140608083003628ac311803912120f2c6db80650b962dec1fd8415016b118c04580bb1b0a02d201cc0c1010628ac4888623121e180c41488fd0e362da433987cf120216544868445005615246c685d90bbe229c01c888709e203945888ac30ef61e043bf89d50f261e9c302862b17ae16b201cca2b0c46243c3e7890d0a9219cc2ca8b691202)) (q (ReplayFast.packedGroup 6 0x2b9a596c5d71a1d2bd660e8509110d2bae04f81ca95cf160448a4add9506240256dc265146e343a569c8c5195627d2566c511093d09ae135862a95971a5c4a14ac9811a020c58c4ac18a0e19fa2e0c5c1166d2afe283896392c619fa559cdab12112abe04685a3063a198a54dca9b15571e3c4534a9b8066084c3ea80ed166120de41b801a953312cc24447bb8f762c8224ec465153214543b489bf0eaa042c1e0849c9533119465a8499021610da546c0f501da1f520e6c22d0399272618488bf0d26229a35bc08d072a169c33386b70fea03640738a4b140a2fba2f3c04713910d1e315862d0b9e179a0c9c34703261e4221fc43f08921872542cbfd1a152a061208b4694f3085412748ff91fe2cba31ac20f0c6908463ff87f50ffa1afc4e187ab042129d616c8dd6940b13bc274847b1409295e16f83a0948707e40f9856294730e744df4a35895a0f8c1e442ad89de0ab2516c2d105a6230a515c08d0cc9289e2d38667137a353a506c0dd09e22d42503c46708fd06260c48dc087d72c8468c83ea8fcb193c66f87e4873703841cd4a058f52159228cc64b0a321a2247fc3090c960c8c03f88fe93e31a1c34482890a3124163f98807190d18861ae8b4900fe188447fc3331ba61a541938b7f0a0234e2122c2450cfd20961ca85a70e9727bc3a4c2eb02e91d1603f8dd28ddb003c00387ea8dc31a5454d46218612192c1ae801b064621c2113c2f505ee089c1128b7486c70d8c24483a314ad162e018848e8697195c1a54581811a020a2abc08d0c410f66110893e86db03d40c24361808600f41ee435f81da03d43f6434d900e27445d68ab8868b03ac48243438bee247219fc0f3144d0c7e01b838a85530eb4244417d806205f20d8c1b110f509162f68932836336ac43941ad808601042c0407f835a01fc0718309066a06c203fc1ad08e60d7419e834506860cfc122834d11f2209404680e300fe199419a87490a420d7c1b081150fe61ffc3fa87fb01fa201c35f89c30f262e0c1548da111e90aa63018c6b0c56028c28c41c9918e238a0dfc383071224b42d185648363192c0d6831f0cca1ffc35f8c53035a0c7c32586650ffe1d2c0df87f3100e1fd44e186bf064614840d841ad811a155c0d6874513fe199418441ad8dc206b419389f1114906b62ab83d9064607240d683090eca1fcc4e888ff04421e4407e880718661a24343850b0bf60c9c47a8bf90fdd06b60d686ec83931754370887d10be07242ce85a310f2280443b41c990c606b443082d90baa21f42ab83d90646148419a87650fe61fd43fe87fb13a2201c3b187931b322ae46408c730442317443c858b055207241b646e184ca2a522c5c80710da205404286d30e1e1b9461985f1045607e43ba41c990da20540e486e10c5617ec2c585930b760eec1ee886a87370e6c242418f900e27440c7818d15820bda365c5ff0d9528062d88d7a93e323e42ca85a31af623ca0d6c55707b20c9c47c81ad0fe6201c6e68c3311ea1a1c2fd823515ee1fba31fc4650c7d27be2d38c06939f0234696425b8bb6096a390c31d0e411f762dd87dc93831a5c4134217842e345231fc63f181126ee0468c4e924b17fc6c945f9811a17e2221c431088500ae2cf802a839310ac0e447a98712335a32cc6590f5101ae32c806a9037165c6c648098caa37da0e6c01103991f7625f8ad28f9f19346ea43eb8cb20faa3d2c04318611e6e32c8b628f2b078c5f94791811a206a3b9c08d10111bae27d8a8c8063107c01843d9867e0d04461833518ea0cfc19e83d90b3a2d6447a43d9867e218c4428557035a1fec3c987f3100e275419181dd0a020d141a1835f104a238c474833d16b22c3447a88ef0c0618ac1ec843b18d6239c28584d10a7d06b63318a990b3a23bc0d688f483631a240d886ea8e93038c33287ff0d7e0d8409c47198b6215b20dfc1bf05520db2382c0fd17691bae34386890c0e1462370c03d1bc51b6e4dd89c302c91b2e3ca870b04550c86190822a8d9300543e546b3802a00344f746a98bee311a30fc1f5045515d61c183890ac1059e30b8638824304840b3416996122ea2066c1690199047608e81568aaf0c6c18444bd9b421d0c0ab44a180be0562241c2d311f1102e20584f4889f30cc6028bca87d711946f043d9877a180c2cf8c150c56189c2be840d0892153c505434d863623e21a5c9d1100e366463d868686470d74239808286431e6c38742e597f6108c5c98295852a276a12ec3d907be16841e14211946604fc0108054836b142405dc5ed0cfd020e03f80bb0de20b94041801b00fe242c3e7890710ca038c41488fd12060fac3ff87f50ffa1afc4e187ab11c22cc41a4834b069a0cb44538211121a082410786b30d4e1b8436781c1027e06d409c4113850e15fa05dc2e50106006c03f890b089e2cc447083490f9e0d2c1a682d3040a0cf44328907105223f44818113121a083445380bb09ce13bc27484830bae0c8c190825c864713a4277820f04122314071882911fa240c375880b094204e419180fd15f61dec18082c5046a290a250c1c10a4a11065be868486471f74375820f0412038c09c813f15f62cac3c8855d13ca028461b425d841e08244e186b30d56335c22040bb841a083c104834d06960b4c071882911fa240c12e877b0f02270c3c980bb03821b3c4dc86a708d2) (ReplayFast.packedGroup 6 0x2a8c081833d10f215e400d4261880e293a041c1c313322c144d6860b11362694130844708e602342908083040a070c4cc820d11760aec305889b0e52293a291c1db00ca12fc0ac4447811a2c144d086610fea270c63084730a42020c52587f30f0e25944988a3d18fa0e541cc875307822494404898684c32c144d081c3133226b4305889b08e626940468521010619843fa8a4b13861fcc05289651262213407180d901ce21e40ed817f02b613941758c6308f2281423e8399137e1ea416a82c4842f1ac410b8a0a835f11146b986b90a2213cc2978447035e11020e1c0a5038609844bd434798de052452a426192e6293a0e1c8f50a4621e4071808d014a11cc0e1889b068e19943ff872704c22364533820511fe243c19688bb057617d45818a4e84c323fc48781c3113623d419682611175148e04685210036023405284730386226c1a386650fe6274432f8521109e076c365814f0a4603f446c8791067a05fc1ba819f004d1b2e0e1889b160a268404680a508e60d1c33287fd0ec60134032894d17a211141ef838f149e17cc2b9824b0ad50d1e32f8521109e0c7418d831110f2243c46c81db068e148c032805f09ae1e840a9811b004e3772291c34703b6213c0a781590236135c01385c514f1070e0e18b28868f213c08f879514d62954637891b029e01643e541c3866a243c07284f1160a26840468d7b0b2a1714330894d0fe61fd43fe87fb088a201c4e187ab0f2631842428531035606bc0dd8bdd1349029638189a3160a02945df89ad0436165453f40a5934a1b744bd87031346033c0468b05134219843fa89c318c21fec3c987fd0f561ffc35f87f3100e27445df82650a422594498884d01062f5c5e28511130e02940e185230a6213c444d8347133224941048ba9147223641688bf110f215e447a833d19023664365868697e304fc36d862d0c4a02845be4a39811a148419180cf1386318458289a112ca24c442688f505a6320451c8879027e1b6c61b8bcd814226e25d4c31d062221e446c8a39823e03a40778ba8924b023433087f51496270c3ff872712ca24c44268a6918c628f446c8769072a0e744a6888b05da0c7443c81db17990d1e1328965126215542fa8347149e0a7c10d8b028a471b740468bbf0e06268c58289a112f619845eb8bc5019e1fd44e18c6114961fcc4038965126221342258523090a160c1c788f519022f1c35882171332149e2fa821b0ae5085e31a8c62814b02940e086dd12f61c0c4d1808d160a268433087f51386033c5e28525090a149c5eb8521064631843fd87930ffa1eac3f98807177e09944b28931109a23d464089b9186e18ac2088924814b1b744bd87031346023458289a10cc21fd44e180cf178a1494242838f0b06149c5eb8521064631843fd87930fe6201c5df89651262213443c8bf1113603bc07488f50f9632040f88bed014a085c61b862b1332173c2088a3897e31b744bd87031346033c04686610fea270c5e28525090a06ac5eb8521010631843fd87930fe6201c5df81bb17bb0234290832304ca2c144d0896512622134455833d0d0e181c5be89b9082230da5e2c6dd011a14840418703134619843f98807177e2f140d5808d0d120cf44554bc5960a268438189a30dba25ec04686610ffa1eac5eb80cf0fea270c63087f3100e24c4426852f08962f125ebc08d0e06268c33087f3100e320c47a4bd384561dca5e2cca308812efe45d832d11e9233e25f8bbe8e071c0c388c67f149e23d42fb832d11751c0e36e897b11fe233a36ec8f50dba268c193832f065a243c44d88bb0d2603d407689630f951b7647a86dd10f203c4197889a8dbb23d423980cf065e226c07a80ed0f9626940468b0513420c7433287f3100e32040f882d30ffe1c9c1768205065a22ec197889b064e243c35f89d10cbe24c44268bc511b20d246cc8ab9141e27d4343822b0202143c2ff870b0e221b7435382c5041e1c0a5e2c2bb109e09841168abb049e01342e6813f00c606ac3d08374960b23d4582832f065a226c45d8c29178714245274b059bb21a5c4874a8588b6022c2e4816694f31d3c12b821d17a61f2a3ddc0591aed1d3e1168a788c2f1a5c16485e90b7e18cc08b8a550c2d1d3644d860b865e23d228dc4b50915102627f8a4e87e7115c26183f287ab04143ff86bf0fe61e1c4e881390312062c4d943a1950a359a051c7bb1831008627883170ca2037433287f30ffe1fd43fe88070d7e270c3d5813f027228cc630852d160a0f540518105004210241d0874f0e9a1b34352851b069e182a582c4f116092ef618b8664975b0dfc1bc8357004d2ea653587ca86db01cc1b646c98d3219fa21bc0f10309098610d82bb109e17d46878b0312be09d427682610d91040e24d8499020610da317c505074618ba5c9c0650b76094a15bc5a70b4a1bc4489415580ca12d408f892f14d60adc0aa42238212038c168808d0ef61e144e887870e4e1afc6dc82f9176a0bb409d813903120a1c00f809f13ca02141de870f04452dee04682d305892dbe08c84a896c7025462d4b5d8d2627620c8c2f905ea06440884a5187520e8c52842f385e6229a5abc405002e003400a838b09112d1633f848f084200341db46418a422b9c2648b4518da19ac48086f1121236ac320890e96a30d241a64b4f8d222b9a5a2c4b30972))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c11c438b800e1f9a1adc0070fa50ac600382b08573001c1c542b3800e298207cc0070805026600387a08123001c3a1408f800e19f2043c007056501ae00382b88097001c04c4027800e009a024c03f191d011e46288830dfe236a022c513191614b201dc0db1a3d007e59e811f097636d2008c5c908b635aa007c60300d603f44d78d5c800f003c0038011008e007c008800f000e03e43ea803b0fda011422385cb0f5a11142e187c50092160c1778091011e021c025866b0c16180c6d587cd1a42288c01585e10f620d6c5ca40478f660044003800f003e111c2e587ad0092011401d87ed0096011c6d584a90f99111e2238b55003d012600f804b0092164c202401f803e215a2bbc577150914f62bb8616810714f404147198e32020a427cb93010521362bb8a3486970d2c04144bd897a020a0b3c57702cd212e6d0808290872d640414135826a020a41cca01010520d66058082807300e404146238aee188a417cdf301050a6e14d80829057371404148238aee2b7a40fc9fb01051fbe2bb88ea8fbb346c04147cb8aee2e3232ec5770cb91efe3ee80828e9b370c04142018402020a388c7ef0105025e04b8082895712ac041470393fa020a2c8c59101051bb65ed80828dbb306c04146c5981a020a14cc2990105184e6a280828c23314404142398472020a2e6cce3010516ee62b80828b7330d404145b794e6020a119c233010508be1178082878b0f1404145b58c22020a11ac235010516ce2da80828b6316c404145938b72020a2c7c5bb010516362db80828b1316cc041423b8aee08ea23ac593010510e62c68082880b163c04143cf8b12020a1e5c5770c250f262bb83ca872315dc2e642a58aee0f2212ec9b70105011612e88528077007c42b803b06122db4415403b84ba214c00f8011000e003c421803b008a0c243ea4045803e292442b403b803e215c2c1883900760044003800f0fe2011426784d3106a1bb447f882b0d3a0c3c07182231642286442540458022003c00387f1003e215c022804701f220ac5318d3b1a561bb441a85b90b86020c152884a84bb007c184882b003e215c2e38049008a288200fc011000e003c47280f91056007c36240f98022001c0078b6a803f03e400f81e10022001c00788e5011e0cb421c87b100ee101207cc25d0022001c00788e5003e03e4193882b065a29bc3d8425d8022001c00788e5003e0cbc3e4832710560cb43d8869908e904de1c8825c803f160c18883cf0022003c00386dd0fe2007c2c186510cca1ffc39380e514ce0ce410287110f61007e1e78007001e00443e48703108604dc00f84bf106a160c32883110cca1ffc39389ff0fbe076c0088007001e1fb40248045008e053c0678a67040a09341298711053e0b242ca881f10a609bc5d84703826e001c00780110f92076c2c18651008a011c18886650ffe1c9c38182051b66299a381c7030e2301240228a308e07160c32883110cca1ffc39386dd003e197c24984d70092011440f8703019e299c102820d04a617144254703800e003c00887c9026e076c0228047029d1b761e781370022001c0078091011e021c36e87c9065e2eba36ec08f001e03c40ed850716650f3e09b85830ca2006a09bc1371086012c02383cf09591b2e137862c879f023c28e41378b06194400886ed062e19943f988070f0e274400f8007001e1fb432f849309b604dc3d9415183821efa09bc58302121444566849b0c8e0be4679857b0bf6213c2dd8cf0803f007c09b8842803f00440a886ed003e001c00787ed079e1eca2d5c0df1a1111b65e381c10a610f3e2c183170ca219943f989d11b72042416882f9050e1ff43d587f51496201c3c3882f00761444566835113ee14ac24d81c108d633cc2fd857b109e110c3d28cf10bfe0f3c3ab88530b56212a00fc5830ca200440a886ed062e19943f98787000e003c3f681371086007c06784e70b060044003800f09161fc43fc851100dd007e3ff86bf0e4e1fcc3c389d10b060c5c3288011000e003c08483d5027604e404f8525093626cc323846d05f20a1c533801f03e623222f3c317020a06cc57e4151808a011c0ab85e70b06003c00381510ca203ec0ed801a82a30044003800f0b061944022804700361b2c3e480f103b60542365c6cb019e179a365c5830ca20c4433287ff0e4e01240228011000e003c5338339040a28c43d846c5865e1f22305c011000e003c3d9458398e2208a23ac5070cfe17dc20244478022003c003840996d61f5211bc01704c5070e4e180b3090a281c2c1820f0d89020e0418dd9121d020e0e180831322102411b41c3810626444bd88ff121e1a640e1440981061a644c843138ab611d43ba42618bc2028211bc4fb0e21070e041899108121c42052c065023e36c446740a1841a3652041c74d1786020c4d187110d260c4a041c9a5010625ec130808d160a070c4d686610ff61e4c3fe87ab0ec61fd452587f3100e1e1c305889b1332029411b80a106cf0e3c24742378c16226c0e189990cbe029458289a10a42175c2f088bb15822a943508a4f091e01dc1d1818503060f240ed81cf02d62bfc11b84da81432c144d0808d12ca24c4426856719b61584106820f0412190c45d8447088a0f7c316862501420a0461284770d12322c1b389b8888f14840468931109a25345c489870a22) (ReplayFast.packedGroup 6 0x5263d0823903c62eea066c31f1765031e04c808e81471d340ab402d9bf2242c06380a303260aec375825314b217dc066848f091200b4075814d099603e455d8a91042608bc2b98390819b0aec20f827704f6276c109831f01260a4c4f580eb06ea15e40a480cc84a721d44788253065e225a150c34f0c0e2e843b942539bf2242c12982bb0e522962131cd99157208ac0808ca084a7028c4ca831d018e37e4375890b03260aec4c9808d108a24a4102821b0432084c4c787ed0b4602fc33187f30ffe1fd415089d1100e1c9c525889706be265c247838f14521594322854d11e216ac64086a70e162964115886900ee3664131818311aa2bfc52a415582aa0a9449741938dd6319a063c193018e2b220e1c7f5168202ca063c0a3132a0f3c4bb819304a6031c46a84470645031e18e80e3011a031c3324127824e06940cc837a818f0b24422892912ba1fcc3ff87f50e4e270c53382051286263c10688b718ce17bc27382750386121412c854b072a157c4a480c70ed9094e05183cf06ba25dc4c9825311aa0b444ca831d01c602344cb8a2b0fe61ffc4e8872714ce0f544788cbf06920c821eac7f513861ffc35f87f313a221144ae810917b20f546eb813902760d3c0b98aea84a7264c1e78977025a0d741298996879f064c43a83cf057623221c5c2c907160ddc1aa874c8893210c02f8098881702641be43cf9aea0c8e44b82a1865e23c20dbc2d301ce039406c8ad1123e0c920c9c3231216327c6348977032606dc46a82539216028c4ca8875063a023433287ff0d7e1fcc40380e304a604e409d809f191623c4046884512ba0cbc64081ca84a7028c4ca831d011a19943fa89c30fe6201c071884501fa2954478832f19020cb462e8897116e100c15d8375067a026404d8518836f028c4ca819310ea0c7404689770cca1ffc35f872701c60c8c4858c9f18d20b445338253009a04ec5c18105021204041908349069e213c051899501c60c7404686650fea270c3ff872714ce1fec3c987f3100e21144ae83cf0d0a32743ce86d3054206dc1378448879f038c0518995063a023433287ff0e4e299c3fa8845125225742fd85ff079e22dc224883902e6070c4c743cf81c6028c4ca831d011a19943ff872714ce0834137898f081616c42e683ce8893211449488b7067620e439b8635131d0c8633287f513861fcc40389d1089e1a1c34482f50c0e32740f9832084a7028c4ca819310ea0c7404686650fe627441918c6904a60884475440b81c6028c4ca831d011a19943ff872714ce08143fd87930fea292c4e1892912ba16a4412898f107220d445b838f067209a42248b2b090a18b42ff84670815094e4bb887501c6265418e808d0cca1ffc3938a67040a0b443fd87930fea270c4858c9f18d22114494895d04a6094442785b10b1e263c4a486db144d213e4ca83db11e1112613782690c4d094e102829f057622dc129820d04de16544c786270c0616c20c9c3231216327c63480a3132a02340c9860317961fcc403844911aa334c478444981462654191890b18d2327c0c98bcb0fe6201c4bb808d0892260c23285171292019442788cf04aa17144c7854916f623c2467c36f1af2009a427c08d014626543f988070892260c28b894900ca11943fa89c313aa180c2ce8221046224fc2bf80690e9a263c2a785c5186635ec19e88b7109e0ce464a484f819e03940a788970236009c6ee451793aa180c2ce83bd15de003a224cc33067a2c321edc603011a0c4466981bd980a28920c9c90b12ee265404681930622235411c823503c6017c18386ff023e16c42c7898309ae263c4a481bd06c9064e46c808d0cc61fcc4e888f511b2023433187f313a2233c4c787fd0ec6201c48589770a2e2354487884f12920e54478808d19020cb45078ab9116e064c15d824d009a0f6c1ef849708920caa487c08d0cc61ff43b187f51496270c3ff87270fe6201c4e8820516e6033c0728897157a243c07e814f009a01944a48395104a0f7c478861b19a5243e55c88f08a2f198c3fa8a4b0fe6201c3c38977108a24a411c87a10136017c183824d01fa047c47882051306320463184190a2e2b1a47ac221046a2354475cd9911e123662d1898f119f20e4464c8b7065a23c245dc235109d226e08d804a864725dc046832300dd028e05187ef8baa2462051c8c901460d7456440a39192028a11bcb7b0f6a35f2051c9771432242c0518875046e35244a4423781c6263c48583950c2615242cd88bb09ce12143c089c70fde15942eb8205041a22dc15d8b9504f609d42118293046d028e4c788cf150625244da89830cfe296444d85ed116e264c10680a3019e039458b8896919f233c5418948919f263c273801d136a260c232839508fa1dec5bd85490c25232632f83091232197c184890b0dd622ee44d88b7065a007244dc9630f5e1aec3f685f7002921e65e7830290df0f8407387a890af0cb445e485380a22e120ecc4b303b2359a171c78713aa0b8a41fc2c7177520ae01383748fcf140c65b4007800e2eb2052c00701490d1e00383468fbb001c528431f800e0c7a25ec00709791f4e003896a8f43001c415474d800e31ba3a1c0070fb91bfe003874c8cfb001c4af43e5800e0f9230bc00712b5182e00389568b07001c49b44ed800e21ba223c007107d100e00384ec8473)) (q (ReplayFast.packedGroup 6 0x15cc10e8215048209243488095055221f2348c5bf0b6216ec0b683ad0de61a4424782a910f603dc43180c907b60c1c43046918cf21f9c1bb866d867a113a154c3ad0de60aa4247842d096a03ac5f287cc8cb71bcc2aa85f3184219ec4998603055210b425a8a1d14bd16ee1d685270b762204320c32d110916ee1d683c7091e149c32085730be616ec689464181da03d410a863991ca0cb43d845eb8be6344c2fa85bb865a28fa2c2c45907e916060eb804a8ad30e3c67a454793aa1fcc1b24545894e19fa191c51f033a0c8a2a1c4570c75150611783b28a7f0fec1fc8415001901ae025806b0b6a18e229ec4c503ce133a010c1b90041089e32d8226869b195c1a6453b8ca617aa28bc6530a2d088e18782228a73165c52d4315862a1ada29bc0411539063e32b818e8a6b141c29d443783b610da299c655159909e62e48278864312fc190452183c620fa28ec65719a5140632b8a0e83df0c3c6dc419383de064a19fc4cb067d13fe375885a810f1a5c04344fd8ca61f2a26bc52109ad137629084dc83d714840f544db8a42136a27dc5210d41117e290845e88c7148423144f98a421472016c545005913ae29f802c89a7150c01644d18a8200b2267c547005907960f2802c83d307a401641d183a200b20eac1d50059075e0eb802c83cf079c01644af895e00b2263c539005912ee25d802c898b134401644c38a6600b225cc5370059117622e802c896f14d4016445988b200b222bc4570059115622a802c894f13fc016445188a200b224cc4fd005907760ee802c88631404016442f8d3e00b2216c4c7005910ae269802c88131a5401644058d3a00b21f9c4b900590db6262802c83c30784016428d8d3200b20f7c4c30059021e34a80868037006c18a894103de0a34179c5f30b750a3600b8015001a1e7a0f7c96103de0db44b6808d0cc219942d183f312d107be0f7808d062a25043f9880700360bcc38188cd051a23a2179c02d086225646798970851b1fcc403843119a625c20f7c36d12da02344b881ef12060c6c14641ef862a25041b6896d085e10b4179886d063a07bc25b84c312b21f944aa41ef86da25b418a894112c225c4179886d063a102420281ee881307840f744058d3210c421585010a8e19fc22b85d712d2168c3b287f70c490bce53782f287670f1420243158932240c18a802d094e21b453788af06da25b420485a9003610b4215808d076619842eb85e10ffa25843b185b10dde0f5a253c4a712aa0db44b6842b085a10242d4831d011a199c3fe876307ae0e544b0838f0a4e0bca253c4a70bae0ece1b6896d081216a404683b2894f12644818315005a13ec3644499864e23a2204c97112d202341b6896d051a0fce1b6896d00360c74188831b10da233448187a108910c561b6896d003602342908971010e0fcc4b482c9062a2edc332886d0622112446643158fe61ff440387ab062a329434b833d17bd0fce2d489050cc10ece53b8cc6874f133c016436d803605ce2c9809196aa19bc34880868037006c4b6809112aa05cc2e588ff16aa240a1a5c5cb166d05ce0488955003625b4046894102e6258447f8d83120505ce218842d085615242cd83951ac5024600d8091005a34944b6409182e61e8c4ea8787003625b4290834b085e10b4046836d0966256424c86430cde1654048436d8cda165404885490b8625820b9c42f085614ac652801b12da14841a58173143225820b9c4e706da05cc447436d885e10c4215808d11d20cb44578b1918522b044b485d70b2e280a1a5c693010d0bce457832d11d1006e4b8808d0036321c40689ff05e60c6c4818697179625a2179c08d051b0bcc643401b811a0a3400d8969120a289200dc01b0a922584185c5bf104d0bce40689ff14550a3618d89030622233422381ef911e0cbc474401b885e10c4046801b12c2166404887c3101a1a144b8401b803625a4046859d012227540ccc7f31795006e2df801b063a0c4418d886d119a240c164874f0f7614f43cf401b8b7e10c4216808d14561fcc4ea80910b0a16841108941033207bc13c801a833327044818199010d09e61648b9883df16fc268806519ee07bc48182c9148a15a461f41ef866a1b84447419991fe25540cc83a7098613e42444199874e0fcc26183c9112213aa048c42d086215f2043c087061202420cbcab3120102de1a4834a8123021c2148b31010e023400d8ae71226229c47c8507005a245443282f30cfe3074320807709162a6c0768b0304f20a3414880b70122060457f8b5b0342065a048c02d122a0ecc0488199032f129c1858ad3121102de0b5804b016e0602043c36d15ce25bc1b68ae7011a006c32f8409183a123c59888e10842107c196867f030a060c45386a1032e021c0f74409811a006c1b68ae70cbe307459888e1151a0cb445382f303de2afc15f86a086db2cc459785810a0e023400d83270cbe0ccc5498d390d4219dc2d782bf03df01dc283872904ee276c0ff808b012607bc1b6818501da10223b6c31d0636219215ec2bd055e012a395c74d04622c4c52a44498892097237fc3c50e551b6e2e48c3e8b9b193452d458d8ca22ef2250c1e3094114662c780650dfd0f562c68672879f08d45d383638132210a1afc1db06f90c8e0d4837886430f145b74253871e033c24741938dd60d8a016c02d1191) (ReplayFast.packedGroup 6 0x1f9c0998a668b9f165430785cf0ac616c42d9899a80d319a4288865100d20c5c08486650fe627443c3880705e2127c17c857b19e50bc632382f109350eae288835f87562f2a034c66906920d0419e85110ca20c4433287f300d2218c47088f705921a5c1af888500ea1fb61d688f28cd30c44334441f80ca132c0ac43b781d600242838aa7086e123c265841f075a0eda334c6510cd1029e053852a8fcf1eac3b184450b5a2df420783de8fcb10bc0f3837c86b314441ac46378bf6026c40c88890d2e001c05c80b10c6e28443a185d70b9215243068609111a15841c98c248fa3192c33087f3100e2a8c44a86890a1e1a1c2fd8c830ffa1d8c40c8889089e08d464085ff0c3a0cac22185911ab622320ebc28d03ad1bee16486fb085e0dda37dc42f0df5072e09c81cb02751f2e33580908bab175453842c18582245a3e1c08d171d1eee0438b188f63021c27d47a981c6299a0ebc6fb03ad13b604c8bd509d9102e217840a8def08cc54344e39386292c6774121822e03a46c3812100950fee07780e90f650fe61fd841507f1058e16c8ad10d56334437b84e3065e058a2bbc4a710090b2e16585768f3f02641bb453b8a2214ea3cecd5f15691bee04c81e9000d075e1bb837903ae009a166c2bf0599187e12f87130e1a187a056c27b04ea02b40cd407186ee0d5403880988337066c37d4295852a09da3cbc9d10fe62b823b7c31715c11dae0eb81e900951da660286848cb717b440244f789ee196c3cb474f8b9218ca3a2c45707f512e622e802c8817117425c840a8e330cb447646fb8526012a2a1c5c90a8519d632f842b0cea10141848906837b06f461946f3894e0aa2377c11f03ce055c0308099161901ae21781e903ae01aa370c36d0ce11b5e1328aac8da702ac12641cb813e072a1d6c3ad0052197c184801d0436360c3694481862204d446240298052120447083ad04361b4e19688a6890312041d6401b803621ba010c01b0041085e00d8216893b006c24e42238036088a367c01b18ed1b3600d8c4a89eb006c27a46c98036281235bc01b137d089e00d82268d6b006c3d4435380360d4a358c01b17d918fe00d863e82cb006c0b246af803626e2352c01b18711a8600d8c908d3f006c65e469d803630da0e5c01b03951a6600d8c8c8d2b006c65846918036282a33dc01b105919b600d8c7c8803006c200465b80361a922fac01b0d5d17ce00d876e8bd7006c35a45e980361b4a2ddc01b0d9d021600d80848ae3006c366456f80361da22b6c01b0d6115ae00d8af08a4f006c5ba44fd80362792240c21b1529106e07189de874b1f444bf40958a12136403b8526803f2c341ab801e805300a404a40b7816e1fca09ac135046a2d1c636426d846a207a04ac5eb075a1bcc00a80170b5e247418f856b0b6216fc1208cb7089e0f6c19e83030dad00a61d6821b14120eb410d809500520526476832d116500a62f586f30c9600a45db86650cc20c442ca856b083e106c1d284150cfe16ec04385a90b4221ec0a488da805317ac2a286f3075a087410a80f9043602543f987fb100e1e4c24080cf01c60394136856b083e106c1d284150cfe021c27e856d155a15c4014885d080606122b6c3110ad913f606784fd160e218a2b6c32d069202dc22788bc84db086c2ca85b10b8a16fc2b7826d10ae31ac1ed850b038a218408c884c84db2294473826d11ed12063fa89c30bd60eb4379856d0c8e0b4c5168481071e15ac2d885bf048223dc33683028adb0eb410287ff0e4e299c3fa89c30bd6087410a80f904361bcc176831d155a15b4043856f0ad6107c20a857110be15ce19688628adf16c412083070606045c19e844f10f515b61d6821d042a03e42f5867f16a6139c20d842317b215ac2b88a8110e515161468544875f1a4c5a743ad875a02543798a7d0bd2360c37d891d134e15cc2b68acf0e3215bc20a841b075e165433f82a512a223e41468dab131617cc46e857109ba05a4251835709f117ce22286030a3a203c3c9862b053e09ec2a845e9875a0c244898c1d0b862c2a1d6c01b075a0d74379864b159617a42f9856f0ae615b41c783a50836165433f828d0ed617d4196881d117a22b422286610fe61ff43fd88070ec61e4c6418c8107be16c43018bcd0c5517d62ca864b11ce229447b86610ff61e4c2d8826d888a180c5b8826d0c5517a600a8017001a16bc15c832d0ae617d451f45bb919621ac2b8c521018d149e0c1818515fe22c228bc7f30ec913f647680e511090eb61d6831b09f90eb653e86f30c96307448885f30ae62b3c2b68719075e24042ca83ad0cc2113c3f9833d0a2e2c24484870701f113f653e80950de6192c3a2880511da25f42f98719037a31ca1d6c8e112220f6c46242a9983a032600a8017001a2daa04ac3ad0a4e025406485c5115a0a6619688e681930eb42f5856a812b0eb404a856b0ae22b8c2f985e90cf6371c00a848f071a032414c40f782da03da04ac3ad0b6216fc04a85730be619ec00a8017001a123c064c2a901ee05b42dd40958b7e16c42e183ad0a4e087410a82410492032409682a90a06025400a869116d625ba064c0c91a220cbc1e340c989fa0eb42478695040a032454a8a9a8193033c2ca85bb0cb605b418e80f70cce03243ff83070e4e28b4176469591f222fc19885ba8cb716fc2d883ad0cb6))) (q (q (ReplayFast.packedGroup 6 0x8e4109821507221f94217809908ba3004267424b80be14ec11c415d81aa0214019813100be197c11c8085043a0e4430c815d046f32641c5415d8472017c0428219054a24bc29d814b916a0cb4477413183ce10b40ac40d5810a251407581310f5a087406a4131810a085406a40eb822e03ac1a240d58472017c32f83910d2e0e2a02fc05f01aa04c40a5815d16ba25120a5c085049608fc0a5867282bb03540ae811f0982028e52a80a282bb0354098805f02ba360c4a5415d81aa04c402f894708ca021411c854902ba0c143d68213115a2d9c4738237129d0c1611c854908ca0354098805f022e29541a2874d11ce03a40ab8b7b111a10ac3bd8cd882bb08e406a813100be251c0428219115a2d9c4a78d7d0f7a160c6a086bd111a33642154131810a08e403280a50b962e2c2e084d507920ee206ac05f12a203540ed813101e2107a098c0d5010a05746bf899d0472152402f8951014a262c4bf8465026234740fe821304f222fc4d38d7d060a1ed2098c0d503b608e4042815d1afe267402f8951014a262c03283450266046c0138ddd01320bfc5d389ab0262269a1a2ca550e9a053a0aec05f12a2019408b8a550e9a053c07480d58632227a02fc05f023e295411f8a6b11f21d340ab814f098234745d5405f879a0214102823905de0d1407e81170236009c02f814b09fe24e442a898b10460ef46bf899d0a92166c34d897f085a18543f181f104262a4445f83911356144429986590f121e3452587610ef2158c39683410afa177430686a10d2e111c29b8e0111f20b5c06a815d0da1185627f89ab09fe021410c88bf00be08e4102834501fa208c4c581171afe267434d897f085a36ac4d38697088e380419888f889ff0d1402f814b068e046c08b83cd010a08e4215866b09fe087410a80190c2a1f3227fc3450236017c1a3814b0cd608e432e842b099a03f4042820509fe03ec36d869b877a2ed46cf8c3c8cd7009c34d87d305fe0df227fc05f0856021410282391bfe26141ca85490b3615943de86bd1622160c44a40fb933e36ac4cd405f80be03ec1f5c1e3018d017e02f80c681f702140ac8033068a046c0138117079a08e427f83eb01f61f8c3358a9081f705642c1808500660d1408b8b5d01f50fae0ac8d010472021401980cf068a045c4c587e31356084c10a8511117e26741f5897f01e2293227fc159068a046c01384ff05fe095437d808500660d1408b83cd047219ac377c4050ce119ae3f1821507210d1652a874d047e055c335898b068a10b44bf808514aa1d3411f814f1356033c11c88f90df6269c423858713390d16335808514aa1d3411f814f079a135c239834501e22a7c700466b847e19ac215423f810a08fc02f8099060119ae52a874d029e19ac34d838a8db737a44c0466b91f229ac11c83cd010a00cc335832f0c4519ae1fd8de701d22f92311c623114119a650f878312a10be603e842305f10b3e03284c502ad03ce1678660810b03cc04280068c2b2fa43d94085810a1caa2e7c37d17d6009a171c3bd0b4219341718cc084870bfc1ba40f381e6173c118874d0c2a055c02f82430a1918562e782310e9a046c17f882a8c1f1d34250889b02a5173e467872b049a146602f850d81320dd2182cb7b11f103ce079830501320dbc02f88f9049a095c11682ff0cd6351c5d54305868e0c1427fc11b105503ce079828c89e72624619898c81e7197c1a3823909e613fc01382c7119e046c276822d0486053c26b80f3093d13fe34b823909e6197c1a383750132017c12b83ad0721127e152892f093d13ce27982c90db513ce27982c706de023a279c4cb014a019411c864d068e0dd461f824d067a026417f85950b8a088411687950cc21fcc3fa89d5100e270c2798aa313020fec27f44f3931213cc4c644ff99b22282279c93f1309127e07587cd0f5a14ec3d9449b91ee0cb451b4449914a0cbc440440d8cc226f460c41258cc204943f94239846a2bdc11c808b0f4211241e8c6150e210d6603285190dde2c241e4858501310d06208840d07ad07560f281d500950be622a84d30352147a178c7971b31042e085885d02120c5c56c87f313a22ae444242b59bbe17ca0fcc42f1a79027e08483170ca2119459580e3176a299c09d8139004a0f4404f84fc82ef10b437589ea826713145e4410b80d2042c44e80871662079c681410b86222b643f9880700d2042c44984ff085a2cc40f3828d09a2142c280888482170c4456c87f513861fcc40389d110322224034865108ca22141ed8501157214746cc8b7b1902042c2ff81f9192a08ac0738ca0822b1d542b74085856a1d32034c669067a0d041a481770ca2045433087fb0f261ff43d5808500d219a41a7835106920d0419e85110cbe18640998359014e112c273852f0c5a06ec2eb82f905e2218a17cc4fb0cfd0bc64428579114a17843f641158cd20d24188811482ef05dc47040a7814e14b2099c5110fe61e1c6d684931bf61ff43d5880702661e942868cf30bfe2df45e384330a5613cc35841338a221fcc3c38dad092637ec3fe87ab100e06bc3588476810b144408486510ede1fcc3c3849f0776274418b866905e20be41108069100e126c67985fb087216541a783511b5a1ff43d587ff0d7e054404287d70e1e1e942358643092637ec3fa8a4b0e4e08ac0f985cf08ee) (ReplayFast.packedGroup 6 0x262c3ce832f065a05a42eb889f1a1e22fa075c28d01d616041be411781c6045c4ce8cb90fc6246c0718117133a17142c386d481ab02ac661805f006a03544bf83a50606026443e833d11f2041c08b899d0aa2047e10d86d30ee1045e4d389ab05a6023442a89390a92165c0eb80571866204c405880f0e4e270c52587750ef21a2c17682ad02ca082459f863e820f23e404384471755035666180ab006a035418140eb83d20a341be40d5817a031e0438b62817b23e41698099067a11cc4d380bd10261cd421488bf065e227c21a81df00da06140638b9102b6084c13940c78a0e077c6ce40bd867a30cc4d540ab998600d415d88bf0592269c14f89ab0e7e0eb44ce4035806a330a052c3570132009c5d24035806a28241b182bb046a0b9c0528b470fc62aa410980ab068609ea052c235011618641e84035846a017c4d385b314120afc046830912260f3c50b824f108625445a38135067a262c0948c6d133a26ac21c85fb0df6144426d868d006a202c4bf83a513862c82042c5c90109017e02f8cc28147012c67581e50b0a055c1dd8704810b0194262874480fb0214051800f11c2028c08f8a6b001e0cb459888a700fa200c3ea40a3864e047c5358a9516fe01f440188e4810b003c6e7890880fb2bdc1188120806f0abc5a6401f80b22f82007c085001e091c11f81470a31003e00f8af7003e01f401382550b2a017c00782390c9a021401b80a301fa045c05280d5018e00cc3e686610fe61e1c05e40c7806e128406340d5806e08e400f807d004e095404281ff01aa1724075860f06aa0f2c14e40eb803e01f4013825501aa172404282150426017c00780a5006e028c07e8595047219340a08375067a1734120810f0cc204943f989890f0e348a06ac085042a07fc02f800f014a00dc05180fd003e01f401382550b2a08e4326865f040a0e4406a86310cc21fcc3fa87871386292c0758159019e041c5da8d2313a5041e4c28b27128d03ae3a683710539035600f807d004e095404282150472017c32f838b0721029601b801f00fa009c12a805f0cbe021411c80a5042a03541c8851f097103560428037014a084c0a5805f001e007c03e802704aa079c0ac80cf0b2a08e432686610fea270c523838f06b10296042803703ce056401980a3022e08e41e4801f00fa009c0078205063e1f3405287c5158a1eb41fa84590a1902960428033022e086c31c4037803e02944958036814b007c007847300be197c052827909ae1bea052c085042a084c1a3801f00fa009c12a859500be08e4326865f072213141ba833d0482173433087f3100e13cc551810e806f0d1c00f807d004e095402f800f08e608e432f8085014a143410e803707de135c22e8390814b1f341a3801f00fa009c12a859500be003c11c864d0cc21fcc3c38807014a03f40a28bb5077a1eb409980bd9a461eca052c7cd04720c0419e87b3154630cc37d8018803f0214118823d0e9a090c00f405b979617846dd4037805e02f200fc2310e9a08b402f800f08e6197c0428239068a055c0198037067a0264003805b01d20fec18f838d01f2113c00f8cb70df6004426b405b867a017c11c8b23089e1a5c17c4037810a08c43a68816801f003c052805b006e1fc408b834501d2224c19788ec806f003c02d8a530e9a017c32f80850472087401b8033005e0d14307811b023e009c02583c904aa02f417f8aed096e135c008813080b70294529874d010a016c01983450236009c1218254814b02140fe8617152101f61ab8d7880b7016c16380c680b7016c03e842d04aa0884075823902aa1f343d6805f05c603f424f834480fb016c075823902aa294c3a6805f01462fac07e8027152209543d687cd04420b8a02dc23902aa0f240758a530e9a132c02d8beb0566009c548400f8472017c32680850b2a092400780a50b9217141e4813101aa132c693807d07ea10ec083815d03321f3400c87b3046f14441da4199894203c402f8085040a08e41098199067a173411b824105f2178409288c085f323dc125c32f113904963268603024909064cf844f133508de56a899f0f3a266a0ccc1e306e9057604c8463161203e2083c239014a0f2426583f503ce116422880990b9e130c5ab407d9a4e0214124831f07ce0e8c10983eb083e03c403e85210a19035611c808500be003c05285c90b8a04c4120897512fa25e406a805f010a081411c8b9d0fe61fd44038a4b15aa178445982130fe2045c4c081070601035611c808500be003c05285c90b8a04c40f382cf022e1fc410980d482630f2401b8033043204c44ba897d12f222cc6be8a4b0fea2e72098c4cb067e04c425083f5082e118a06ac64d12fa25e445985391af9003e04282410492017c32f823901aa003c0ae8199043a00cc0178391068a047c4c089750a76079c3f281590132102c5dd4199810a017c12082490cbe08e43f88213042a2bdc1c88975130214ec0f387e5085e0264223845d05f214820aec05f0472045c5a3830112ea0cf44c0853b0df6113c4be400f81d6057400787b300be08e432f8085042a0e4430c8236801f05740758239054a24bc06a8085001e1f34109814a801f03ac11c82a5125e0214120824900be092c0f3842d02622fac07883050a3e12e400c800f033112e60f387e5085e12e404c430583ce0214124805f0cbe)) (q (ReplayFast.packedGroup 6 0x270c3a5415d97ea1fd44e180e3144d04be19e81e500de02fc451812f116611240b68a931152207412088c0825f112402a88ad016f141c097409f80a21aba02ac055116a02fc451806f062202dc45988c100d2086c0cc806f017e228c328831100aa22d405b88b30436199c3fd87930fea270c3ff86bf0e4e1fcc3c389d1118201a454988a7051a19fc2eb815d117a0a8410e885f03de0d4404f421d898a079c26884cf0a3e10ec0d48cb30c59057610d806f00aa22d405f88a3118201a454988a7051a02dc459845702ba14f442f415d80de02fc45186510622199c3ff86bf0fe6274454988a703de042410e815c843701bc02a88b5017e228c4608069075a22e454988a7051a16542d18599117a115c164821a8333139c2188bb9110102de02a88b5017e228c03781990325015605b8448804306e427880e305a20c5c5db87f30ffe1fd43fe87fb00421c844e8818f0e4e1afc4e187ab0f2616ac1048a3318c2034c02a85310d3e1aac2ae844b054215b205bc16d016e12c445984bf10be2a4c05f88a300de22a440e83ad117223044528349048102de22480b7047d0906071831105a2194457087f30ffe274439888070e4e0bdc17681010c6a1cdc19d868902c61a1a11fc3ad117201bc05f88a3163222941a48a3f09b2308c2d1823d862217e428b40b791822a4c45380b70d2e22f205bc06f017e228c18888a5047e229411e806f017e228c05b8a96847b01bc11e83cd152602fc451881d0b2a17142c788b90c0615240518d4b0fe61fec4ea88070f26181412089f306a205142ec85df13ba31aa120c651037908fe03780bf07b6228a11eca93051a229a11cc2331731063e0d98351031d087603780bf11460c5c54988a70356078409c80dd1101086e035837e842b0e3c0fc41958c3228dc3a7418f820a063c289819483ff064c1d6858a83fb0c44328814f01fa1b043c8415782ae22cc0b4c50702d1055e05f88a300de0c440fe833d03b619446ba828d010e199445e87f30ffa27443b1879101fa055c0a788ad009a16a422283df075a0a8a0fec33d017e228c037831105a203c445980cf0ca235d414680870cca22f446087f30ffe1ff44e887270ec61e4417a8a6702ae088410288ad049a16a4222804d07be0e3c15188a507b620d20d1c1a309f1055e07e81db017e228c037806502ae12fc0cc88b4834f189414086ae825f22940d3812e83f30a242d38757087a0f7c1eb80510af60caa097c8b900de05a442f80bf11460c5c3288bf50ffe1c9c16c87fd0ec61fd452587f3100e1cc44e885a71152207446083491b322ae428e850116ca0a2445a8b51095e058c067812f091e0e3c1ef87570879058e18b8d9905122ae408082d90b56194465f8a6703e6058c304826282d305a40f2c3ad117105a6460806f0aaa07940b488b5017e228c034842d03f20a34453848b01e20ca20fcc42d0cfe107424441e582d222d405f88a300de186446080690812308c33f41a780de197c014419980d223020b4c4b5154e11220aec33d03f105562d3866117de1fd20a2c627028a18920a5c31302e9050616e871a818f079c1bf40a3817e228c188806e80c31194262808b00c2028c6628158817f1d9c04680bf0282031c332806e818f052c45688c1018e1d9c05f833d114a1fec3c987fd0ec61fcc403806f011a06f40aa828d065e111c4404155867a1d9c452806f0d0e17fc3448c810b52026404d835d115220745518c83184a143c195857106821c5c155869c829723043b3809906ae0d5419e80bf00de023401380a5037a22f422d85c90069029611a858f014905060a080c7917a021c0638766822f12c408b41478c4e189413f814581521aba0a0c8c10ece02fc03783ad1172168c3b287f3026b2754099c84307b20c0a098c221182608d2092c58f0a810486287868f1a0a029c02286b0817f01bc18e80be822f0f142db80bd0945041e26483d4817b069c27c406f80de02f206ac0ed01ea03e2037c9c900de228c063c447089101be4e488bf00de035418780c71102184c305833d1182041c45a8b6916962d5445688bd0b2a11143ce85d709b228fa083c9c90c16230419e806f0aae0352063c32f114901be45f80bd080a031c05e806f0a8a28fa037c8bf020e0fcc45a83a7115a0ef41b688b30bae01bc1d688b918462cfc4eb89f2820f02f437788be81ab217c46080d5117e041c2e188b90b9622b42e388bd0612229c08b8405024222cc00788a30ca615244da88a5116a0b642328648824310144ec41178b7a13046a04107917e272433740eb88ca144430840d59392031e30988be817f003c42f40bd8612229a055c1dd085a1264268405f851a0dfa01ac69702cd009602f80350156330c06a8025017a031c4bf40bd9356017c01a80ab19860354012897f0442269c05f81d7017a2e54075816913160eb46cd899c81d7330c0eb80eb131608642768677058103ae06a8221015600d46d5851112a232e419b899c817f08c4012897f017a0f9452688be804b041c47c82d3134e21f4071808d045a08c442a89ab0c06045c19e80eb00ae04843f18169017e262c2328cf31026202c39389c30eea0bb46308799148e00942b54121865a22fc5af8baa822f269c43e8473045a08c408b895102420bfc0eb82a512a226ac6d584dd0952262a090c9a70b3e26ac0758dab088a) (ReplayFast.packedGroup 6 0xb62a48395073218fa00cc8990032220c1888ad90fe6201c45080350032220c085889506920b6432886190a0230cc28e850b0bf600b442e831715b21fcc4e882f50442164444680a111262b643fa89c30ffe1c9c444881902d100b614681e7097613441bc802d094e022423086df095500d600c88830692042c16c8651006a0c441ed8ad90fe62744398880715721dcc2808c8319021474196850f0bfe272c19281f50c3d00d6085889506920b64328888910320c5c3b781bd0fe61ffc3fa87fd13a2201c0c78a4b0ec62ae417a85010a3a040411085fb0bfe164444681f9072a0e5c1c988308033003c42e831d15b21fcc4ea8807065a015415d81d7114204c44218019006904c62d1833d0132026c3e84035927e180c4f98c6b044233cc1dd850b049e2d8444a8da704261f2200cc3ad0b2a075c18e810f15c21fcc403865319061fec3c980350032266c42488990c0630cc6408cf3067a261458487070f8a0cb4091c35d00aa051415d8b2c8033197c01a8391079a165416981d7063a043c57087f30ca632143fd87930ffa1eac3ff86bf100e27541ae8549065a2dec02a82bb03ca22740988609003226242888aa308d60cf41ba81ab039e077c219852f0bfa1b3407e815080330aec0f7833d06aa0d5c04c868916be018c28581cd07c6048c00c41ef85760dd45848707080600641188ae8826315242ca8653026215f467986850d0e0eec4c4850b067a128c5a38b0907e22fdc00c41e58ca615240d68c830c0632044f9819919e605141df80b98eaa1b3a01ac10f0ca6075c34b82c9000e111c1bb833d06aa0d5c04c80b9006a16542e385bf004a19843f987f5100e292c0e288990d1218dc34341c5865e28ba087c7bb11f61fa44d4808d11f60b4c49e8859001e21fc0eb8583004a0c742ce8bcb0fe61ffc3fa89d50e4e270c52583ad133e043c2a485ab03620bb41028209038a26040b482ad0c7e0b120e2c2bb0e52111c33b85071a1e27140948da883630c7404680cf01c60bac4c085350a0e267c1b38a28821f043c4cf417d82fa14c20ccc50f0d0905f626f852e82ef13a423e415d88fa11a423386b682270a2c08940a1895e2d42029c17100a50026004805501420a620a4c2890a4d02de00788ca8143028405b412f8b460572094c7dd091d02de05b805481ab0cb447b40cd90fe01a443940a18196052402a878f074618bc558865f0a0e028404b848f025208b406a40a19562064c02a80a10d2e0334196864d11f623dc47786650c061fcc4038cf2819b015405083a30a0e0bcc2478697019e023433287ff0e4e0cb447988f70b460982050c50716320eb433f864b0bae17b421080cf0cca1ffc393832d11e623dc2d180a0819710a402a40ab8d2e2d9c4bf8311063a23441c588708147180c1df875901462ad431380a90bd60d4461940a38bb6178c4ee868480130154004871880f707943654029936a2972004c3cd00aa002401480a300f61a4c0f78a13163203c42c18b670c26071418781b080f7015403d8097004a0c742b940979a5e2f8c43e407b8a0e35a421b81db01e2003c0bf80cb0f2a053c02c883b00f500a600485070052025c05580f1091d02ae4328d370eda244c54c89151276015c546836d0921025e2838055071e025c076848b015621943b6891306da015c48a40ab81da141c24583cd1ad205dc2668909122603342408dab1229025e02a80970faa02ac4328d370eda244c48a893b00ae1fbc50940ab871e01540558913075a0336046890d025e292c24640ab899a2a9a04bc38f0762243415b85e1025e1ed43dc89d50fbe02ac11080cd1ad224243cd8097046a2e7c48940cd811a34dc09882350c062452055c3b1121a0adc07a8507019a2ddc05588650eda244c6998593122a1be46c040ab853e2a9c5d8842c80530f3448886f1010e00a448983110eda23146b4807d18da02ac417853b1229033600580cc815703c428380ab03ba10b40bb8b5b02fa345a097c2b70bc20572004caab025e141c1e6819903de1a4c1d6848b091e00c40c28183086e073c20181df06e6068c57f84db02d612b40048013054a019c10f8233049907be28383ad16890666555805503320cb43f641e584d229a20ccc0cf0a0e0cb410688f911f62b842d387ff0e4e36542eb85e10cfe1a5c47b4181804a23720aec20d0acd04be02a80a3155502fe196805481470a340f080a3016f0cb42d740a38a0e19fc5a98421084a134c076806f96b6060202ac055115a112403780b7116501be09780e300de028c02a88ad1526229c05f88a30ca2066445e8697075a22e45fa815d0fea175c4e1804f809e19fa0ccc0bf11460b4402a88ad00de04bc05186511152207454b87ff0fea1c9c4e181e502d305940ae412f825e112454988a710be076c58d806f1526229c42f8199051a02fc45188c100aa22b40518a970ff61e4c34b88bd088a16a4315860302d216c42dc41699526229c0cc88c10d2e22f402a88ad00de16a4051844902d222cc05f88a3152e1fec3c9828d088a18ac2ff862d0fea270c3ff872705a222a440e88b905460c5434585df07c20bac104815798c21ada097c4491526229c097885f03320dbc0ab419980aa028c2248169116601bc45680bf114619441d688b90546169c33387f5138606642eb867f09ce2c3c175830c8333169c33387f51496)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c49a885116e6033c071897d0a6a141c5c4899b091e08544a7408985a6016443d80cb134e0c744d48ae10ffe1c9c3258447075a266c19680d505da033c071897d0a0e02241b8848f071e28a442140d586ba016443d80cb134e0c744d48ae10ffe0cb451b8055088e1afc10282eb01aa19dc33e40d58356100c09c80fd14a902261ae8055146e0dd40c2806d0131016606589a700b2374c488800f11b60c441688089011a033c4d480690cca26243f987ff13a21c9c176820501aa0cf43b98221026209340a6834d11ed04c66e9849a81ab374c488857901aa0152044c0cb134e01646e98911001e236c18881db011a03c44be828d086235d41d6867f011228dc4cd85d7059e08344f7894e80b3374c48881db00b20a342188d7506f205fc0d0802680b3035406589a71ba6244400788db0ca2016418886650ffa1d8c3f988070e6227444d480691312148c4a784b512fa0b440ed812d02da24d442880550af20cf40fe87910ee60da402688f70a3a320c280828913960c940fa85d3087a097c38987150eaa04dc20040599ba624440ed84a102a6056402c80cb134e374c488800f11b60c4407e81db011a19943f989d10f220cf42bc8375089a067c01341239ba62442065c0cb0cbe08ca065c65f11f2092c1ae865f1b2e032c65d84d9196d043e6ab893e819b13c4288821e81870a241458772817301f446240a788ce143c1ff864b047e198430387f30fea1ff440384e513861eac022813118c205dc2d680a70a5a15b43a886f5004605bc06186ab14ae058205ac4670be21b9c2f940b192f226146b488988147152430186570fe61fec4ea88070f2627cc3028199077e028c3ac87550e3a1b3c312862708960aaa045c0b9078501c6045805510c609e4499807110f61a5c0da4071875a21dc045805500ba2184431887f069224cc2038ce9017e205443385e1016221f403886130cde165c3ce85cb088a21aa058c5e10b4619843f987fb100e1e4c6408c8306d21874153869c81170174430886310fe0d241d68877126602fc2fb80b110f60aec04586bb10fa03342d180b510ba2c0c03b820504ee0a541488097047a0f6c53486ed0eca11d4067886b09ba1ff41dd848f088a15a205ac32f10c5022e49985f7017e19e405a842317f6276c0458093052607ac1bd40b18bee1a5c16182e518cd01c6349826080bb21fc019887d169621ec05f8dcd10ca1a4c6a0866f1b06184c2e588770c0621ac2228dab10e612cc438802b0bae178402a8933057601c2019c0bf102a219c0468dcd10ca00cc43880b110f6218c0aa805d02ce19843f987f5100e292c43f8c811906069443b8843067a02641b4809b0cda16ea02ecdcd10ca043c058887b017e2f2c3fd87930fe6201c4ff859d1b9a2194431808d102a219c6408c830c0601746198c6b033221cc19e870716121fac09181e5178e07bc31585e3054e3092091c863102a048a0aacdcd10ca218c05f80b110f600cc438808d102a219c0aa859d17961fcc3fd89ff100e1e4c0d78c811906180c02e8c33033221cc19e870716121fac0e38123824609a20e3c59d03ca2f1c13581ee835f21c40878155817e21fc0aa81678b5209244354155846a081404686610fe61ff44038763034a21dc10680550576093c126858f009a372a09ac445151102c609a88771b9a219434b803310e202fc046865f0592111c42e84f1000e0ddc0d5887f067a02640e380b1142a21ac26e825d0a1614440aa82a510e608145e084a4826b373443280638d2e0c2a019c3ad006501762ce823680673734432808d017e21dc43f81af10d6018c04c8b0910861664122823112361fac02e83a9026a21ec16486970b920df40b38257035610ec019848f09ce1a04298424581320c0a031c1af10d6373443282c700c6091411a858f04a909166e68865035e21ac0e3887b10fe21dc09ac5a3011a198422787f3067a04d20e3c69705960f3a0d7cdcd10ca06bc43d86971b9209120d7c08d10fe02fc6e6886510c621dc2d386610fe6201c64187fb0f261ff43d5876313aa11cc40a8867190206bc14785df0bb20a0422285e9184a1a4438084771ae6071a147c4450c5a1abc140c09b013204ca0d7c0bf088a205443382650bc200245b886250c5a21742ff82a7035e35cc19585eb1ab617ca134c32f10b902fe13480be84f30cc442e42738b461032136c2d9058909a614682619b9a219212dc2d10b461d943ff87270d161fd452587f30f0e023463184190f9e158c2a6849c8493029442140bf849219fc49988630bee02fa035c4570b1201aa124c4a71265091e2c486c4848718b4140862484831934384423f8ed21982119c3090de1088e00b800d002a0e3210fc74719b108762a48c7918d50426071851108ca19542ab81090ff2088c1a886e90f161e6463081c1101a110210dca91047507e62538431124d07be5e3862483cb153c12d41a584da08d443c4151895e2ffa098cd05014e16ea085c35b00a902ce161805481231d542b6408986f20dfc04481a5051e012a00cc019113e226445080910d26184c16980b3021622541f98d4082171524349808d0df21f043ba84650dc2224a059c6930c26180c1e6808d0c32188c22289b51426206c42e889300aa015c071802b05762e542eb837f067a1aec056868709ce0814059880a8123223401ac5cb0121) (ReplayFast.packedGroup 6 0x93411d8592831b06344e540678c3221dc18e808d0cce1ffc39388f3038a068c169801903860bb422382050cee054c0f28213036a100c0338036834721dc03d894b1482266c5db81c3038a00643fe8763019e0bec28381e90346111c222865f091e122c1c7803109b61df41eb8185009a0eec1b884031612369c18f803683d3141c2c5818283870cb447940a789d2029a0d8c009010e0c9c6984147801e235a063c185003102ee18880b6810b0d2453a40638b6618ea02fc05f08120aa437980ba80bf10245a580630b2a017c30082c90c76115448e405f80c618640a380c70bda308400b800d002a0e342d387ad010a017a063c2c900c6165420480c70c760eb422a8d510b4e1aca0a3c2c900c6165420486190b42166461080c70c7611543594125872a0e641ce867a818f0b242a140639696018c3008545123901ae33380e30385018e035854500c60c7418880bf001e311a031c409059201ac2a186b300f6192c09280c7017e2c7c3fa89c308120b242a186b30cfe018c27381f90dd615dc6a880dd161d049620482c900d616cc31985b50ed60dfa035c5ed001a051c05f81b1024a017e2d982c900be01ac3b581e900ce1bda0d8c3170df633fa092c619184203542eb820d0249051e0f384091a0504963268d6c80ff2314468807f11b503ee3df88d281b712fc03285c9078a14fc09240919696016406d84730cbe0c241d780910c2502b640084a71839024632f88f901221fbc07d80db00f60cb40568431003203940d88146815b024432f88f9065a1fbc18480ad1001051e32f8309136a24244238adc815b1fbc21581e7136a0c8c268409180f603ec06d802d8a92194c32f8309005a202c4068a4b1afa024423284830eed024623983af136a24241a581c702a6251c056837e805b197c1848473075e180c679802d136a2102016c6030ca61a1c19e8cf30cbe0c2423983af005a178447c8349038e02e2016c6030ca61a14289868719e600b42cb85490ca61ed43dc89d50fbe27cc0898b71156a0efc2258090805b180c2cb8549167e35f41b585750ac2083c104802d0fb6051a016c5970a92194c4ea89f3005a0efc1628c650ea5077639686b68363079c12541a183ba00620b5c1311aa103ee0b584c1085613545a581a11296261407d81728343170c3e5866e82d7197c06d847306120ebc33840db80f6197c1848b4b00b205ac6c88907136a184c1a58975128a36ac21581e70cea286c4bc86f90f82292c06d824a82d702345ae883682d32d2c02c40db969625f450d85931afa25e204ac0f1003101ee03d8271135501ee03d8b19165e31a203dc7bb135201ec2d1899f0b3a09d40f7407b82d621fc04a87bb0b1a1fec3c987f513861ffc39387f313a226a418882d110b2036c17685e702d20834103800900f609bc105844b088a030c34c41699646197c0b4835d04ed05a604a82d102d621fc06d83110b1a1ffc39382ed040a24540a9821f0c5104ee04685ab02d2059410480c3026a149c27e813a826b07040b88b8281bf07040b8813e81b70bac0b5887f01c6260406d801901a2037c06780950b1a1fd4525893d10b2141c1d6899f026a123c3a9838f0d4e15342b2413582d621fc04a865f0f76163406d80191352038c0d889810a0e033c3fe876303da04a424784db12a60e3c249813480130ccc004416b965e05ac48a8c690341086625f812482d705ac56b41a191f60cb40a98d75065e00620b5c4730cbe09dc1ae816b00130ce4004801882d7197c13b8b1d0032141c1db80f103b608640bf81a102d5025646f8095004a09c62ea8b18812b0eb446f827111f60cb40e28019088e271433b80950c5109c6138865f04ef1ec458c4061898a01945f5806084eb0cb447d427191be075c545426989320062132c0e518c107860f0801984ca227413483ad0031030e061862704fa09fc3b9426b85421abc316426584ca09a65bf88868293192c64041258b1e01940928321056504164e88791020a1dcc0f98651100e333c4f8836918fe1a1c277839b02910996320869702de02cc06a8245124d01863fa89c30fe61e1c030804a84770a5c11d401980322212056cb3f187a175c102820d0159086e10d8254849f2054410800f1051035e23480d708fd092e0a9837e84931a4c480415d873a00b2070cc630ace28f42b285df0d9215340ae4055873a038451e401f803e0152004c265001100de01b8054848b0b9402a423d8d52015211bc2cd00a902b6056805484670af402a4095812a015201cc03900a9087e3948054839b073402a42198af2015210ac96300a9084e687805483df20e402a41eb9b7a01520f2c67d00a9071e5ca8054836b278c02a41af8f5e01520d2c8ab00a9067e158805482df319c02a4167957601520b1ca7b00a901b6036805482c30abc02a415584e20152039c07300a9054e15d8054829b276c02a413784ee015203bc07700a904c62fb8054824709d402a411f84f6015206ac5ef00a9032e10c80548113084c02a402180d2008202cc2f902460d7402c81e1051a126c1bf405991ee016443d80cb134e0c744d48ae10ffe1c9c3f988070e6227441ae864b126a2144641808911b6366428e850104420354102832d05d6015451b8163049a093c4cd8ca70b8a047c56d806681ab01a44c4831d15c21fcc4e88d990ffa1d8c3fa8a4b0ffe)) (q (ReplayFast.packedGroup 6 0x318c02a89bb0add055e27880dd01ae055a0f4c619169607a4037818503e60e944bf8b4113d907ce0c08097074a2dca0ecc1a706ed075603e80fa839f089436c41c387fa07641fb41a7956e086a035c31d0b321f3c2eb806a828f051c480401b93860e540bb8a4b09c613bc00d40ef81de03a43f1418d8b460e54222817703de0f5c02883c3030f0cac3aa86cf048501260c3839d0412012209dcaaf0ff61e4c3fa89c30ffe1afc39387f313a2038c18e85a305a229a42f3813a82db0e741078a64828705b40a18a6a819708d449580cb117505ee2d1839516420f845a180e70d920ba4029416b8732138a029c5a3072a0c541f0817703de082431a8ba30d9e1b0c029407380e61f8a0aec1a70c59051e06d8908827b057424240a5814a012a030c1d500c201f2082c76d00cd02c610687a8814b168c02c4067813a106a01ac0351225006e1ca85a700363562025c04b003a2432025c203038602c446b816b0d26267434b899b00f60414096831d176e1fcc3ff88070d7e051c4bc83c702a6019c05283750356077c0e7804b0bfa08c407e8139027a033c026848f09160fa412a414782d61a4c4ce807b020a2edc3f988070d2e266c3ff86bf063a04b405888d701c6054c03380a506ea06ac0ef81cf027203f42fe40a5867a30cc05240678162235c0b58693133a1a5c4cd828d1482019a082c1470163070c0b5807b0d2626741468069130a0c4434b899b06ba0234496884901622edc3f987ff0ffa1fec4e88807031e1d8c3c9810512f223cc1a4811d15721474280814906d2333c2fc80fd0886142c25884ad129629041dd885305b61874208826a820b05ac349899d051a01ec0588bb70fea270c3ff86bf0e4e1fcc4e883110d2e266c496884901c62dcc479834905e22ae408281f3020207040fb86a2822304c40bd40b182d601ec349899d051a01a418882d10d2e266c0468877016223cc14686650fe6201c39889d10fea01ec034834905e2047455c8c8302920da4667818d064a07d412f87130dc6154c170811082d7070c0b58d5101ee080e19788f28033076c0a78aff0031072e1198077018d06c60e58c8b15f90326064825a833f2f9c09e41238216073c0ef819f0f3d01e60d8876c805f04dc091802f00f106a65208059133a16944a8419d877e0902093c2390e9903e633f8503055100c6247848b0062131c06340af844611d2031c31b173d005e2cc85cd15a9004603d800d802200340318697015e0052008c0630d2e02bc00b400d80c61a5c008800d015f114c2f680ae8023018c34b8b4b071a0ae43f180f90406091c2da882f00220b2410c804b024e12b40d4819d06f5080e02f8a5f00d220bc62340638d2e018c101816f078e0cbc6a1420380c611cc00441f18592058a0a3c14710ed061621480d482c7076c1bf40af8b662c52031c69700c6061435940638d2e02bc402865b00c502be34b83ad0c3202bc61080631aa102be046805f0d2e2d2c30c835d03e2088c48e8017002a00343a083650fea270c58885b3059220bc0238311062a081410680d502c6047c057845e83e31a5c0c2c5ed00c706140598b5300c5061634b85ed067203de10f867e802701dc0a6400b806a244c12b8911120216a40e688650c9608b454d81f10016004c06788fd10521db407b86610fe61ffc39888070e4e1afc47082d31902325c1e38215075a13ec48681cb1a1203f4101825904b60cf4425818502a2242212dc32519121a2212bc1cd0016004c07b83c7010e08520e6c6c7045a07340a18306839b0ce404a41438236050c0e6401b803615820ecc4bf0791065e04a851a817b03b407a87d4806b00d45a486f103b205cc12b80bd099212cc0cb40bd82e6076405e8257806a095c5a441d994e219bc2c98a7103b219c212bc7ef0dc1076601a8b490992240425989090de20db46d5807a817b00d45a486f1151e24046d58909074202f40ec423f817a12a201ac08d006a20dc4324035875a243401a89010de2038c11f8909164a05ca11fc03512020eb448684730de201ec1d786130ce2180c1f98445005628ec2eb823b95ea19fa065c08901961f520bdc077023d05b607780e90fa901e60b68078803305ec00c4183830600620bfc17f0031073e0e7801880db01b400c417982f20062039c073003103be077801881eb03d400c41df83be00620edc1db003103a6074801881db03b400c407780ee0062119c5050031087e2848018843b0c4412d41039b5a040a109c6430c7d042618781088397314c0e5406b811a01aa105c6530439028632b80a0840f192c11f40f38c9e03ca0dec653037907be2d4877c816b0e1c05a417788ce05da097c5e1025d07b63258b9a83630c6c0d840ab81562d220f4cb4b16c5074659c8d9083630c4405c41858c96151c37c40f180be0162064c28516f101be4a88b4b129d0076184865f06ba0cd400c801d03ca141c19983271a721ec46e688ff0362374c1d6831b11e6168c55787ff0fea1c9c5258677019201dc03784c7096e0614243842680df01dc2838aa513ce12240768205082a047c11981d100de13aa00ec12d066a0064193833306ba007469a807b0c4234e407887b1085a2a920e9c1310b5d04766c7807a804f124c1e680650cd230fc01381d30239010601f80410f8620820f2c8ff167106d663082ed147a259c2b741a384ae) (ReplayFast.packedGroup 6 0xac2ec809701c600a4352873d067601ec1a4805a8053012c03d8603088a00ac2ec85df072a165c2a48657090a2b0c3bd878500a22754403818f0c0a0664348401f80320164000897f00f6180c43e80250302215449c804b012e038c1688055041e082447c807b0c06012c2cb85490cae147400f880b101e13bc3ba87790425007e03d86030096165c2a486570a3a202c40789c30eea1de409e4019800a079401a8001004a054c02580d502de1a5c00c81e9040a047c211891c8033079401a8697000a035411b845312390006014800112fe07443094001805205cc025801f072a00a41e6807b03ca00d449c8181002201640d48445000213c458887810efe1d843c987a707ae32bc35c8d730a6214ac1e1818b030d0006222807b079a079401a801103520014025839502a6076c1ba833d0002262c26b8aa3007220440268aa0800300140a981db06ea0cf4222807b079a00440d488551272012c1ca808d11f2006402683df0eb61d7439888071386292c641850106d2333c64083e1005a000410480e0805b0f84002804b036e0ab451e820f0d6d00660ed802d01de053c00c811900e500e60ed815901de00b611781668053007c03d802d12fe07440148168805b00e4016816880b7012c2a48395011a166c03d8603088a358c1c28043005617642ef810f0a3a089440589c314960b840bb81dc805b01ec016804a8073012c00f83950b3615240f28035000a054c1e68181007201641c8844500b603942788b1115861e0402689c713d1016e007815303b60dd40d3804d07be1d6c47c8807023900e600281e5006a054c0c2802f82de1a5c1228163038e092c0f1819b005d007e0f2808500de007c013c95100be184a00fc005010a01bc03d81e5006a054c02d808d025a01942c78083003e2e640138039024e0604110898b0fc60b442888375067a02dc07e810d029e03a40668cd9139e06ec3bd87a5100e273205bc0c505f902164bf834b128901be002807b03ca00d402d804b00de00b44a8406f80f6079401a800500b6012c03784d5143e0604232851105a2082a037c1e5063200d4007800502a6076c0b181a500be01940ac81a70b9603bc0448111123901ae090895080bf09244a8405b82d2016403780250166172434b801100ca0762011c5bb0ada1a9c386822b1ba1005e4e8808501422422004c58f07650016002804b00be01ec214864b041a09cc00440058012005c002804b041a01ec00e805f0c3210a4052864b0bc2019c05f8023016e2402011c04b00be1784214807b0c961864052820d00ce02fc00e86d70046003c02d4067863a019a02dc04b041a017c30c8429014a01ec32585e100b60414130405b8b1e08d4239805f00f610a430c80a50c9602e445d84c500ca0ee412a8661077612f468387f28047012c106805f00b610a2002c0090096017c30c8429014a08342f0807b0c960c4433187f51496158c2a68a69025e008c3f989d10ff61e4c061857505a22bcc4f080e301b2087400286ad0e1e1b941158190802f01ac02f807b08521864052864b009603ac00b88cb041a003c00488e710d60b4c07b401781d6005c00440b191a2045c4694017809610a402f85e100f6083400e8619014a192c33087ff0fea1c9c4e18a4b0aea158c6318645002e02c402e80f7863a106a058c82117c602c443040178096017c30c8429014a08342f0807b0c9619843fa8a4b025e0e3c2ba87f30f0e005c096824f014e19b43a983c110120752075c0090096017c2f084290c32029403d864b0cc21fd4525857501ee1ffc39387f313a20bbc106831105a2299c020868b01b2029c0fb406b803a2404025842900be17841068017003a163c03588c5046a002402f807b08521864052864b0cc21fcc07583b3121101ae025842900be178403d820d002e007430c80a50c960c44034806b0cc624243df87f5071e292c09741218096165c0b9411b931608645c34027878a009c0b9887c804f124c1848035143e009c03283b881f303740dc84f104222b8202fc33900bd03de27785e502d5036e0a086a70d6e1d4c304819c8163038c15680f680bf017c02c807b001a1f1a035c07b009609845db87ff0e4e02c4004405f8852012c02f8059041a036c004820d002e175c03540f781c606d2035c69701ee01ac49940db80961db413087cf010e175c03580f91691017e02c805f0852048402c807b001a01ec00e80db118a02e411a849302360a6c0b6c843067a03ca08dc0650e86046c10040db9052012c106807b062201a448480db12020c54004412180b200740cb800f008e048421781f0824304b400e80090096083403d864b0b3219843fa8a4b14ca0e0c0b685490fe627540d687fd0f56201c3fd80170bba17941688a6901b211ec1338121039e1ada0cbc07b003a017c0e18b49078e02540cb890900d2231429d81291201070e03d805f010e012c2cc820d0c96005c33085d70fea1ff452587ab14da30f41c789010b9201940e1843b043602e45a08b968437012c03d864b0b3219843fa8a4b0a920b4453484790ee908664bf898b09621bfa0aec1b3038214a40ae420381ea1f8a0fbc09d0ac618f466486b48273163c61f40df8272040429386ab01be112c0be86ce83eb0b4c44587d882c7054c0b141f3808204ea02ac5970a922dcc3928723166a1af44e382ad18c2))) (q (q (ReplayFast.packedGroup 6 0x3400581e5006a00ac14681f907d900ae18c800d838a002c0068b49000a0a340fc8922801b01ec00581e5001a0714325804b000a03c40fc802b0eda018c03c81a1092611945ce88e10fe6201c5bd8549046a050c38880c70bf601b40278686805700140e2800d00f6002c0f281f9009603c42d1882911fa192c3b287f30e62201c01b88c5007202fc0d0807d0056119447080cf01b2039c5bd82d3190205fc063854b0a9a2b440ad806d064a013e19e808e8073003400581e5006e03c401c88e0808f01ec02585a30eca1fd44e187ff0e4e00140b2864716560e740fa403980f6002c0f2800d01c6012c2d187650fea270c0e288fd14961ffc35f87270fe6201c414864b05a6320464b868b083605940d8820902ea2bec66e403780f6002c0f2800d01e2012c2d187650fe6274441488fd006e238455c803900f6192c00581e5001a03c43f988070692333c62e850119021fd44e187310096168c41488fd038a001402384e3073202d416f81b71929011e03d864b0016079400680f10fe6201c1a48ccf0a021fd452589c30096168c47e81c509be13d41cc8749018100e602585d90bbe01ec2d187650fe6201c39889d10fea192c0028ab9069232042808c5d016a0b7c13681b70ab229a201bc07b0096168c3b287ff0e4e002c0f2800d05a21a2c3fa8a4b138620a447e80e302ca05d401c8399140e00da006c1c503c2001400640399496270c03d864b0096038c03382d1029500de025807b03da1fd44e180d30ff61e4c3f988070b46192c01787208063054c09c402f8096082403d86350d4e1adc36785ff199e317c31280a90d2900ae03d804b0b461d943fa89c30ffe1c9c3f9880713aa002c0f288fd1692192c00288c501722c845238901073a01940308161046200dc12a82050b1e0bb449f82d505ae30cc14385368043001403d804b0a92180c3028144803f062407f8ccf0d6d005e18480348017064c078800b002e02446618619035210b400e86eb11c20084031801e80430074375842d039a122a00fc07b00961d943f988070ffa1d8c3fa8a4b0ffe1c9c4e882d3120220a447e864b118a0d240508ab90a02242462e84950a2a125c16289e7087e156c1eb4017801600140f3800d851a092a005c01d000a002c01a828d0dc21bac1f6400b802e1bac03d864b009603c42d180bf0cc21fcc002876d038a00340568031000a01ec00580bc802f02fc18e80f100f6012c2d1864b017e19843f987ff0e4e201c4e88005038a09a40f081d7145a072414680211a72052400f8016804309a40ff80c6802f012c2d5804104d2001403d80cf05da08241318017051a085200fc07b13aa012c1ed815113e6232c1de88d2803303b4101401781da03d43f0400d918a005c470400780b201ec000864b0096197c0028019169205bc34b800d0156139c2cc86630fe61ff440387ab003e001c15284dd004225d403489f711a206ac0854021847e128a003cb490d2e00140b784e701aa01ec0f28195046e17ec21d88ed0a6214740d5800711a1007e05980d5005d0066000805900f6192c02581e5000a006400f83650fea270c588802100720014025826101aa021c071804e8043012c03d864b06ca1fd44e18b11072a0164096824f0042175c015800f008d00ae05c808716822d0a00fc019000a01ec0f28a370002016400f802b00e20c7407c8039808e021c091402b800a016403d82610eda035404380f90475007e002807b003e003c4658697001a071c03285c9034d007e03d804b000a240446280b901aa021c0328511032a09742fd8599040d0066000805905de0c4454b87f30fea274402080190042175c00f40218096169c00d401f8622012c1778a970fe6274402083150fea270c043867f09ce0bac587401986222a5c3fa89c303ca006409580210022007a010c31105a2012c03d8a970ffe1c9c34582ef0fe6274402087f513862754034864b0a92166400f807101c603dc1568c610412036a00fc2ef062201ec54b87f313a20104002826101aa021c010823a803301ec03481e5003200440a3401986220b44025807b152e1ffc393868b05de1fcc4e88041100e275439887f500d200140f28a370c96152400c801f065e0bc428e8349118e0b8455c8c83044a032200fc2ef000a28dc47380650b92069c6b24019809616642a4807b0c96079400289011212035404380650b9212fc0ca85fb048215fc1dd822107720942000c01902e600640b4800100f6079401a80050d26071c125833d0356007c49184e700561edc6ae87a280571a4c6a489448053087c402401f83ca00d418c80050d26092c0d581c7067a012c2cb854900f6054c09181df033630cc409880b0d7e292c0f5817900ee1aec10a8155034624cc02680571701006603d81e5006a0004025893910aa25fc0c0802510fa00640088059003e0e542d2809701c60b4401484e909de00ac47c84450cae320c28e850116fa1494028813f182e0f7a015c0e31026202c39389c3149605940ba402980f6012c08480e3088a16941ca8657000a2c3c561877b0f0a1e043bf805113a2201c0c787610f261e9c13583d71b16022a00fc95103ca00d400880590b1e23e40c0800110fa25fc42a807b127204244c583c5061e0d2436e401992fe000443e80250302215449c807b03ca0014025801900b2180c00f844519ce) (ReplayFast.packedGroup 6 0xae025831d00f6192c33087ff0e4e1fd45258d9504a6159a011c007003e00a403d864b0096002400585a30cc21fcc4e8831d00821fec3c989d506ba00ac0178209041e07040d988c301860084011402980f6192c02580090016168c33087f313a20c7402087fd0f56201c002835d0bbe17646c585f50e72011419d814908da1a4200fc07b0c96012c004800b000e168c33087fb0f261ff43d587630ffe1c9c3f988070f0e27441ae8005003e0c74020815d005e0b4c0a48c830b56051430185ff006208240168033088a11dc0be862d0a2200a2019c00b00f6192c00088cb0162144421986a1020500c6025831d00f6192c00585a30cc21ffc39385ab0ffa1eac3fa8a4b0fe600046ca80c10ac6159c06888310a9a11dc1cf402f80f6192c02580090016001c2d186610fe6274418e80410ff61e4c4ea87ff06ba00ac461818f004200b6025820f04120c7403d864b0016168c33087fb0f261ff43d587ff0d7e1fcc4e88005031e030c06f8023028a034422586a70a5e1c2c3418bd280570c7403d864b009619843fa8a4b0ffe1c9c002809d1b2a158c2d5833b01a2153439d4029813e00a200fc07b0c96012c004800b000e168c33087fd0f561ffc39387f3100e274400084130bb213dc28784e10332341430d817d038206cc18e8041145a15b42d582c50a9a15641e94007801600140038059078e05ba008c00b000a14c4121862d03821abc1b08832801f01b40a64009801e01c4004801f001601ec000801111a2001c1ed88ec80130024007c00f00b90026004807100230f1c0ed8095018e162c04a83c702510026008801f014a002c03d864b000a000443888d112fa076c034897505a20c4433187f30ffe1ff40a981a513a2201c3938763067a333c1b48773044200244a28029009a07f459d824c8053002c222804b07ba07bc1e183930229007e038801b000a076c04a80910396247200dc001000a25fc0e88029124500060058473000e012c03d80010c96168c33087f5138600ac239812d025600b4015807b0002192c025800b0b4619843fd87930ffa1d8c3fa89c30fe627543c3801b007e010c04085d11a4627cc381818d1065006e01682ef005601ec000864b0096002c2d186610ff61e4c3fe87ab0fea270c3f9880708e60794053801b09e206e406e8c41146632bc4d88647073a011400f8b7d0d0e0d4c143827f0506317c31381570abe07ea00fc07b0002192c025800b0b4619843f988071906320405387fb0f2611cc0f280050d5e317c348401b8016000402585a300f6029c015864b0cc21fec3c987f51496270c3ff86bf0fe6201c23981e5000a0c740718047055a04d403381750412083c2ad801f16fa006c6408144803f012c03d80010c96002c2d186610fea270c15680a700561ffc35f87f3100e06cc00f401b8096002c002800100f6192c2d186610fea006c47380a7005a1fec3c987f3100e275423981e508822df428881450c4e23bc5728702805b00ac03d80010c96012c00585a30cc21fcc4e88031005e00b44104031805604b403d80010c96012c2d186610fea270c239812a805f00ac03d80010c96012c00585a30cc21ff43d587f513861ffc35f831d01c604ec01784f101ae00ec5068a3300921c82017c04b0056002c000813b00f6192c2d186610fea270c07182ad063a029c3fd879314961ffc35f87f3100e11cc0f28047026a019c0ba855b1186320464182e1042d00b618b81f2805701ec000864b0096002c2d186610ffa1eac01584f1195e1fd44e18ccb01ae292c3f9880708e6079413280e5055a011401682ef049e085c6408074805b000402585a30056002c03d864b0cc21fcc40384f10ffa1eac3fa89c301ca0114242838f08fe190c1568cd9162209946578ccb01ae292c4ea89d108e6079401a8b7d042e1a1c089834f10c203ec465402b80560bbc03d80010c96012c00585a30cc21fec3c987fd0ec61fd452589c308e60794002824f005a23f413080b902f624041d580ca805b00ac0008033001e00ae03d80010c96012c00585a30cc21fec3c987fd0ec61fd44e187ff0e4e1fcc4e8861908e6079401a802b11fa098403f806300d20b44345890900a6240405180650b1e12fc1e283f9055100ae03d847303ca0004325804b0016168c33087f313a200d400287f51496270c40387310056320464188c7014e00dc01c8205041200bc43081db034a0cf46198ccf0d1200c46df802c807301ec23981e50002192c025800b0b4619843f989d1006a00ac463803705a600143fa8a4b13861ffc393880714ce28f41768861071e0e540ed81a501760cf461980f301f500de00580010096168c03d80a70c9619843fa8a4b13861fcc06c80e705d6318c23c812501c100ae03d847303ca0004325804b0b4619843f989d1006a00ac01b88c3005f012c107800b000201ec32585a30cc21fd44e18c61055a326c3fd87930fe6201c01783e10ab6050201bc04b0016000403d864b0b4619843fa89c318c20ab464d8a4b08e607940028c63056900ae03d847303ca0004325804b0b4619843f989d1006a0bac0154035849e0c44020402b81ce0364005800100f6192c02585a30cc21fd452581bf014e318c4e1847303ca001407083990569000600584730001003604d861c80170014006800b03ca00d401581e1006e10141254037800a)) (q (ReplayFast.packedGroup 5 0x1a4c09140038002003c41e800b00f6192c025801105de0d7400280070b46198447687f30ff627544038793190605240048549127e180c1d58b7b03320514367870d08e2000c1144009800e01ec000800f002223b4325804b0016168c33087f3100e320c41e80130022003c0008235000e01ec476864b0096002400585a30cc21fcc403814919061fec3c987ff0d7e001402b883d06ba0064357869d07fe00344214013846a012c2ef800d0605003e03d864b009600240058005078e05bc05286610ff61e4c3fe87ab0fe6201c4ea835d0002001c00981491906003c2a4860304820d7c0d68199028a177c2ec89dd184a13dc0e087b6801f01ec0058005078e05bc052801102da0014009800f0262175c008807b0c96002400583c702de029433087f3100e320c003814900ae1fec3c987fd0ec61ffc35f835d046a0064195801b007a210408b8af91065006e00280290289006604d81c102e202640cf400f802200140a9884306aa003c04c400d801601ec325833d01320da40064013801201ec00280110016001c02b864b078e05bc05286610fe62754009804b00f604cc19e81bc8027001400881d302a6210c2d78355002500460028019047a002400f801b11f2001c01080190bae01ec0058057004600440b98854804701ec1a482d30016012c619879d1026112c393872f0b56089a008c005003e006c47c807b06920024003800b00ae27d401080190262175c169804b011a0f1c096835d0002008c0138445005a1c7c3ad87a30f6a1f6c2d582430022204c397802a802301ec00584450c4a17fc316824300020014641836900221abc27b8171081e3692016c07b13a2201c6cc851d044200a62fd80ae804f0d740134023820e046a010c07b0016015c02585970b4a01ac08388dd13ea045c4c5401980f6002c0038009000a007c00d805711f20f1c0b7812d06ba1aec33f88dd123a27d40a980770222262c0a6813701122c0404982590032017c0d484f9091e060c222838f02b627e466a84ad0e660eec3af401f8012002c03d864b00960d7400080070b4619843f987ff0fea1fec4e889d50e4e292c3c9801f107a234418b818f05a216ac01480210186008c015cd991486098a014c0090096000418b807b0c96002c2d186610ffe1c9c16885ab107a1fcc40389d10bbe1764476850115720404418401f80f6192c02580090016001c2d186610ff61e4c3ff87270fe6201c4e887f5000a0d741e3801f063a0104014802305a6052464185ab028a180c2ff802b0412098c01681c10b761abc353869d02be11bc28786fc805b01ec325804b0016168c33087fd0f561fcc3c387b70065) (ReplayFast.packedGroup 2 0x3ad038a000c00b800100062d2400580050cbe0f1c00e87b11001000e0008005000624840038939078e1a4c35d8215035e04c400a8380800f0004001892107120e1c002807b0c960f1c0b780a50cc21fcc5bd88e2800700140088003004a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h26 h30 h44 h58 h64 h84 h92 h122 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2810⟩,⟨⟨(R u7 Z311 7),Z3961,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1139 7),(R (R Z2141 u44 44) u58 58),Z3230⟩,⟨⟨Z496,Z4067,Z496,Z496⟩,(R (R Z1388 u89 89) u92 92),(R u126 Z2371 126),Z3472⟩,⟨⟨(R Z702 u94 94),(R Z4139 u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1659,Z2618,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u101 Z1939 101),Z2875⟩,⟨⟨(R u7 Z340 7),(R Z3979 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1186,Z2205,(R Z3315 u127 127)⟩,⟨⟨Z531,Z4085,Z531,Z531⟩,(R u30 Z1449 30),Z2435,Z3564⟩,⟨⟨(R u71 Z745 71),Z4158,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1735,Z2655,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1000 84),Z2025,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),(R Z4016 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2259,Z3341⟩,⟨⟨Z573,Z4103,Z573,Z573⟩,Z1560,Z2484,Z3613⟩,⟨Z776,Z1788,Z2687,Z3786⟩⟩,⟨⟨⟨Z185,Z3943,Z185,Z185⟩,Z1050,Z2060,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z455,(R Z4050 u93 93),Z455,Z455⟩,(R u57 Z1254 57),(R u37 Z2281 37),Z3424⟩,⟨⟨(R Z620 u5 5),Z4120,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1609 30),(R Z2562 u58 58),Z3656⟩,⟨Z800,Z1846,Z2766,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z873 26),(R u37 Z1906 37),Z2817⟩,⟨⟨(R u71 Z320 71),Z3966,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R (R Z2164 u105 105) u122 122),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,(R (R Z1392 u92 92) u123 123),(R u126 Z2375 126),Z3495⟩,⟨⟨(R u7 Z713 7),Z4143,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u113 113) u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z938 u20 20),Z1958,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4003,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1202,(R (R Z2220 u105 105) u123 123),Z3321⟩,⟨⟨Z541,Z4089,Z541,Z541⟩,(R u30 Z1502 30),Z2450,Z3572⟩,⟨⟨(R u71 Z751 71),(R Z4164 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1753,Z2664,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1009 84),Z2030,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z415 65),Z4037,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1226 84),Z2263,Z3355⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1566,(R u57 Z2490 57),Z3618⟩,⟨Z780,Z1814,(R u84 Z2692 84),Z3801⟩⟩,⟨⟨⟨Z284,Z3947,Z284,Z284⟩,(R u30 Z1087 30),(R u57 Z2074 57),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z467,(R Z4054 u93 93),Z467,Z467⟩,(R u26 Z1302 26),Z2330,Z3432⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4124,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R u30 Z1617 30),Z2586,Z3665⟩,⟨Z804,Z1858,(R u126 Z2790 126),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z887 u20 20),(R u37 Z1911 37),Z2839⟩,⟨⟨(R u71 Z328 71),Z3970,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R Z2169 u122 122),(R u126 Z3302 126)⟩,⟨⟨Z515,Z4075,Z515,Z515⟩,(R u26 Z1398 26),Z2388,Z3506⟩,⟨⟨(R u7 Z722 7),Z4148,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1723,(R Z2645 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3914,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z948 84),(R u37 (R u7 Z1974 7) 37),Z2890⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2251,Z3325⟩,⟨⟨Z552,Z4093,Z552,Z552⟩,(R u30 Z1508 30),(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨Z764,Z1758,(R u84 Z2677 84),Z3769⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,(R u84 Z1019 84),Z2048,(R u57 Z3003 57)⟩,⟨⟨(R u26 Z443 26),Z4041,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2267,Z3385⟩,⟨⟨Z594,Z4111,Z594,Z594⟩,Z1572,(R u57 Z2503 57),Z3633⟩,⟨Z788,Z1822,(R u37 Z2712 37),Z3816⟩⟩,⟨⟨⟨Z289,Z3951,Z289,Z289⟩,Z1121,Z2086,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z479,(R Z4058 u93 93),Z479,Z479⟩,Z1353,Z2342,Z3437⟩,⟨⟨Z656,(R Z4130 u127 127),Z656,Z656⟩,Z1642,(R (R Z2591 u113 113) u122 122),Z3689⟩,⟨Z811,Z1864,Z2795,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z902 84),(R u101 Z1934 101),Z2859⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3974,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R Z2191 u44 44),(R u126 Z3306 126)⟩,⟨⟨Z523,Z4080,Z523,Z523⟩,(R u26 Z1406 26),Z2404,Z3547⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1729,Z2649,Z3746⟩⟩,⟨⟨⟨Z87,Z3919,Z87,Z87⟩,Z961,(R u101 (R u71 Z2000 71) 101),Z2910⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2255,Z3333⟩,⟨⟨(R Z569 u44 44),Z4097,(R Z569 u44 44),(R Z569 u44 44)⟩,(R u30 (R u26 Z1517 26) 30),Z2480,Z3602⟩,⟨Z771,Z1763,(R u84 Z2682 84),Z3778⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3937 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,Z2055,(R u57 Z3013 57)⟩,⟨⟨(R u26 Z450 26),Z4045,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1248 57),Z2271,Z3401⟩,⟨⟨(R Z598 u92 92),Z4116,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1603 u93 93) u127 127),Z2548,Z3651⟩,⟨Z795,(R Z1840 u44 44),Z2754,Z3825⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3955,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1127 u94 94),Z2126,(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨(R Z490 u90 90),(R Z4062 u93 93),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1365,Z2366,Z3446⟩,⟨⟨Z693,Z4134,Z693,Z693⟩,(R (R Z1655 u92 92) u94 94),Z2597,Z3706⟩,⟨(R u1 Z827 1),Z1868,(R Z2802 u117 117),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z859 u89 89) u113 113),(R u101 Z1890 101),Z2811⟩,⟨⟨(R u7 Z314 7),Z3963,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1143 7),(R Z2142 u58 58),Z3231⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u126 Z2372 126),Z3477⟩,⟨⟨(R Z703 u94 94),Z4140,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2619,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,Z928,(R u101 Z1940 101),Z2878⟩,⟨⟨(R u7 Z341 7),Z4000,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1191,(R (R Z2217 u105 105) u123 123),Z3317⟩,⟨⟨Z535,Z4086,Z535,Z535⟩,(R u30 Z1450 30),Z2437,Z3568⟩,⟨⟨(R u71 Z746 71),Z4159,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1749,Z2658,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1002 84),Z2026,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z392 1),(R Z4034 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,Z2260,Z3351⟩,⟨⟨Z574,Z4104,Z574,Z574⟩,Z1562,Z2485,Z3614⟩,⟨Z777,Z1791,(R u84 Z2688 84),Z3787⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3944 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2061,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u26 Z456 26),(R Z4051 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u26 Z1291 26),(R u37 Z2291 37),Z3425⟩,⟨⟨(R Z621 u5 5),Z4121,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1611,(R Z2563 u58 58),Z3658⟩,⟨Z801,Z1852,Z2769,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z881 26),(R u37 Z1907 37),Z2821⟩,⟨⟨(R u71 Z321 71),Z3967,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R (R Z2166 u105 105) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,(R (R Z1393 u89 89) u123 123),Z2382,Z3500⟩,⟨⟨(R u7 Z714 7),Z4144,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z940 u20 20),(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z361 71),Z4004,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1203 u20 20),(R Z2221 u123 123),Z3322⟩,⟨⟨Z545,Z4090,Z545,Z545⟩,(R u30 Z1503 30),(R (R Z2456 u44 44) u64 64),Z3575⟩,⟨⟨Z758,(R Z4166 u127 127),Z758,Z758⟩,Z1754,Z2674,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1012 84),Z2031,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z424 65),Z4038,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1227 84),Z2264,Z3359⟩,⟨⟨Z581,Z4108,Z581,Z581⟩,Z1568,(R u57 Z2493 57),Z3619⟩,⟨Z782,Z1817,(R u84 Z2693 84),Z3803⟩⟩,⟨⟨⟨Z285,Z3948,Z285,Z285⟩,Z1089,(R u57 Z2076 57),Z3095⟩,⟨⟨Z470,(R Z4055 u93 93),Z470,Z470⟩,(R u30 (R u26 Z1305 26) 30),Z2333,Z3433⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4125,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1623,(R (R Z2588 u113 113) u122 122),Z3666⟩,⟨Z806,Z1859,Z2792,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z891 84),(R u37 Z1913 37),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u71 Z330 71),Z3971,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2170,(R u126 Z3303 126)⟩,⟨⟨Z519,Z4076,Z519,Z519⟩,Z1400,Z2392,Z3521⟩,⟨⟨(R u7 Z723 7),Z4149,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1724,(R (R Z2646 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z950 84),(R u101 (R u71 Z1988 71) 101),Z2907⟩,⟨⟨(R u71 Z366 71),Z4008,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,Z2252,Z3327⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,(R u30 (R u26 Z1511 26) 30),Z2475,Z3593⟩,⟨Z765,Z1759,Z2679,Z3774⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3932,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1020 84) u92 92),Z2049,(R u57 Z3010 57)⟩,⟨⟨Z444,Z4042,Z444,Z444⟩,(R u57 (R u26 Z1242 26) 57),Z2268,Z3386⟩,⟨⟨(R Z595 u92 92),(R Z4113 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1574,Z2511,Z3644⟩,⟨Z790,Z1825,(R u37 Z2716 37),Z3820⟩⟩,⟨⟨⟨Z290,Z3952,Z290,Z290⟩,(R Z1123 u94 94),Z2117,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z481,(R Z4059 u93 93),Z481,Z481⟩,Z1362,Z2344,Z3439⟩,⟨⟨(R u30 Z668 30),(R Z4131 u127 127),(R u30 Z668 30),(R u30 Z668 30)⟩,Z1652,(R (R Z2592 u113 113) u122 122),Z3696⟩,⟨(R u1 Z814 1),Z1865,(R u126 Z2796 126),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,(R u84 Z903 84),(R u101 Z1936 101),Z2862⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,(R u71 Z1175 71),(R Z2193 u44 44),Z3308⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,(R u26 Z1407 26),Z2408,Z3550⟩,⟨⟨(R u71 Z739 71),Z4154,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1730,Z2650,Z3750⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z969,Z2011,Z2911⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1219 84),Z2256,Z3335⟩,⟨⟨(R Z570 u44 44),Z4098,(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R u30 Z1524 30) u62 62),Z2481,Z3603⟩,⟨Z773,Z1765,(R u84 Z2683 84),Z3780⟩⟩,⟨⟨⟨Z182,(R Z3938 u127 127),Z182,Z182⟩,Z1032,Z2056,(R u57 Z3014 57)⟩,⟨⟨(R u26 Z452 26),Z4046,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u57 Z1250 57),Z2274,Z3403⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,(R (R Z1605 u93 93) u127 127),Z2551,Z3652⟩,⟨Z796,(R Z1842 u44 44),Z2757,Z3826⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1128 u94 94),Z2135,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R Z491 u90 90),(R (R Z4064 u93 93) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1366,(R u126 Z2367 126),Z3458⟩,⟨⟨(R Z699 u94 94),Z4135,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1656 u94 94),Z2613,Z3707⟩,⟨Z833,Z1869,Z2806,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2813⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3964 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),(R (R Z2143 u44 44) u58 58),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z499,Z4069,Z499,Z499⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2373,Z3483⟩,⟨⟨(R Z704 u94 94),Z4141,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u37 (R u1 Z1672 1) 37),Z2620,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3907 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4001 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1197,(R Z2218 u105 105),Z3318⟩,⟨⟨Z538,Z4087,Z538,Z538⟩,(R Z1473 u61 61),Z2439,Z3569⟩,⟨⟨(R u71 Z748 71),(R Z4161 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1750,Z2659,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1006 84),Z2028,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,Z2261,Z3352⟩,⟨⟨Z576,Z4105,Z576,Z576⟩,Z1563,Z2486,Z3616⟩,⟨Z778,Z1799,(R u84 Z2689 84),Z3789⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3945,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1076,(R u57 Z2067 57),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨(R u26 Z459 26),(R Z4052 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u30 (R u26 Z1293 26) 30),(R Z2299 u61 61),Z3427⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1612,(R Z2565 u58 58),Z3661⟩,⟨Z802,Z1853,Z2772,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z882 26),(R u37 Z1908 37),Z2824⟩,⟨⟨(R u71 Z322 71),Z3968,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1158 71),(R (R Z2167 u105 105) u122 122),(R Z3237 u61 61)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u26 Z1395 26),Z2383,Z3501⟩,⟨⟨(R u7 Z716 7),(R Z4146 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2643 u113 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3912,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z945 84),(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4005,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1205 u20 20),(R (R Z2222 u105 105) u123 123),Z3323⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R u30 (R u26 Z1505 26) 30),(R (R Z2458 u44 44) u64 64),Z3578⟩,⟨Z759,Z1755,Z2675,Z3763⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,(R (R u84 Z1017 84) u92 92),Z2033,(R u57 Z3001 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4039,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1228,Z2265,Z3382⟩,⟨⟨Z587,Z4109,Z587,Z587⟩,Z1569,(R u57 Z2497 57),Z3620⟩,⟨Z785,Z1818,Z2694,Z3805⟩⟩,⟨⟨⟨Z287,Z3949,Z287,Z287⟩,(R u30 Z1091 30),(R u57 Z2080 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z473,(R Z4056 u93 93),Z473,Z473⟩,(R (R u26 Z1312 26) u58 58),Z2336,Z3434⟩,⟨⟨Z652,Z4126,Z652,Z652⟩,(R Z1631 u64 64),(R (R Z2589 u113 113) u122 122),Z3668⟩,⟨Z808,Z1860,(R u126 Z2793 126),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z894 84),(R u101 Z1932 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u71 Z331 71),Z3972,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),Z2183,(R u126 Z3304 126)⟩,⟨⟨Z520,(R Z4078 u127 127),Z520,Z520⟩,Z1401,Z2394,Z3524⟩,⟨⟨Z728,Z4150,Z728,Z728⟩,Z1726,Z2647,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3916,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z952 84),(R u101 (R u71 Z1997 71) 101),Z2908⟩,⟨⟨(R u71 Z367 71),Z4009,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1213 84),Z2253,Z3328⟩,⟨⟨Z563,Z4095,Z563,Z563⟩,(R u30 (R u26 Z1512 26) 30),Z2478,Z3596⟩,⟨Z768,Z1760,(R u84 Z2680 84),Z3775⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3933,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1021 84) u92 92),Z2051,(R u57 Z3011 57)⟩,⟨⟨(R u26 Z446 26),Z4043,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u57 (R u26 Z1244 26) 57),Z2269,Z3388⟩,⟨⟨(R Z596 u92 92),Z4114,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1584,Z2541,Z3645⟩,⟨Z791,Z1831,(R Z2722 u61 61),Z3823⟩⟩,⟨⟨⟨Z292,Z3953,Z292,Z292⟩,(R Z1124 u94 94),Z2122,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z484,(R Z4060 u93 93),Z484,Z484⟩,Z1363,(R Z2353 u62 62),Z3443⟩,⟨⟨(R u30 Z671 30),Z4132,(R u30 Z671 30),(R u30 Z671 30)⟩,(R (R Z1653 u92 92) u94 94),(R Z2593 u122 122),Z3701⟩,⟨(R u1 Z823 1),Z1866,(R u126 Z2797 126),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3901,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z906 84),(R u101 Z1937 101),Z2866⟩,⟨⟨(R u7 Z335 7),Z3976,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1177,(R Z2194 u44 44),Z3309⟩,⟨⟨Z526,Z4083,Z526,Z526⟩,(R u26 Z1410 26),(R (R Z2432 u109 109) u127 127),Z3551⟩,⟨⟨(R u71 Z740 71),Z4155,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1732,Z2652,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z997 84),Z2022,(R u57 Z2920 57)⟩,⟨⟨Z386,Z4013,Z386,Z386⟩,(R u84 Z1220 84),Z2257,Z3337⟩,⟨⟨(R Z571 u44 44),(R Z4101 u127 127),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1553,Z2482,Z3604⟩,⟨Z774,Z1773,Z2685,Z3782⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3939,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1038,Z2057,(R u57 Z3015 57)⟩,⟨⟨Z453,Z4047,Z453,Z453⟩,(R u57 Z1251 57),Z2275,Z3405⟩,⟨⟨Z605,Z4118,Z605,Z605⟩,Z1606,Z2557,Z3653⟩,⟨Z797,(R Z1843 u44 44),Z2760,Z3827⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3957,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1135 7),(R (R Z2138 u44 44) u58 58),(R u126 Z3198 126)⟩,⟨⟨Z493,Z4065,Z493,Z493⟩,Z1367,Z2368,Z3467⟩,⟨⟨Z700,Z4136,Z700,Z700⟩,(R Z1657 u92 92),Z2615,Z3708⟩,⟨(R u65 Z840 65),Z1870,Z2807,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z869 26),Z1905,Z2815⟩,⟨⟨(R u71 Z319 71),Z3965,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1146 7),Z2158,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z500,Z4070,Z500,Z500⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u126 Z2374 126),Z3488⟩,⟨⟨(R u7 Z710 7),Z4142,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2630,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3908 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,Z935,Z1957,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4002,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨⟨Z540,Z4088,Z540,Z540⟩,(R u30 (R u26 Z1501 26) 30),Z2444,Z3570⟩,⟨⟨(R u71 Z749 71),Z4162,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1752,Z2661,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1008 84),Z2029,(R u57 Z2928 57)⟩,⟨⟨Z410,Z4036,Z410,Z410⟩,(R u84 Z1225 84),Z2262,Z3353⟩,⟨⟨Z577,Z4106,Z577,Z577⟩,Z1565,Z2487,Z3617⟩,⟨Z779,Z1813,(R u84 Z2691 84),Z3791⟩⟩,⟨⟨⟨Z189,Z3946,Z189,Z189⟩,(R u30 Z1085 30),(R u57 Z2070 57),(R (R Z3076 u44 44) u58 58)⟩,⟨⟨(R u26 Z460 26),(R Z4053 u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u30 (R u26 Z1299 26) 30),Z2329,Z3430⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,Z1614,(R Z2567 u58 58),Z3663⟩,⟨Z803,Z1856,(R Z2778 u62 62),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z884 26),(R u37 Z1910 37),Z2829⟩,⟨⟨(R u71 Z327 71),Z3969,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),(R (R Z2168 u105 105) u122 122),(R u126 Z3301 126)⟩,⟨⟨Z514,Z4074,Z514,Z514⟩,(R u26 Z1397 26),Z2385,Z3505⟩,⟨⟨(R u7 Z720 7),Z4147,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,(R (R Z2644 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z947 84),(R u37 (R u7 Z1973 7) 37),Z2887⟩,⟨⟨(R u71 Z364 71),Z4006,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1209 84),Z2250,Z3324⟩,⟨⟨Z548,Z4092,Z548,Z548⟩,(R u30 (R u26 Z1506 26) 30),(R (R Z2460 u44 44) u64 64),Z3579⟩,⟨Z762,Z1757,Z2676,Z3764⟩⟩,⟨⟨⟨Z156,Z3930,Z156,Z156⟩,(R (R u84 Z1018 84) u92 92),Z2034,(R u57 Z3002 57)⟩,⟨⟨Z440,Z4040,Z440,Z440⟩,Z1232,Z2266,Z3384⟩,⟨⟨(R Z593 u92 92),Z4110,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1571,(R u57 Z2499 57),Z3632⟩,⟨Z787,Z1819,(R u37 Z2703 37),Z3810⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,(R u30 Z1094 30),(R u57 Z2083 57),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z477,(R Z4057 u93 93),Z477,Z477⟩,Z1341,Z2340,Z3436⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,Z1641,(R Z2590 u113 113),Z3670⟩,⟨Z809,Z1861,(R u126 Z2794 126),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,(R u101 Z1933 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u71 Z332 71),Z3973,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),Z2188,(R u126 Z3305 126)⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,Z1404,Z2401,Z3545⟩,⟨⟨(R u71 Z733 71),(R Z4152 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1728,Z2648,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3918,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,(R u101 (R u71 Z1999 71) 101),Z2909⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1215 84),Z2254,Z3331⟩,⟨⟨(R Z568 u44 44),Z4096,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u30 Z1514 30),Z2479,Z3601⟩,⟨Z769,Z1761,Z2681,Z3776⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3934,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1022 84) u92 92),Z2054,(R u57 Z3012 57)⟩,⟨⟨Z447,Z4044,Z447,Z447⟩,(R u57 (R u26 Z1245 26) 57),Z2270,Z3390⟩,⟨⟨(R Z597 u92 92),Z4115,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1585,Z2545,Z3647⟩,⟨Z794,(R Z1839 u44 44),Z2753,Z3824⟩⟩,⟨⟨⟨Z293,Z3954,Z293,Z293⟩,(R Z1126 u94 94),Z2124,(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R Z487 u90 90),(R Z4061 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1364,(R Z2354 u62 62),Z3445⟩,⟨⟨Z674,Z4133,Z674,Z674⟩,(R (R Z1654 u92 92) u94 94),Z2594,Z3703⟩,⟨(R u1 Z825 1),Z1867,(R u126 Z2799 126),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u90 90),(R u101 Z1938 101),Z2869⟩,⟨⟨(R u7 Z339 7),Z3977,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R Z2195 u44 44),Z3310⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,Z1413,(R (R Z2434 u109 109) u127 127),Z3563⟩,⟨⟨(R u71 Z742 71),(R Z4157 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1734,Z2653,Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z999 84),Z2023,(R u57 Z2921 57)⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,(R u84 Z1221 84),Z2258,Z3339⟩,⟨⟨(R Z572 u44 44),(R Z4102 u127 127),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1557,Z2483,Z3610⟩,⟨Z775,Z1787,(R u84 Z2686 84),Z3784⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3941,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1046 u5 5),Z2059,Z3052⟩,⟨⟨(R u26 Z454 26),(R Z4049 u127 127),(R u26 Z454 26),(R u26 Z454 26)⟩,(R u57 Z1253 57),(R u37 Z2278 37),Z3422⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,(R u30 Z1608 30),Z2560,Z3654⟩,⟨Z798,(R Z1844 u44 44),Z2765,Z3828⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3959 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),(R (R Z2140 u44 44) u58 58),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z494,Z4066,Z494,Z494⟩,Z1384,(R u126 Z2369 126),Z3469⟩,⟨⟨(R Z701 u94 94),Z4137,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1658 u92 92) u94 94),Z2616,Z3710⟩,⟨(R u65 Z843 65),(R u37 Z1875 37),Z2808,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
