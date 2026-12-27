import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s1723994 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12282388627) (lf 123710025195735) (lf 3211591)) (node (lf 1269907) (lf 69823216705591) (lf 7449960491) (lf 12482723847)) (node (lf 14966579351) (lf 1925325) (lf 1728691) (lf 139649252048936)) (node (lf 1333122667527872520) (lf 999917878962176198) (lf 3326211) (lf 14362001475))) (node (node (lf 1237127) (lf 105015777091763) (lf 106389051217826615441096736) (lf 3473751)) (node (lf 47832446984211) (lf 140200551833775) (lf 16980484331) (lf 17046683655)) (node (lf 123708011454623) (lf 15906611405) (lf 1999064) (lf 12885426228)) (node (lf 1941677) (lf 15101272277) (lf 3244303) (lf 15301640271))) (node (node (lf 42334217805837) (lf 12953526441) (lf 15504023779) (lf 3408231)) (node (lf 10330573015638421454856) (lf 680003) (lf 17114718439) (lf 125354526933016)) (node (lf 1368227) (lf 14027432081) (lf 17114833147) (lf 13893025846)) (node (lf 16040583343) (lf 14967070875) (lf 3359011) (lf 139652339056726))) (node (node (lf 1187857) (lf 16980123805) (lf 56631493189671) (lf 3416479)) (node (lf 1279039888305635340) (lf 12027736546106338197510) (lf 1007715) (lf 138548935098396)) (node (lf 100616656707747) (lf 1531272257522516036) (lf 115457101795695841518534718) (lf 126456320278586)) (node (lf 11879686289) (lf 139103322218715) (lf 3408183) (lf 11879686289)))) (node (node (node (lf 1597587) (lf 20669964338) (lf 140202833862815) (lf 3195211)) (node (lf 14161240211) (lf 69823216672799) (lf 16040960235) (lf 1597575)) (node (lf 35736342749209) (lf 1925315) (lf 2007253) (lf 105564659515436)) (node (lf 828759099802173576) (lf 1777753) (lf 3457285) (lf 15302418532))) (node (node (lf 22541129293829) (lf 855785096552530086) (lf 1013431976714764496) (lf 3342685)) (node (lf 118208171548823) (lf 4362592305) (lf 15906676909) (lf 94568200896536)) (node (lf 123705863938193) (lf 663631) (lf 1769656) (lf 1695796)) (node (lf 4228259887) (lf 1843417) (lf 3211543) (lf 17046683727))) (node (node (lf 112711552966797) (lf 1531963) (lf 8634112179769926238370) (lf 3359083)) (node (lf 101715094462601) (lf 1728707) (lf 9372022478413690945710) (lf 92369446043676)) (node (lf 15235080355) (lf 15101206673) (lf 17114816747) (lf 125356540198966)) (node (lf 35737416605737) (lf 53332555817045) (lf 3522857) (lf 139653010145376))) (node (node (lf 5435957257) (lf 1564735) (lf 108203214782563297027211302) (lf 3383707)) (node (lf 1302559) (lf 14564335815) (lf 811059) (lf 100066832859176)) (node (lf 127005875298467) (lf 9003002018649834406084) (lf 140204511707326) (lf 13087801408)) (node (lf 12953460881) (lf 123709890928797) (lf 3391803) (lf 12953460881)))) (node (node (node (lf 4630585349) (lf 2523189) (lf 8265145767599913156766) (lf 3375445)) (node (lf 14228357272) (lf 106115691372719) (lf 15772442795) (lf 14362001415)) (node (lf 35736342732817) (lf 6241755205) (lf 8523800679) (lf 117659287601196)) (node (lf 58827831877675) (lf 53332287332377) (lf 3383707) (lf 17046683715))) (node (node (lf 9740061023700435124228) (lf 855784546461073558) (lf 1013430876934635680) (lf 3490145)) (node (lf 6715326495144419672198) (lf 12953575601) (lf 139104127590605) (lf 105563317338136)) (node (lf 123708011454617) (lf 1712335) (lf 8389615723) (lf 15301640244)) (node (lf 4228243495) (lf 1794139) (lf 3424537) (lf 125358553464916))) (node (node (lf 1433745) (lf 12953542829) (lf 59930430971973) (lf 3539315)) (node (lf 101715631349897) (lf 46734412128261) (lf 15973843120) (lf 102265050841116)) (node (lf 15302230178) (lf 14430150867) (lf 8389615725) (lf 105565599039546)) (node (lf 11215841098488869093392) (lf 53332555767885) (lf 3178801) (lf 138553901154406))) (node (node (lf 11879587985) (lf 69823350956091) (lf 130857387704518) (lf 11274616839)) (node (lf 4228112407) (lf 114362498449544) (lf 2007267) (lf 11274936360)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 8523849793) (lf 117660629778496)) (node (lf 3557187619) (lf 139103053717709) (lf 3375425) (lf 3557187619)))) (node (node (node (lf 188423) (lf 11437512784544503578662) (lf 53332690051105) (lf 3490133)) (node (lf 47830433718291) (lf 140200686117023) (lf 68726792429645) (lf 15301927012)) (node (lf 106113677910173) (lf 15906513101) (lf 7986798647) (lf 138550008840236)) (node (lf 1351139265060642858) (lf 123709622509721) (lf 3195149) (lf 14362001487))) (node (node (lf 756688309946753158) (lf 101717107875993) (lf 6778806307) (lf 3457381)) (node (lf 48930482233367) (lf 106115288670369) (lf 1957999) (lf 13892780056)) (node (lf 8265006124671624773784) (lf 1712209) (lf 8523833435) (lf 102266795671606)) (node (lf 11745452199) (lf 6107586587) (lf 3277083) (lf 123159664394326))) (node (node (lf 1433759) (lf 16980074669) (lf 130307497681093) (lf 3187075)) (node (lf 10404368998033204142098) (lf 15369609413) (lf 1007735) (lf 117658213859356)) (node (lf 30239724216359) (lf 1744981) (lf 16980599021) (lf 116560715481146)) (node (lf 12953460911) (lf 68725987057693) (lf 3473717) (lf 12953460911))) (node (node (lf 1204243) (lf 69823350956079) (lf 57731273498665) (lf 425991)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 2056403) (lf 123156577386536)) (node (lf 57727649128457) (lf 122610110881991) (lf 3195139) (lf 138551351017536)) (node (lf 3691405331) (lf 1826911) (lf 3178821) (lf 3691405331))))) (node (node (node (node (lf 1204359) (lf 12550824083) (lf 140202833862875) (lf 3227975)) (node (lf 1466515) (lf 69823216705583) (lf 7181459499) (lf 12483354682)) (node (lf 14966841503) (lf 1794255) (lf 1126034062429536434) (lf 11543150636)) (node (lf 101716705222823) (lf 999917878962176150) (lf 3350935) (lf 14362894422))) (node (node (lf 1368199) (lf 105015777091751) (lf 123710025212113) (lf 3490135)) (node (lf 47832447049751) (lf 140200551833759) (lf 15906726061) (lf 17046757502)) (node (lf 88521223381137) (lf 14832738445) (lf 1999032) (lf 548916)) (node (lf 1433647) (lf 15101272277) (lf 3260687) (lf 15302516836))) (node (node (lf 9887797112474236461060) (lf 12953526425) (lf 15772459235) (lf 3457383)) (node (lf 1261056276323049480) (lf 811075) (lf 16040911023) (lf 126454038577176)) (node (lf 1859747) (lf 1843409) (lf 16980599019) (lf 116560447045686)) (node (lf 1450033) (lf 14698569883) (lf 3457315) (lf 125359358771296))) (node (node (lf 1140957193) (lf 16979959965) (lf 108203214782563847118798918) (lf 3441021)) (node (lf 1279072873855819802) (lf 15503909063) (lf 1007699) (lf 139648446742556)) (node (lf 100617059377319) (lf 1531274456545771588) (lf 140204578824415) (lf 138550948364346)) (node (lf 106114751733905) (lf 123709890977949) (lf 3506487) (lf 106114751733905)))) (node (node (node (lf 1597603) (lf 20669964338) (lf 140202699612375) (lf 3244363)) (node (lf 10470228114) (lf 96114251522628260181950494) (lf 15906726115) (lf 1695879)) (node (lf 53328528793625) (lf 1925339) (lf 16980549861) (lf 13087637548)) (node (lf 1400875) (lf 53332287348821) (lf 3482023) (lf 15436636262))) (node (node (lf 22541666164741) (lf 855785096552530070) (lf 1013431976714764448) (lf 3211615)) (node (lf 118209782161559) (lf 4362592289) (lf 16980484301) (lf 10200973336)) (node (lf 123708011454621) (lf 647239) (lf 16376332472) (lf 14227767348)) (node (lf 7449485359) (lf 15101272217) (lf 3277079) (lf 17047347326))) (node (node (lf 9961593105864873607174) (lf 11585104751532957909034) (lf 1876069) (lf 3285391)) (node (lf 12416458905) (lf 1859779) (lf 16040960209) (lf 94568469331996)) (node (lf 15235113123) (lf 5839167571) (lf 17114816731) (lf 126456051843126)) (node (lf 26941055115281) (lf 68725987057755) (lf 3391789) (lf 126459138850916))) (node (node (lf 10805715081) (lf 35738356244535) (lf 131407143526567) (lf 10200743943)) (node (lf 4228128799) (lf 14564253833) (lf 679987) (lf 102265856147496)) (node (lf 127005875364007) (lf 1761367) (lf 140204511576254) (lf 12885549120)) (node (lf 7084346957107568115856) (lf 139103322218701) (lf 3211583) (lf 7084346957107568115856)))) (node (node (node (lf 4630618117) (lf 1499191) (lf 9371950412022486253726) (lf 3391829)) (node (lf 1237015) (lf 106115691372703) (lf 1941613) (lf 14362402902)) (node (lf 35736342700049) (lf 5167947789) (lf 8523800663) (lf 123156845821996)) (node (lf 58827831861283) (lf 14564384981) (lf 3178761) (lf 17047249022))) (node (node (lf 10268844169) (lf 106115288719529) (lf 1859683) (lf 3514795)) (node (lf 7895918115861830975622) (lf 106115691389105) (lf 139104127590573) (lf 10201096216)) (node (lf 123708011454609) (lf 1695943) (lf 8389615707) (lf 15435874356)) (node (lf 11879702695) (lf 6376104027) (lf 3490073) (lf 126458065109076))) (node (node (lf 1695889) (lf 12953542813) (lf 1603340847951945826) (lf 3162487)) (node (lf 7969822190145161576584) (lf 55531042021381) (lf 130857723101360) (lf 105563585773596)) (node (lf 15302230184) (lf 14698602707) (lf 8389615709) (lf 13087752250)) (node (lf 11879702701) (lf 68725987057749) (lf 3375413) (lf 139653412798566))) (node (node (lf 14027071633) (lf 35738356211759) (lf 130857387704486) (lf 11275395112)) (node (lf 6375858207) (lf 118760544960648) (lf 2007251) (lf 13892911144)) (node (lf 26940786663433) (lf 103367511405016791359471638) (lf 8523620417) (lf 123158187999296)) (node (lf 3557187603) (lf 139103053717661) (lf 3408193) (lf 3557187603)))) (node (node (node (lf 319495) (lf 11437512784544503578646) (lf 6510338081) (lf 3539285)) (node (lf 30238650343447) (lf 140200551866551) (lf 68726792429613) (lf 15436144742)) (node (lf 123705863954589) (lf 14832738501) (lf 7986667575) (lf 139649520484396)) (node (lf 1351139265060642828) (lf 1777879) (lf 3326221) (lf 14362992726))) (node (node (lf 1155085) (lf 12416639145) (lf 7181492323) (lf 3506533)) (node (lf 1261025489527685128) (lf 869299194036617376) (lf 16040943847) (lf 116558433779736)) (node (lf 8265006124671490523280) (lf 15101206733) (lf 8523833403) (lf 105565330604086)) (node (lf 16040452267) (lf 14967087323) (lf 3326235) (lf 125358687682646))) (node (node (lf 1695903) (lf 16980074653) (lf 1099008066820260036) (lf 3219847)) (node (lf 10404369013426501148690) (lf 1026937276964839618) (lf 974947) (lf 123155772080156)) (node (lf 56628540153895) (lf 51133264076883) (lf 1139548161054703836) (lf 117660227125306)) (node (lf 97318390276241) (lf 68725718556749) (lf 3506485) (lf 97318390276241))) (node (node (lf 1812127763) (lf 69823350956063) (lf 197919140266084) (lf 1105972)) (node (lf 10671579287) (lf 1695949) (lf 2056371) (lf 125355600674856)) (node (lf 1333091880732508168) (lf 122610110881943) (lf 3227907) (lf 139650862661696)) (node (lf 3959840803) (lf 69825498701911) (lf 3195205) (lf 3959840803))))) (node (node (node (node (lf 1335431) (lf 837769598262853778) (lf 140202833862871) (lf 3342663)) (node (lf 1728659) (lf 69823216705567) (lf 8255266859) (lf 12885426183)) (node (lf 1318945) (lf 1925327) (lf 2072821) (lf 100067101294636)) (node (lf 101716168335497) (lf 972895731106496662) (lf 3416479) (lf 15033172035))) (node (node (lf 1630343) (lf 105015777091735) (lf 123710025212065) (lf 3539287)) (node (lf 84023517546408279781031942) (lf 7084410014100092207262) (lf 16980484325) (lf 85772107743256)) (node (lf 123705863938201) (lf 15906480269) (lf 16376332472) (lf 1597492)) (node (lf 3288719403) (lf 1777877) (lf 3326223) (lf 16912449615))) (node (node (lf 9887797121271134814221) (lf 12416524441) (lf 15772475619) (lf 3539303)) (node (lf 12416393367) (lf 1614019) (lf 17114718383) (lf 138548666662936)) (node (lf 11476983971) (lf 15101206673) (lf 16980599003) (lf 117659958689846)) (node (lf 35737416622125) (lf 9224371956933029675162) (lf 3408169) (lf 126458870415456))) (node (node (lf 2214731785) (lf 105565599924380) (lf 108203214782563847118798886) (lf 3539325)) (node (lf 1279072873855819788) (lf 8486466157489704943750) (lf 1007667) (lf 94569274638376)) (node (lf 127005338443943) (lf 1531274456747122756) (lf 140203773386943) (lf 139650460008506)) (node (lf 12953460905) (lf 139103053766869) (lf 3522871) (lf 12953460905)))) (node (node (node (lf 106663500726406) (lf 20669964338) (lf 140202699612319) (lf 3260747)) (node (lf 14228324498) (lf 106115691405495) (lf 16040943843) (lf 14227767303)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 16980549845) (lf 13892943916)) (node (lf 32438747504683) (lf 48934106603545) (lf 3514795) (lf 16912449603))) (node (node (lf 22541666230281) (lf 828762948696850582) (lf 1013431976714698912) (lf 3244383)) (node (lf 118209782145171) (lf 1441187619047604256) (lf 16980484269) (lf 100065759117336)) (node (lf 106113677861009) (lf 778319) (lf 2056315) (lf 14362001460)) (node (lf 3154468903) (lf 15101272217) (lf 3375385) (lf 117661971955796))) (node (node (lf 1187975) (lf 11585104751532957909018) (lf 57731139264581) (lf 3482023)) (node (lf 12416393353) (lf 1613893) (lf 16040960177) (lf 10469408796)) (node (lf 11544101026) (lf 6107603027) (lf 17114816699) (lf 138550679928886)) (node (lf 35737416605713) (lf 68725718605909) (lf 3440941) (lf 138553766936676))) (node (node (lf 11879456905) (lf 35738356244527) (lf 127008828350631) (lf 10201653272)) (node (lf 2080595991) (lf 14564335813) (lf 13651140118577370775602) (lf 105564391079976)) (node (lf 6715398561535624495238) (lf 103367511432038939215151174) (lf 140203706269886) (lf 13893107776)) (node (lf 3691421747) (lf 123709890863261) (lf 3277119) (lf 3691421747)))) (node (node (node (lf 1170973287317045253) (lf 34638307581975) (lf 1843297) (lf 3424597)) (node (lf 17044108140563) (lf 140200686117047) (lf 59930565189677) (lf 15033171975)) (node (lf 53328528744465) (lf 14027432133) (lf 8523800631) (lf 125355869110316)) (node (lf 1053937981860438178) (lf 15101272279) (lf 3227913) (lf 14227767375))) (node (node (lf 11342585993) (lf 106115288719513) (lf 6913040483) (lf 3375461)) (node (lf 1253401) (lf 12953526449) (lf 139104127393965) (lf 13087473688)) (node (lf 7084274890716363292816) (lf 1827023) (lf 8389615675) (lf 16912449588)) (node (lf 12819243183) (lf 6241869851) (lf 3522841) (lf 138552693194836))) (node (node (lf 1302663) (lf 16980123835) (lf 1603338648727339076) (lf 3252619)) (node (lf 32437673631771) (lf 11953940561512599404548) (lf 15973613744) (lf 10469531676)) (node (lf 1368103) (lf 14430134419) (lf 8389501021) (lf 12482895930)) (node (lf 106114751783081) (lf 53332555767837) (lf 3391797) (lf 139654889193596))) (node (node (lf 14027202705) (lf 35738356211743) (lf 127008761233574) (lf 11543085063)) (node (lf 10805829783) (lf 118761216065672) (lf 2007219) (lf 116559507521576)) (node (lf 57727649128487) (lf 103367511432038939215052822) (lf 8389402689) (lf 125357211287616)) (node (lf 3959873587) (lf 139103053652125) (lf 3440961) (lf 3959873587)))) (node (node (node (lf 581639) (lf 11437512780695877238806) (lf 6510321753) (lf 3359063)) (node (lf 47830836387863) (lf 140200551866543) (lf 68726792233005) (lf 16912449543)) (node (lf 106113677910169) (lf 15906480325) (lf 13798732086115580952630) (lf 12214255668)) (node (lf 15906218155) (lf 14564384921) (lf 3162383) (lf 15033172047))) (node (node (lf 24740957921293) (lf 12416639129) (lf 6913024035) (lf 3539301)) (node (lf 1261056276323049494) (lf 565315) (lf 17114718443) (lf 117657945423896)) (node (lf 6644129827) (lf 1712333) (lf 8255266875) (lf 13087719478)) (node (lf 12819226791) (lf 16846135515) (lf 3440925) (lf 126458199326806))) (node (node (lf 1695919) (lf 12953428125) (lf 1892455) (lf 3375485)) (node (lf 120407194837147) (lf 1630279) (lf 974931) (lf 125354795368476)) (node (lf 56628540137507) (lf 12544200349672429731908) (lf 2089087) (lf 123157785346106)) (node (lf 11879686313) (lf 68725718556701) (lf 3522869) (lf 11879686313))) (node (node (lf 10109185075051814371347) (lf 34638576148527) (lf 1925227) (lf 12214255623)) (node (lf 14966579355) (lf 1679555) (lf 1859795) (lf 126455112319016)) (node (lf 1333122667527872550) (lf 119311441649815) (lf 3252619) (lf 14227767363)) (node (lf 12550856883) (lf 53332690001951) (lf 3227973) (lf 12550856883))))) (node (node (node (node (lf 1335443) (lf 20669964338) (lf 123710025162911) (lf 3162443)) (node (lf 10403111059) (lf 69823216672815) (lf 109412288176133265261609002) (lf 12886007872)) (node (lf 18144022470681) (lf 1794243) (lf 2007269) (lf 102266124582956)) (node (lf 12416524425) (lf 999917328870719638) (lf 3449251) (lf 15033983072))) (node (node (lf 1122313) (lf 101717107859607) (lf 123710025179297) (lf 3277149)) (node (lf 100615985504407) (lf 1581121) (lf 15906676941) (lf 92369177608216)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 16376332472) (lf 647220)) (node (lf 3288719399) (lf 14564368537) (lf 3490067) (lf 16913129596))) (node (node (lf 95118293082253) (lf 864792845495894168) (lf 15504007331) (lf 3178857)) (node (lf 101715631349911) (lf 1630403) (lf 140203773452463) (lf 139648178307096)) (node (lf 12013854883) (lf 1712273) (lf 16980598971) (lf 123157516910646)) (node (lf 35737416622121) (lf 1810525) (lf 3457321) (lf 138553498501216))) (node (node (lf 3288473609) (lf 138551351410844) (lf 108203214755541699262988326) (lf 3359103)) (node (lf 10805813403) (lf 14564253893) (lf 811091) (lf 11274715176)) (node (lf 127005875314855) (lf 121510599237829) (lf 140204511707358) (lf 12885450816)) (node (lf 11879653521) (lf 139103053766813) (lf 3359035) (lf 11879653521)))) (node (node (node (lf 872488965) (lf 20669964338) (lf 140202699579551) (lf 3342667)) (node (lf 14228357266) (lf 140200686117051) (lf 16040943787) (lf 14228185172)) (node (lf 53328528777241) (lf 1679437) (lf 16443547861) (lf 116559775957036)) (node (lf 32438613270563) (lf 53332287348761) (lf 3547567) (lf 16913031292))) (node (node (lf 9739988966106397196292) (lf 855785096552431766) (lf 1013431976446263456) (lf 3408225)) (node (lf 118209782210711) (lf 12953575609) (lf 15906480301) (lf 102264782405656)) (node (lf 123705863905425) (lf 909391) (lf 8523849851) (lf 15033172020)) (node (lf 4228243499) (lf 1777817) (lf 3408153) (lf 123159530176596))) (node (node (lf 1302673) (lf 9224227823600260169882) (lf 59930162520133) (lf 3359091)) (node (lf 14564139161) (lf 55531042086981) (lf 15973843152) (lf 100066027552796)) (node (lf 15302197410) (lf 5704933395) (lf 2072701) (lf 139650191573046)) (node (lf 35737416572945) (lf 51133398294557) (lf 3457325) (lf 139653278580836))) (node (node (lf 14026940553) (lf 35738356244511) (lf 131407143297191) (lf 10469212167)) (node (lf 6375596059) (lf 118761216065732) (lf 2056437) (lf 13087604776)) (node (lf 8486285992611741450374) (lf 103366625961301253300994070) (lf 8523849825) (lf 116561118134336)) (node (lf 3959857203) (lf 139103322218653) (lf 3350935) (lf 3959857203)))) (node (node (node (lf 73735) (lf 11437260579116744491030) (lf 6510338141) (lf 3473749)) (node (lf 30238247673875) (lf 140200686117039) (lf 68726792478765) (lf 15033491552)) (node (lf 53330676293657) (lf 14832771277) (lf 7986798679) (lf 126455380754476)) (node (lf 1417261) (lf 15101272279) (lf 3178765) (lf 14228774996))) (node (node (lf 11342651529) (lf 12953526455) (lf 7181475939) (lf 3391845)) (node (lf 18143619768329) (lf 12953526433) (lf 9298226494919463764140) (lf 10201194520)) (node (lf 8264866511433774596240) (lf 1958095) (lf 8523833451) (lf 17046683700)) (node (lf 16040468655) (lf 6376087579) (lf 3195163) (lf 139652204838996))) (node (node (lf 1433735) (lf 12550774941) (lf 1603340847750594628) (lf 3449251)) (node (lf 32437539397651) (lf 14295867589) (lf 15839396016) (lf 116558702215196)) (node (lf 30239321546787) (lf 8043744303020015894674) (lf 1711436586065690716) (lf 13893058618)) (node (lf 11879702697) (lf 68725987057741) (lf 3424565) (lf 11879702697))) (node (node (lf 7674638256168252833928) (lf 69823350956087) (lf 130857387475110) (lf 11543830572)) (node (lf 12819112095) (lf 118761216049288) (lf 2056419) (lf 117659019165736)) (node (lf 57727112241161) (lf 103367511432038389123694614) (lf 3187075) (lf 126456722931776)) (node (lf 3691405347) (lf 9298154428528259072156) (lf 3547567) (lf 3691405347)))) (node (node (node (lf 1122439) (lf 11437512784544503480342) (lf 6510321697) (lf 3408215)) (node (lf 47832447000599) (lf 140200551866527) (lf 15906726117) (lf 16912539772)) (node (lf 123705863954585) (lf 13758931085) (lf 16443449529) (lf 12482723892)) (node (lf 1450157) (lf 14564384921) (lf 3211535) (lf 15034081376))) (node (node (lf 24740957888517) (lf 106115288604825) (lf 7181459491) (lf 3359079)) (node (lf 1261056275853262856) (lf 581699) (lf 16040943791) (lf 123155503644696)) (node (lf 10699552943005631823907) (lf 15101206733) (lf 8255135803) (lf 12214460470)) (node (lf 16040452263) (lf 14967070931) (lf 3490077) (lf 138552827412566))) (node (node (lf 927837191354318982) (lf 16980123821) (lf 57731273252903) (lf 3391869)) (node (lf 1286173) (lf 12027664488512300269574) (lf 974899) (lf 126454307012636)) (node (lf 56628540203047) (lf 1531274456747122770) (lf 8523833407) (lf 125356808634426)) (node (lf 12953460909) (lf 105181121531399715726917660) (lf 3359031) (lf 12953460909))) (node (node (lf 1237139) (lf 34638576148511) (lf 7315742763) (lf 12214919222)) (node (lf 12819095703) (lf 1794253) (lf 1859763) (lf 138549740404776)) (node (lf 1333122667058085896) (lf 122609976533143) (lf 3285391) (lf 14228676692)) (node (lf 12282388643) (lf 105785658228184424664121374) (lf 3342661) (lf 12282388643))))))
set_option maxRecDepth 524288 in
private def p1723994 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa46149829100bd23e616682ee91ef094c36748f5858a0b1c17748f385420a8c02f48f18156034a1fbc30107ed23be19b833109a923b616e837386960dca0b2c165098e11ca475c4df09ba1632474c395085d239e22088d491cb0a6c2b548e3859a0bda470c48f0329237e278816511bb130c239489989e2226246dc4f111b3130423945fd8caa17f246bc2dd06e5165632a859491ab130423848d389f608842b4484b8466212a468c557119f124c26b48cd8fa614643a748cb8f82146c3a748c9872e0e0a463c80d06bd183e30782f891830d2c3fc48bb8722081a453c5070a4121de12385288baf10d423c88ab0bae114a40bc8170415210e0f6821c8ff30f4c1af47eb84d607d415687f90b61195e1d485288c27026c04b857c8bab1754309820d09d60d7a2e3c8430b8d18562ab861506bd16d61cb852482c3058441145b1813e146c10d459f8cae16c22c7c58f0b6913e62cf804a85af150401d87b70f261eac43b82d70a821e4c3d5803b0f6e13bc2a187eb09f20e941b44207840e205c061458b8b16171a40ac15505ba11d2305c60b05f1186640a86128baf18dc2e2458d90da0d7a2c2c0ab0709106620c80bc8077156401d4547804e0602237c391022e02f201dc54100761dec27785470eca1e4c3d588770e6e175c37182630e3614840f7820b0bb6163430c85d50b0a17cc2d783a90f9213bc29183890f561a8c3c984fb075e0e6c36387c1022e0d2c05e80c306c2024c04f8027059a1d3c11d870103920ab41348231067a133c453846f05e1175e2a085470eca1cdc0f7820b0bb6163430c85d70f9218be1d484ef0a41175e27783d50a420e241cd88bb06bd00ee2a084ef0a8e1d943c987ab10ee1cdc0f7820b0bb618cc30c88c10d8e00ec1e383eb0f920e441af834b0b7b1f042c3c39b0a4100ee2a085470eca1e4c3d588770e6e098437181ef0416176c319861911821b1c2eb85870b7a17542c2862f0b5e13e446282b7118e1f241ea8391021e0d941af80e5017a0b341a5803b01260c9c3e0833907360e0c1fc8420918f0ea419d48c589de148a461c3a90f91230627788bf8486210245ec39f0a4922ee1a587c0917308f41d68524916f21b41b0460d82c208a22bfc2f90afe183245ac15904fa08622d9c6330b6518e62eb85d90b0e162c33186390aae1384229464f823e193a459c0ab045922c62208836915f14640ad8218915b006400d821c915711e40ad817c9153141c29148a785ee0bc41cd82e48c3b19a430e45ed80960a2c2d1864b0bd9229620285669147142c252855a914312f444fc4a1099d22760eb805e818f031c217489b893e110c22d489982ce11d244bc4f70ad122561a384d490b7150442d41d983d2076402f4893868e017a448c071036e017a303c4e306bd15de2bb860705f104ee171885309fa11d209cc139009e04ea447c34b06e1223610584eb06c1222e29d824a911313140eb84d48c2b198c32b8614910f1454140821a910b0d341e683628c13182417c45bf8b1a16fa441c29d053e017a440c1ef10d921fe252877490fb10142b5487b853608aa43cc24510dd0cee19d843090ef150c2a2830c87570d0c1d5843085330a5c14c805e851b0a3411548758a0a1482439c38907360d841a586bc90e318642c685db042121be1d7852890db2034107486b8c72162c434c5d90421219e220845a90cb20c41084863885210c407c813490c30a8c115485f863a0c6c2ad47f183da1fc242ec5410ab52166252885890b713042b448598a82142c2ad4857800e054242ac54d049d214e171838490030e94400413182620eb40694845908a18e2428c2950ad1213e16282c705e521363fa84548a571414295484b82c60a441174849836a03dc02f484783de1fc2422c20f1087162c2ec4841875e14aa2e7c64d0b9d18de3308636907f06240a08150862b0bd4179831505b520f61a5836090770d0c26b483987ba155a41bc2e308e916a62d485b78cb616da2e5c6610b9517362eb86570b9920d60ee81e50e1120ce2f982ac903f207c15648318ba217ca3bfc77f001920be1a182f4905b1a3c3cb805e8ea71d4c341800c905707940c4482983ca1352413c0bd0bbf177c33485ac904b012c17c859f0cb61822411c229045a03fc05946318c6618c21a8c351070916461b8861d0b2216b405e45e58b1e1792333c6690ccd208607d80870161207e3f885f2903b082c2eec58f0bb9206e10e845f06e52066265842c902f175440ac6610b5d203640385da8c9f04bc02f45a583da20322c9c64f09d900c602580310b3a19642c945838096160c2d24047808e01da409c1210266017a408c4930aad203628c880c901f07b4406c15b0432202e2ef85910ba60822404c1ef0aae082c3ef8662900f163430c4805804e01da32fc6610cbd200e11e83a71003142429247ff869210b23fec519086a056c22984650ff718d431fc6690c7d1fe62f887f78cd2177a2bec001009615e432d859e8af700042be857a8feb17643f9c64d0c711fc62c285d504111fbe0f782088fdb07b410547eb87ca0fc418647e9852a0a6c13247e78cc2184a3f2c04f00a20a923f1c00105f21f862bd86550c150fde18583f68fbf161c2eb47dd8692079c26a47db8692017a2e8c6610ba9074602581d10b3a19642e847d98252046c02f47d782ce0622184c3090019) (ReplayFast.packedGroup 6 0x262e04e80990af915e60fb81f90af1204e2628405102610ba4c4c86d12e525ee47384c112f524b6220892d11cd261e11b894509ea08aa4c2c49b08a5260e23a8471130306fc0b6497f872e14824bec3610c3202fa4bdc3790ad925e61a183a9086111fe125824d08fe03642dd860e92ef16842f149758e260d5612e86da815b02b41aa8852907b0e3441e4107871a23f206ac0d5020e038a4b9c3910ff125a63ce896892e30b8c3dc48b583ea22d213fc1f5013609fa4b7c4bd0a92159a2bdc60b087215ea0b4c44702d211ca4b6c1f5115d25ae3508791104925a634a87851049042e085809b0181259e14a822a92cb22b433e49639282256c412432789c614f429f83110c1d0126024832684ff09fc10d47978f4e002c00486508cb71e5c32d4793894a1e8c255800b0f252586252873092bf129438a4673805a044c061457f862215fa2bbc2c90596140a0fdc60f0aee00042fc81fb0ce60b524aec5c906230d7c18883608aff15fc31383de92b70b0415e836092b31b34131870287670d341d9835e92af012c27c85f90af20d3c1af836106220b524aac36105a615e24a9c6f3001600242fb4589832616224a8c0070165253e1d488a6929b0d341e4835e911b0b6422d463b859e20920e5c45302fa10cc0aa847280fb09a425c85688083115431e863b0bba201c446403f842217642e785db0396066c0cc8041007e01f24a5c19b0332010c0c885770b2d250e3e289430f79035e2e88210812b0554049823080fb07bc0c7818d0322182c307857b0b060d3c06b809500f9252638489478e0a251611b85228f131db43c44943869624ba4a0c019002e02fa189c36100260c4c021493f8b3a176213dc27904f6160249ec43508f2114a49dc20103fe18ca3c5c7290f1524e604980be926f01fc0594935822e043436d46498e82002c004864892671f9c497493186960e4423783710b5b18742d6492f87220f541af492d85ce116a495c14102d924a61e483d10c1d249e1cd8528924b16042f482e091eb14640ad847911e9248e1068419813e0d2c1c885d30bb618742d98807083123d621a846685e70e6c171852105e613c4013847502aa05fa443c2e30736148427884f308ea0e140aa8093042d106632c841906bd21561cd88a6822b00b408a80c2901712e43fe41cb839600f40cd47e18e1a12ac2f747938012180a3c7c2610d991e2e00580090c651e2600580090c851e1e27b85668bdf002400585ee89fb13f41c04783850214540fa88870efe08623a9c00b00121d4a32dc00b0cb51dfe0ac877e8e4b16c432c826907f215aa13ec27d0e491dfe0ab86128ed3141439a473d8a2a0862392c1f502b2063410c84d904951c2e3c2879d0d2a15f2377c34908611ad61a484d68d3307b440586688d1f17442f0468b83fa0a6c42a468980660d1c03b467783e207cc2bd46738872164a334c1ed043519860f682188cb7002432946598a361f8232ac505117d003634b800c8ca31a7c328464d8cda1932324c67f0c91190e34386428c6719ec31946538d1e1dfa311c6930c45182634d86088c071a6430145fb8d4617ea2fbc6730bed17be33b85ee861b1a2c18642c7804a0b1a172c33305c90b8619582e085bf0cac16f42e1857e0b8216fc2bf05bd0c36344830c8017002c186400980120c32006c787001919463c7800c8c9b1ad400646498e7a0032321c769001918ce392800c8c471e0c00646098f160032301c789001917ee3c9800c8bef1bbc00645ef8e160032183c30700190b1e163800c85930b2400642fd85fa0032162c2c500190b2e165800c800317bc00045bb8bde16ea2cdc5ef0b3517a632a86028b93196c30445798cb615e22e1c65b0bf5166632d85988a3b196428e404b8cb2012a2e0c5f70b91169e33085e880fb18cc03e45a18c66188a2c4c64d0b11005632680148b3b193432144878cd2121a09fc669027d1476329851c89db194427644878c92121a09fc5c1027d16262e1813e80fb169c03e404b8b3a012a2c0c5a1009500562c4801480031604000487391de23d2309c0190c25213e1d78872862b213c18a47fd88f21ff2018c01700611f861c687e082770e6c09d488783ea221a098c24302610b5615e82d487ff0cb41ff402f802e00ba170c01d05c10b7e00e82de814b006405248c584822312448c337112100e600f80388167008405940b1804202c20b7c02302dd05b6011816c86af0b241ab444985961122209c3350825104619a841085cb0b1c17244c9866e1322470c1bb11c120860108820924310d4232491f852a0aea48ec2e308e11f861a5809f06e10be600087e105f1168e2d1804a85f30f3417c45798af2000217cc3db05f1179e33485e6909301c4424491b880a0d0c1ca84288b2719a42c9491983c2074c02f49178fde1d42023c033008d24560e0805e922713ec2b543bd877a0eec2b5488191020d7a488c4bd0ad1243e18b832109a5243626084d092170cd4198842e8c97082c3f781ed0e71168e32585a2912f130444b88d491ff07b44574047868e011a47ac8f511fd0b6e16282da9213130426a4907897a128c2694425884a04cc4098299098a15b2482c1ed0b19171e10685c702f9240e33188108bab19842ea48c7918e0842480c163045123fe26a84d70642122418648fd86960d7a47dc09306e10a4e18d831705dd)) (q (ReplayFast.packedGroup 6 0x17c14c82bb01f215aa4f5c4890991273e4e789d70f5e0e3c3d649d787220e343dc49cf8d761afc1c586bc9373142439549818b4616e441280d90a7a093207dc0fb01651f96201865f8a9615aa2bdc3dd020d0df6012822d06fa0bac4118189000e076c0a844c787aa23f21ccc5d10cbe08242728556858f0f1c2c6423f9132149a102c30d0012002c16482c70c4610141c38381073202c20f1c00b00120c34102857683ab10dc2bd40a7847e078c0ea829100be029c11741ab898e0a5c2b440e181c203941da80da834f06ac0d384648eb712b413246eb8882142c22d4119824e0462222c4bb088a11ca08cc11900bd1a0e22088b113022472340c9091126178e2608567020615a22e0c4e10aad01f62f186eb0d021d8c34189fd0d061a043b1807d0ae21d4203ec71f0bc61bac0f289d7004e178c375818902aa273c39c81ed0d06145403e86810ec614a43f685d30fee087404f875b072e1702341c7650e3e1a0c3a889b90fca1d624dcc9cf0e7207b434187510bc61bac120807d0416174c3fb861d0a52148c277872513711f962f186eb04822002341c6810ec615d43ae8a05054e275c2f1807d139e1ce43aa868312fe1d6c28d809f071a0d2c38f81ed0d32082c008827304ea176c2d980bd022600c2341c07d139e1ce43ab868309de13cc38f81ed0416174c3fb861d0e4a1d6c1cb84050fca21f24ebc9cf0d021d8c3ab868314061d444f589d70eb60e5c2b88765080a25fc27784f30ad61f962b383830fca03fc48a4a0594021d624f5c6810ec6280c4f587509407178c375807d139e1ce412085230a52142438f8759124626e24ebc9d700fa273c39c871f12470e344914a018a120e8c29049ff813e1a624fec57104821d424fdc2410a4526ee1208528902b18ac1ff45e38e3e178c40a89b50eb115f60ac81570af9248e04f89b6902b178c491807d139e1ce420c89a50eb9178e4e7873900fa248c04f851b1376178c3b084f10a121d6438f838d0fda174c3fb861d043a20541b949238bc61d8403e89cf02e202d43ad892309e213cc1cd89df85c6214c4c18381000e1d7e08080b08bc701f44e787390d021d8c28c815b0ebe0e241d483a507361d743ac875b0e3e027c0f688c10bc608723afc75f08f2277a3afc75f0e3d207640e86448ebf273c39c81ed02b6146422e807d02e202d434087630d061d7c3ad82e5013e274c10e875d0bc20e3c3f388c113ad1d7e4e7873903da056c28c858710aa13cc3af84350fda174c3fb863f043a119c04982dd070926ee4e789bb0e7127e63f3897293ef16bc4f9c7e7020d27be1d4887693a70ea41a182f5007201ac0368979085e27361dd88729383130444b88d508ee111c0de816c8af315e410e407d8d021d8c4f98751139a273c39c86af075e01f428d85190eb61d84171880f93a6235203ec6af075e277c4f786eb139e1ce44f986af075e14a4290871f09e213bc3f689c10ba61d8431f815b08f210d4407807d08c927d6121852893e71abc4f8c24310dd27be43c86ae90db07b443645c18ade1d720bec5c102f9273e38f89cf13ad27b608689da93d715d43ae491381ea03e448949e98a0e279e11d852293cb08ec44c852293c70a544f0c56b06f608aa4e7c9cf07121a043b1839b07521d6c3ae834b0ade15d446087650ea2184414a8945130e1874277809310a215ac26083f90ec2145c1b849cf8d021d8c2948237047a1d44357852109de13cc10885db100e273c083875b0aea15c43ae8765080a21f41128382939f1a043b183d3139e1d724efc8a70ebd27761e3835e93b7030c06bc0d70b5d27661cd85269227244c11549cf878e0ea41a18979139e1b441ee89d78eb2274628489b4939f1d5c341812b0fb21d444e784d5109227424eac47313a713c429049d18ae21d9429084ef0ad1273e26289cd8ae21d92413c8270cd1272618d82da8b2f0e6c17240438096165c02149c586960db24e1c20103fe0b1a4ddc1ed0e3d1a0628285230a0a1a04491c5870eb51a06340823b0e721c7c0f689230ea226a43ae89bf0d5e045c1c789ba8e0f176c2d980bc8d03248c3a889a90eba26fc35781170a0a1a043aa86eb1386084c38f89c505ae161c290875b07120e943ac89c90ab6124c2568707042207242ed85d90fbe16cc2e785f508de19cc0cc82ad139702740d785ec93930f1c4e3c871020d06de26b84cf036e13224e2c9230ea226a42b9875c9387248c4df8246938313042b4856708e6040c4cd82a4937f14144dec3af0a41213642687ec9377027c40bc817017926e61cd875a936f02fc3f885ae936b0e9429049b386960d7c4d8c9b106d9248e38f8505128a1ce40f689a90eba19543578875074a0e6c3ac89230eb526c63f3861e883310643f645a18b42176a4d7c2110d1e08722f1c8070bc5175e0e485d6935b04341af86190179203e12286eb101e1c7a4d5c5930ba526a628289a4934f0d8c2738454934b0ea429049a38a82140a4d0c10f0179267e16b88a281a70e444cf408f81a6048c047499f83da267643687f89177045c45d499b837a06fc2b44999840e004600888b692ef16c44bb8658932b14544ca489d83ce22724cbc2370a49265613b8698932707b413b821a932324fc232428d83fa0a32020c04109d2139c45b498f86860bda0a3c14702d91f6e215843108121f6a4c6c02b0185) (q (ReplayFast.packedGroup 6 0x12dc51d876d00ba016c19a833713fa27a415285710ada1eaa35cc5590e520cc419b88290eda141448889e710f2161c3a086b90f3628c60f687ed04ee28c251fc5cd033128f60e4819893fb27f43b64a3b83ca23ba4fec5710f5615344fe4995878e10a24c9c93d0feb1fd43f74845908a24f2488c337066a159c3d5421f81e202f210bc21f09be085a459c5130e59224e11e88b290d31cec428c1ed0b6120de37c856f0dfd0536254814c8e7b0a0439e480989aa0c6426845df87a6119a2d5c6570486274a2a3c5491221119e24d84638a6a202222ac5a30b5602921bfc8750f690ce612b86d685d708ec175416d88ee11c427b844710a206ac0b641a3894e127c3cb40c184d209ac2b5854d00f902be06085df043d02a60d185210a5213c43b485070f9a02a4057823b044e1bfc41b87d110d202c623c84350b161fcc49e845509260b3426b82f70386151a057c0a90a42141c3e6876909e613c429481a30e9a0ce412182410dfe1fb42ec87f301620404057838081631bfc34f87a70162076400384d7092624f43e882e313050ce629085090f6a14a43b484ef03460ce4062887686731de43a68093048a1b1410885d30bb61fdc2d9889308de1f543e3887d114a09a426086990a321f42054c5210a121ed4294876909de068c049869f0f4e02a4122824104761b143bc874d0422174c2ed87f70b66224c23787d50f8e101423340a98a4214243da85290ed2068c04980a9047a08dc362877904220d0c2ed87c70b6611ba054c6ff0a42141c3e6876901521c64294850909de068c049869f0f4e1d3419c82430ef207243f685d30bb21fdc2c588ab0fa2224c3ea880f06fe119a19cc74d0dfe1f341a38039062a02be16e82e3103a1f42054c1a30d3e1e9c19c81dd03be246405780a910ed0ce629085090f6a141c3e6876909e613bc29481a30d3e1e9c19c838108ce118a40ec4791039118e16e809308c61bfc1a182e30f8e1f4451e84790d8a20743a682370ef2035c23748938a2a264a233c56b0ace03fc26288928673148428485070ed2068c1bf8339081628ec51c834109a212f43cb433982021a7c3d388930a52118c3ea809300a2119c3628243047a0ce2233c0b500720c52231c7d50126090411d83398ef226543a641a3914e27443e687b50a4214a4279876907060e1442982dd0fa228f4362846308f21bfc51f833906860d1c19e87c703461c640ee846714771a7c3d3840f0816017c51c847d898a13420d1c2410ef2045c1c8823b0e9a07b41fc869f0f4a1a743d3878d041a28ec45d85db0bb21f542d988070c62173c207840b08de2534210889d00be1e5c04d83d10346131423e84d1104a124c0e68063033528fe294852109e6214c3e888a70f9a118c23c86ff07061a7c3d38a41113a101c2078a3e948327443da88a70f9a14843b4852909e60e1416e88530fa228f4362846308f21bfc11d874d03da0e0c5208719041a1f7c2fa85d90fe6176c2d985d30c7e09043bc8519086a1e943c684d709aa124c24484b70972115c190831d08d20b4c17b815d02be009c45d87c7080a25e43ea810504ee02ec15681cd0c2529060ee84d7147210042058a3f8f8e119e51d87d488c714843b489d10f6a229c3e6852909e60e1416e88530fa228f43628435147e090411d87790e9a14640f6820d0ba6176c2ec87df0c7e16cc3f985f508ce118c22984b90926133c268834303861f1c2378117042a0ab251fc5210ed227443da88a70f9a14a4279838505ba214c3e88a3d0d8a10d41c184ef09ea1a7c3d386ff103a1d3411b87790422176c2ec8a3f0b661fcc28884550faa0b3420784050f8e0e4408b80c3004e0bdc1a3805f11e6266c1184a3f886a174c2ec863f0fe6119c231893d02aa12e42498231099e13440da8103068e24640f5481d886a207251ec435048a08f437f874d08f2207628c81ed02b620742334a3b848215cc3bc4a39895e128c3cb4a3787aa0d2c1c5858c946b0eb412285289413141c4a249a385ae14341f2855a931708cc5044813866e204a3a9c54d0a92152c3a9496b8046009423b41fb857a07ea4abc95b12ad03e64fe80f88afb006c2be490b8032262a3edc90b0fb5257e3d4896a82c300140b049138546244a460c391118108fe11d823e911b14144d147e1894e22323abc4ad0fc11bae25286ea8e1b12b44af45ef8e1a17ba3a9c7570ea5165e012859685cb0094172497d828a05ba47cc5b10bca13b2037c44b016a0c54013803912fa01bc47c49ad87ba26b24d7c1ed135d1fc63f885e094670824518c68f0b6128be13586989343027c1c789a08bf71eac00580090bf528b628287d49047287c41142cb888e0b2a0b0c00702c128ae11680ff045127ae26b89eb09a91fee3fd84629453153414d8568944f0d2c1ee8614944b040449b4a2383aa164a430c05f11e621840808a1c9443040c2084a1f8042008c116460d810e1a2a0b1c163054208a20b0c1ff02c1121e0ff860c8327064c2434a1d8a4613bc2b540fb84b61b32043c08701f5286e12986da9433059c1be42eb8a52059c4f282eb0311285e50984d6942b0ea44dd4a13863a0b6a100c1ff04021942508c493141f0d1c26b4a0d8fde07bc4d54a0b80fa14d42ab4a09852a08a415d81630231281e14b8a05898a15a247dc3f911f5280e282852293fb0cdc19a856681f3) (ReplayFast.packedGroup 6 0x124c0e184530b1221fc1fc836f012602dc0bd8155088a08c415184110e820bfc25b487f8ace15b427b87e9844611ca2c4c79d0ce6136c26f8207017a0ab40bb809d04d215a42a6807d04da25a42c4890a8de714841d484dd09be17e429083890b1a0f1c10585d90bb616cc339880706c20c444ad85cf00260cc437987c30f8e1e74169854110ba0e6c42d84ad0982178c2b3849305361c4c3f4841100fa072406f83b112951bce26f820b0bb616cc1c4867309ba201c188895b0fbe17d42ec85cf022e24bc4a689990fb20ba4379481f8a82159a379c4c1099e135424981c3055a09a442d85690f4a15342a5807d1472252c38c45f9846e14844da876f1316137c4da82090fbe17d411b876f0a420cc43da85410fb2216c01283a904d20a843d78117055a070c3404013802614841c484dd09be166c2c685f907a60c4a2fcc4df0b3613741c4858d078e01bc2c3899f0b51166e4da85870a3b1ecc28b87ac8667161c44e431387360ea443040138a420e244da84dd09be004c37a820b0bb6201c1b082cd0dd60ea437f87f90df1004e22082370a420e2426e84df122a082c2ed880706c20b3422d80130ff20c4c1d487728627137c10583890bb6201c26e87f90426124c225838907521e7437984a90e26072440f4013888213741c484df0416176c4038361059a116c22582370426004c43f87788027110426e838909be082c2ed880706c20b3422d84df0416176c2d983890ce6124c26e880706220d842ec85cf0b1a1174225806f07520ccc0e4819b00260b542fc85ff0a3a166c40f831307aa1e7240fc4df0416176c2d9867309ba201c188836112b625042ec85cf0b1a01bc0cc819b00260b542ff859b062604341e7881f017a00fc4e549158a4226d448a82370ede262e1d489378aea1eba48cc7d90982070c17484d4922b26d43da8331094a24b2488c7d10a321d32479c7430a321eca477c4db1092114c249885d0b51227644b823711331d7c41b48978ee2145c3bb44438ee608dc3a3414386ce116c0a184ff0886002418685769107101443e822511911bf637e85170ded21863e285170f7121263dd85170f951d7e28c875e906f1d2c28d87bc8fb3225c260822308ed16a62d487be8ebf145c3a245bd8f72146c3a345a98a2e1f421c0c75f07010cc603787d900de0cc43ea88370e9e08dc2ba877a866301bc2de806f05ae16a438d87a90f22137426f87010412176c2ec85b3100e173c4e887b707221634188894d125e04541e386e30ab6098412d84930ef601f40e481170662252a2dec23b0e9e146c2de45a980de16a411b874f04be20de037851b0f8225fc03787d50a361f0426e87c901a61edc1c98520814f029c3ea45a980de1dec2d487d5105315d43ecc9a50f91029e2ba87c880a7014c053420580a608120f1c05303c51eae02988608f4f014c4c5468180a61a0208cc05302311e8e029889c8013014c004400b80a6002a148c05305211e7e02988488f37014c479476d80a6220a14cc0530531109602984248e83014c48c41d980a60762327c0530c9d017e029805e8e7b014c3ec472981e217b22d4c06f04c61b8c29084df0416176c403806f09ba27441d487b7125e1f221bec73b0a321dda19bc6cf0a361b62165c74d0a361efa0b0c261011501be28a82cb02c21d34282806e82c3145416581610a261d141cb833680df148c28a82cb02c2144c3a283970e8e01bc37482410ae61cea165c1610a26144416587bd072e1f142b787d10a0a1444165806f13ce1bf2165c1610752014c0b080b5059608ec0b385a909e213d4283889908e6287c1148a2b06fa24522d4c9e705970b2c0378836859714144f3850500de1be44a285730dd9058603785130a2a05843a286e9059626ec39d85a90ae21d322d4c50512fd0b2e28a81610e8e21d411fc56f0e990586288806f02c2076c37e4161847e02d428a851300de02b40b0423f83b601bc11f8505106d08fe18286f910ea251437f85750dd9076e11d852882c3014c37b82cb047608fc0b384f109ea141c0b0802508e608a451581c100be00d40a881db03110b2e37b83050e8901be4e8806e844f09843e8406f844e144c288806f0eee1dc43b7839b10ea1de40b880b509ba137c10685db0b2a201c4b9877280df144c28a851100de1ef43a58237124d01be28a8513059613742d4806e851b024c14645a9846e144c2d485288e1b0f4c47545a989ba137c1cd86570f7e1eb44c487b880df05c405a87450e86161c1cd82e30b2a215427988530e8e1d24049839100dd0cde2b78746859714142c389450e89029603d80d90b520292113c571066d04ee283897e815b0e5c056813b12fe14a4279822710a504ee171813b08ea008416546f38f721ae642a87c28b2b0b8c4e943378ae6144c19b83358f7e0cd4054452793521f1219bc5130ae621d41cd83a90f710cd63e383970f7d0cce38684a90e310cc626f802b040d0c1611d852686070b3417840018002181217dc25b00f9068e49b822a80a70cdc1988053099d00be01785950b0106860e488aa80bb19dc2c0405b83ea1cf2029c05b02e20ccc181830503421e8c3c984a90346141c02987ab0ae21db42b785ab0f3d014e02e805306620cd419b856d0a46135415981ea8343016c0d0844b02e2054a02dc6f300b60774477405b8de60c1417d86b90f4e)))) (q (q (ReplayFast.packedGroup 6 0x148c11e86bf02d315d4362414d898205a428388a7029a24b226ec03300bd0b9e00984dd09be14142a085230a4208f41c486b70d661afc35e84c110b61f642f1896b0ace0a6c15082e905ce017c208807d0d020e9410086eb00c20ec40e181e10d76124c36086a9146e08242ed85d9100e173c427831105a6252a053c0a7002602b4289839f119a230c44e88ef09e614a4171834310a6032417a48ef918622744bf8512919b233428885150e95230e3bd85150e75227644e87c91186234628288f29197098c38d48c3802602b4289839f0a41227628a85730e8d144e46585150a261d12056c6c70a2a1ab2053c0a7015a195a448c6c70a261af2056c0a7002608f436384fd0a2602b435e40a79186224444e88d3014e23420bcc8d302f1029e46988ef014d23ce2ba87d491df144c2b887be91d713d429248d3873e14a2468c77b0a261dc2461c505112214941d7889c9123004c11e8890913b004c448c6c70d62220e2b986be811f001c019808e82f305e428885130f7913f636385110d850e56202839505c613f423a40a5849a03b405244ff89fe059c4e1847490f715d43a34849853607f411848378012002c311481387ba16323edc009001600322d4c3c708c5147612e87168a1f002400586088963143c1f884b110b90dee171816d898205b2189c1e9068e21ca175c1fd10f5080626084ce80df1534037418384021d32037c1fd0a05004e175801304822854294839b0b51004e0c180130a121414037838907360dec189406f85d601bc00984f309de147441b87db10fa101414c8567068a204a41bc2eb03060b942d5451d85d6060c28e861709b5147628e82eb0306004c28484dd09be26244798617846e14a22d4c1830026142428280b510c2273c1bd406f85d601bc0c187d30a321d3c11b892702f1162627784f513c10bae1758183002613cc27784d909be16241cd87db0b52185c294823b06fa15d410587df0cc6136c1a188a510fa1014214842f078e03dc44888d08c2f16241cd82eb0306004c28281db122116a6175818300de1f4c28c81db0e9d162617581830026141444b88990b5208ec2ba865710c10bae2c4839b0b120bac28e81830026142428384f309de02d426e88770a52084c44187db0f560d1c41b86ed0ede1dd43bb84430162185c4b948378a3a060c009850709be15d43e186f90f8a082c05885d88fb7008401283848f571e6c2b58569081e1c36262805e8b1314740c180b505ca225c4e9857510c114760c180130a0a16a4199c39b01510bae0c180130a0e141403784df0faa1f4c0bc87010f9e1dec2ba820b07361f242ec81ab868602c20c1c183073614a400984f10a0e14240c181ab0a3e06161718475030a0c52165c4ef09ea278a0d5c1ab124e060a0d5c183002613cc27880b50a3e06ac11b89de8357004c28f81830a0a13bc03780b5048e1c343ea877b0aea02b43e4418380261424283850509ea13c403780b50356060c29483890b120bac0b282cb0ebe147419988ea85d7232c0b382eb056208a22c4c1830026141c28284ef09e21bcc2c4475f8a52287c3af42cb8a521a7c165875f8f5628644f24589830614a4009850500de1f543bd85751185060e0d5801309de13c4037823b1196059426088db12d6060c34041ab8026141c28284ef09e206ac2c486f3898223542f185290ace0ba41d484111212133c17f830b096e25ac3a0458980261424282806f09be1f543e087b7041a176c32b880711821f220d5c01309de16243af823703561bca3afc5890026147c27780b5048e1c3626085f88dfb1cf43ed46f39382178c01281d90d0117e64ea85bd844615a22c4c0130a3e1424282806f09ba137c3ea87c10f6e146c1c6874f041a08dc2ed877b100e15d447583610f920f1c1668979131e041401382068a3b1eb428d874286f7147438685a8866f0a542b5837b045608bc0ff899b02dd0cc62ba85a88027004c29141798fa6145c3e0401389ba137c009823b0b12082c2ed8807066225cc0bc4331802608ec0bc84df0b12082c2ed88070026090411d833109ba24bc2c385210ebe0b2c19b88370a82096c260885b0bc625ac3d182a5121206f417484768b3715d43da4589936a004c11d8588802714841c484dd09be166c10585db100e004c3fc85bc8027004c0bcc1790a4116f62cd84df0416176c40384dd016a004c123892f0b0e0b2c13083368b37004c4da85898e86146c2c387ac89b71f1428c874686670f4c0bcc39b075216f205bc4c112f611cc14b892a802702dc00985870df9004e05b8333016e148400985750625004e05b80130a420c4c26e859b0712137c10585db100e0d8416687df0bea17643f9858d078e0cc408b88bb004e165c1cd82f1109223bc23c81790fa20ab42a0885d04d2132c2b440b7846e148419884df016e1bb410587df0bea0ea437c81170aea1bfc3ec84c110b60ba413484d503860ab205bc013046e14841c4833109ba137c2fc820b0b1a176c2ec83c70b66201c2e7895b06c20c4405b876b0eea0b4c1cd83a90ee21dcc51b87f9129a0454369877910ba124c131825b0e1201f448c894a816f17e4290838909ba137c10585db100e0c441b0895b0fbe17d42ec87f30b1616cc2e9861d0b1a004c19884db0de6153c1e983cd0fb2130416e8025075225c446987c306d60b4c17484cf09aa) (ReplayFast.packedGroup 6 0x17d4330866902aa0564051844513aa12e4261864f12f210bc1dd83f90f2e21cc2b0830f07da070c29b8539104a1b8408882ac85270d0c1d4865705de034617a80d105b60a4c4bc43b989ce1192160c85f05b50a1626a84d709421322141c2e5105d09ee040824e81b70ee41a780da84f3044c27c420d87360bda03dc55d054e0d6403d40198032115209ec5750e6903b62bf8606815f006400b801b015d010e007804280f700ac2b9872e805704f43b984db029a04f43b986b10ede00ac376850513ce1cec20c8278805704f403d814d0ee61dbc35883910d0a1d9c3b580ed0da6096c3a8853b03de0a0c142820d0ba6176c2d98807022a25342c185050bfe09ec1e8841f017a030c01585870ee20d2c41e8099119503b61ea82c080f704f43b7814d0d621dcc1c887670ed608442e985db0bce199c2d98807129a0f7c20f83d5082e02f4369825b0ea214ec0f7888b049a158424080ed00f616ea1efc14d0d620b0610885db100e141413dc10704f3161c3b842718b6e13e209ec13d034b15cc238413d858214140a685730d7e09e41318259126a1d743f7853b04e207bc2e987df0bce17d444582ad0c52069435f87ef0bb616cc3c2879d039e161c4e787b9017a26341a5890b027a283213cc6bf0d2a1e143ce85050e260f7c36d8935118609dc13c874713ce1be4108855f0ba6176c2c385b3100e273c3dc898d017a19cc1a58107107a242c04c827b06220f3c0f885fd1197288c16a48c38a0a22f4314c6290df122f60e48865055903661a6834f01b10f7e06f825b0eba09c40f7853b0d7e08442e985e70a0a0934445818d0c521be41ef8587139d18a64f3874713fe161c3dc43df84221f7c2fa85db100e16cc34a879d0a0a153c0e48673055a04242c185870c521ee41a58107076b0c441da83de91630b3c1b2483187ea0f9c09642c18ae61eba0f9c1f311610af616082bd06c21df2401c1cf1061053645e87c9029a200a418c1c712bd200e479877a829b22f439b89d1117a200c3e488750ef605341228616829b1d3c0f687b7073e1f0451b86e3071220c4380874f03da1edc3e08a370dc6232c1a581ed039208243ef85f5029920c6135883081cf039c12745bb81b216ec49448b785a622da406c2d3041a20341b248bd917a26fc3e385710ee522f61d785730ade21d43bc48b384b21b2a423c8470bc122c61a7858c913b056c490489782b6016a448c7ed0e5521fe3f6872c8003000417048618432086c050857c909f14d4506416b82d62372401c3af10061f243bd823d0aea28b4292483184b61d92401c8030ee614ac23848038ae614ac26d475f84b61b62379c34705e90f0e1e183568d0710d423c89848c2f15d450187d4837306e44be45f98fc21f0a26ec01f09b9144e12b875c89fb0cac49244df803200741b9869089b715bc3bc44718ae21f1a1bec01311661cda165c5750fa102b6056856a82f30fc409641658386171a096c00b09b504763a385750e9902de1a38908815b103c02f405382ce014c0c44075825a047402f401380ea004c1d789f50027004c05b884f09be08dc05681650596148a0b2c013016e185c26f40ad815a05e427e40b782ca090c469851302ca090c23880b706fa148a289c65502cb11c40b285130a4614a427884ef0982029a289c241046e05942c384f109e6147c4ef4165802611c40b28237052a261c5128a1c816f11c400984411152229c5048243048202dc0b24471802617e42898397073e1afc36384710c0715bc36245f9802622441d78513802602b429444718026280c056c243046e02b2053c56706f211c2047c54b0816159a03ac08f002601d4053887909bf1ab428c86c289b7002432640a7814e023c03a84db0736229c2c389d10a5213c40c244db802605941228a030a4622a41bec4f109de1bca0b2c6ad0a361af20a0c5750151031e004800b0c0501d6053808f02ca01d41cf814106fa137c48885290a4213cc2ba84db080a0d0c06388c889bf023c053807502ca0e7c43a4141814e023c0b28075028222c426f41418282137e171839f0a5214844e884f3070a032418a414182821a0a03ac165075e01d444c88db0a4101d60b283af004622644e888a70a4213bc4cd85e30d02017c036807505ee284c100416580261ab4123851b02ca1af2198c5410ad1048e1a1812f085d011e0f08123008d06ae267807509a10536156841f0b19023e053808f04760534469814d0476059600986b10026280c29486c5072e144a0a6c013029a21e4427414d90f208ec4f4852309e213d40b2875e811f029c047814d03560e5c202823d015616d4279838283570cc44a7801309be1a9c36186c1041217641cb81aa8b7b20c41564331872e1014260887f0a5105360478013029a213c150c23d075a14a20a6c0a7011e13041d48657134a13bc2fc408f814e004c0a6833105421ac411e839f11d6023a150c33110c216f404784f5112d023e40180ab073e08f44498a1f04560a843cd808f02dd225e4308331117a16f2430c6eb0663225c43083310026213c295c23d075e14aa427c6bd0a2e1b0a0a6c013029a227442786b0917b08f445e489d829a1bac2de884f847a234a375c5050b0d16f600986c50026144e2ba86be829b004c0a686b105cf08f4437414d814e0b9c260814d0a2613c427784730b7a1bca289c2e70026)) (q (ReplayFast.packedGroup 6 0x61e24d8457059a061c4c7418b827606dc2fd84b708022324410819c81cf269427a8343060206dc2498321095e0c744bc871b131e0664035818b01ce218a0edc39700f602d409d87cf03b61c04108834313a60b8c2ec80b10fa507ee19f84d7063a263a0bec359016a081432e817d09ee13bc296854d0a96152433280130aea1e743c286950eba1f6c3f7826d04de0c3c2ed85b3100e161c4f389cf0f721be41a581070ce628341e68825086e17e20bec65d04d205f41a5838d0cca004c2ba879d0d2a03cc243853504da1fbc0f78a0d0ba6176c2c6861d100e0f341ed883d0ad615a41fc84c1111e1f1404c843b03f625a40898998890f197433285750eba0814009817d071a0d2c1b582690ad615a41fc84c106820aac2c88093109206e434580fd078210421a0c0b50476121c1758093010e26b434586db04ae23820bec65d040a09a4332817d0fde17643f985750f721a5c2b484c1097a15ac3d5870b0f8a102c37c87db0682165434186b882fb197410286650aea1ee434b82690ad2130425e856b0f561f1420587db0e161be41a08595042217643f9817d0d060e2445387c282fb199432e857504d208143dc870b0df201ec34b87ab0ad212f42b5840b0fb60d042ca82110bb616cc03084c10f8a1a543ce8213055205f40d8864f843e17b21a0c34103c2193a0bec17d0d71173651e85cd04211c2e11d89e70b1214a2332c6670cbb18bc13481a30409185e4cd805e834702d40d145ad865a1c3215fc013057e26c415e448f871a0dac26f85ad128103ce0798324891b123c24680898d160224037421f81d6087a0d1c1a310fa15a426082e5016a274a0d1c56b081221f411d89e709ea068a2ffc67b016a21f42b4866109821456172848b93a60ea424544d987da04a44bc420584d20814135871d10f607bc31785ff0696185a102c20510f609d4139807d0a9a0a9c05a826906b215d4155856b0ad21cbc34b84b9097a131426081ed0fda1f142e987f70c3a1c943dc840b081e1f6c02f834100c213641c488a710ee19f4106c0351426083226cc6950f3a160c30287ed0bb616cc2e9863f03da004c05e8215012e1364273843d13321c2a26cc2df08d10c9607580f10b21081603e854d064a139426c84e30a6214cc134856b0ad21f941fc8409097a185c28a830f040a0aac1c686648c2f21f42b484c105ca12f43f2871d0bfe1924105838d067e176c4038361059a0ea4177451584d215ac1fc887d04e609d4435865d0c2e196431285dd0bca1fb44b287270a29185e3cc86168e0f1fb41c6863d813e1c1a192c26900fa153443e80b50ad615a41fc84c105ca18f41928389071a17fc435887f13a518f6134887d0ad2130417284bd0ad610243f282a9016a06bc139871d0cfe192419f863d13a619f63d184d68c7b124c2578705147e0842192c26900fa153443e8569098222642b583f9055601ec192873f0cfa19fc2ff8661069616440308728864b09a443e85690982226417284bd0ad610241fc87e5016a218433089d3069218f444c88610f461ad4249855707ba20bc39682050db207b41928129100a081a43fc48b0cc121ae00180050cf6188c32c85a18b421fb2430c003000a188c417c34b0ccb027c2c8465d80c2198231ec6650bba197430e865910fd05f623c868302fa18f2413c73d07da1ffa386c32b138a1e62330c56b0ad2102438646178f021a44412461391c215a22ffc87d0e891656389887d0e21145639188248a23000c32643038432086c0af815d0c250a4e03388bd038a00c20d2c2dd060506760ce824e80f701ec1cd81a480f701ec1d281a590ea069203dc07b0aba0a9c1be802b0aba19820d2c07b034904f609e872e80f726a450085ff140201ec28a861680f70a4c05a855d0e561c7403d851106fa1ccc1ef85948de71ee451987468da7096c49a460f93ce1d0a24ec38710420f1224bc49d092e183a34cc2a704cd19a6009802a8ccf15d439746618e560df403d464f895e135a2ffc01300f617fa024c33f095e0122314c013042219dc4d5461780f61caa295c2a7146a0532149c52b05260a9c2ae8a0102990a4e2958293002601ec153855d0bfa15c41bf45ff8ae21ed2149c2930e5517f61d6814c8a571aac295801300f61aec2ddc5090a4116ae435893c8a571aac009807b0d760e8c441429380f6145414986ab0a561c72248c0df01211126248814b08910f0e1e38106811302241e14577801615da168c2d106c915fe12d88b28087004c4274017802e010a2b9c5730c2d14e628c8538898f0e2c26345618a362182119c51b11f1018e0098a0c80a708cc029404380c6010a0eac2c303a9157e00988268a7311e444e45378a3627fa27ec013145d136e00989ae8993004c34c401d803a13f2245c0350de5120650a85aa88e3004c334445580261982182c10d017903b627180ec81531414182407b80f626a4054441f8916112213bc2450d5502a603d80a9146a15c436282770e6a0f7c518874c87bf08ec32b430587520c1213cc10904f102a603d89a900f615c405486c504ee0a4c1d4834313a60b74108838d0696174c2ed861d100e0db41af833587f22652149c5710e6909de20a8334815315c437f807b06b20eb439a88a7075a02a414982e50cae08f43a6827706860eb405487bf0d3e1e943c6869d0fda174c3ef87f70cce) (q (ReplayFast.packedGroup 6 0x554077c521098211dc23983790f0d039e00b89a510f615d439785370b0e036a071c5310b25038639985370e9500f628d803c81b715d43dc40a9853608a201ec535071a0d2c04f81f5043625dc11985e1065a0b0c2d387e7049600f41264089894e133a034c3e30ffd00fe084847e807b0edc077848307fe2574315401780f6039c03487d50a0a005c06f807b01ce01a43ea82a701b600f4124875a807b01ec0348089002e043439b87070e9e0d2c1c6836b06fa03cc06d849301ce1f543b282590e360aa401e8701047615cc05487c8807b02240868707071a01ec03487a90d42173401f81af079e07cc01e40a980f6039c03480a90fa9005e034807b0dc603842498089071a0d2c1b580e70faa1ea439b837d01e6096c13187650e3609b43f781ef0bb6176440385cf06220aac00b820681c302241c6834b00f6039c03487d50076156c12d83c70e6e22043b240db80d201ec0448737071a0d2c07387d50076156c1e388c6802f266400b403f80f601a43c887a90d4200fc2e6821113da06bc2ed802d0b66193a044c07b00d2039c3ea86eb0f8101a6134807b06b202d407d801302fa00ec28283310ad612e41fc806906d60d2c1c6848f064a0afc04481171262036c043857700fa09b43f781ef0ba6176c2ec858d1332081c30e88070b9e0f1c1e883c906da1c3442e8493002e038401684ad0dc903861c685831216209400e8327087a064a06dc06901f601ec134817d007615ac1fc8013011224c404f8117071a0d2c19285050e7e036c03e826d0fde07bc2ec858d1332081c51b85cf078e0f44367885d04c6124c00b870481b701a407d807b04d205f401d856b07f2004c0448931013e096c36780b390e2131a044c2ab01b5021e2b583310112021c08082590d1602cc00388e081b70d6407d8069071a01ec134817d007615ac1fc834b00260c941b585050b22024c06d808900fa09b43f781ef0ba6176c2ec858d1332081c30e85b3100e173c1e3802706da1c3441e831110ba0b34249801701c212b438940e18662122424985050fca0f7c07081350966254c063867313260072070c5ef06320ea417b4017854e065c13280df002e066c03381c9006102262b583310a0a07f417588490476052412c835711c211ac04440db80d203ec1a58013071a01ec134817d007615ac1fc8591013e0cc428287470fca0c0201ec28b0bda17ac01e82110b6e176c2df80e080d30aac07d80e300fa1fbc2ec85cf0bb618c42d981ef04de09b406d821300f609a40be803b0ad60fe42828185072222ec2378069078e0f541e8885d092612b40c587110f3215dc00b86f70392066a0c5c26906621224249807d03de1414205879303160024005885b0e16182442285f68317062c3ab406983e6108419480690031062e15381970b1e09920c2c07b00761bac0d187b8826b0fac25a885c81c7036c0be850500f600ec07d826906b20a9c05a81fd01c6096c09a8185139e1ee436c857707aa17542d7846f0126216c1ab41858dd605f209ac50503fa096c2b58331016a21f43f28409091a062c0c283eb10be0e2442e833b063204d403582f6830b14143f2818b07d6217c42e89db06320ea401382f681b705f406d807d04d6061206dc17d00f609a401d80e301b60616375874481c70434369887d0ebd036e07d827504e605f4115807b007609a40c281ed040e004c3f685d30fee22b42ed8631100e16fc12482690ad60fe437587990f72096c36c83d5125e038c21080db00d209c20c2c3310a0a21f40c2422b871221d20c2c4bd06c1060e13582fa82fb03ec00980e7030613ec296854b0a9205f43cb826d04de09ac3f781ef061e1d342e985db0b66201c0c287bf069620f42c982ab071a0d2c073878d0f4a1a741348999017a024c115823b0dfe19cc27c890b0b8610e416a4185830613bc2c34183830a039c2ca8182830b09a4073818501f60d642ca874d0a060d2c15585f986d6004c2b5856907f212e426085910fa2024c11582310476055437f83570a0e1f34108843508f22642281c0e70a0506161c8838d0309165607d80e7090e140e19987be890f1fb42e9861d0fee08160f68724830f1d74135874681f708140c3807b00760e341a582690ad60fe4281872f022e216c07d87330126145c2c840fb840a061c1ac836b01f61c742bb826900f600ec073876910b6121a2c7c4ab07ea21722bbc23b1405140e07387691349121e49d83578ad60d5c11840fb840a061c134826b0e3e027c03d803b071a15ac1fc86590c4a163c18280fa860312f4180864883170c340c54357933605bc0a4c0070292140c1df8356840b081439643618fca20dc180c4ab07d62172102c6eb030d06761a6835e831700242bb418781ce1cd20c2c7bf10fa1f1a071c3d501c505f62a0854d0ec5039e03d817d0d421ea439b80130aea1f24073853504d61fbc0f7874f0bb616cc40381db0f820d2c1c68107141a0c441e682ab133202f404c81d5129e1f3a073c0e709de01ec0be882881cf039c03d817d071a0d2c39b85750f920aac10883a90686176c4ed8807004e238c1b040e782fa01ec39b87650aea1f243e081db02fa01ec39b85750f9209a415387c1072e153c1ac80b50e9e1fb42ec85cf0fe604ec4d2865706861f3c27884f509e6091c0c287d3086a0aa4073818b030e1c6c0ee84a309ad) (ReplayFast.packedGroup 6 0x1f7c2fa85d90fe61694264809b03da10d40098207055a019c18181d105a6126c22b409d8a9e003c27784f1002e130423980a70ad205542948223027a21ec3f6868f08a901762ba87c28087003c2778359080a229443e84c5003203fc010805f0a0e0e5c1a4842f0f3e01ac17b8a130d69006627988c8801f26942c389d7001e010c086801700f602d44f380190d2e1cbc3dc86f901be0d2c45e81350a421c4c17480e5121208043e38741095e0f742f188810ea5006605a8359134a003c2c389e713ae084c021810d002e01ec1ea857501de004c2ea81f30be6187c2d782ad0b5a0c14061806700ba00ec043807d11021fbc1a585db0dee16fc0e380d50031017600b810d07aa17542f982ad0b5e030c03383050026187c2d684df0f7e1bfc3c68a37013a26340e3805c81df003c2c385750086279c03d810d002e1cb43738735069600ec07782ad126617ca077c67b0386072438184ad0ab6134426b84bd062e0d1c3c5879b0779037e05a89a5001e161c4f389d70086043400b807b0f0a1e7439787c50f721be41a588bd0e2603943e383dd01be175441940e586b200ec25680870ab601f4070c3c71101037e086857b0c3205f206bc1350a4203bc260852306f2088c2b6400f934a01ec02180df054e02d400780f301ae00ec2608a0310b6178c4b582470f4602dc268876d0eb502ce0c78746801f005c2c38899001e02be07087bc801f2694021800f0e8a1c740598746801f275c00b818f07aa003c057810d002e1e643c0818d0e59003e4eb8017031e003c057c9f71341003e00b810d015e1e6439685d50fda07b426485f30bc2176c103821901360ab42df880702ba057c03380e5001e255a0c7c18b0e5d035e4d280d7027906360f685d5040e20342f985e1055a019c18140d7934a035c3a6411b8b7a1fba084c5af0fce15ea07bc7ed0e5d03b63cd866081b3116450940a58696027c4d6404381ee010c08d89a501b21b6c49a80170722084c03d803b13ce1b2445e86cb095a15fc2ad86d1078e1fbc0f785d50b1a174c2d784e3069a0d2c2f380a508dd0366021811b04b6269407b854f00fa1bac2bb826306b21fbc2ed880713ae0af42e9861d002616b426f87df0bea16cc2f381ef002e036408b846f11762534156806701da0d2c04c809d062226040e281c70dc903b638888bd0ded03661ac87ef0bb6201c15e85b30ba6179c00b87130df219cc45e810901b1021e14d808681b307bc076824b049a06342d185b90c4e03641da858c81db14f429f80ec831714dc3dc411b81ee005c08d86cf0a6e161c36c411b80f603dc021803b002e0a9c08d818b07ea0f9c2c38149097a25bc510856883170a9c00b804300f600ec07b811b00260d6412d826300fa05cc3f785d30bb61f7c3fb85e70c3a16cc40385f512ca161c4eb85ad057a267c3798117117611bc4a682ad00ce062c1a58537013a004414987048317005c3a287110f76026c04b81c5130203761e888b0811f096c42e858f0942078c047835308160f14262856b01ba0a920a4c6490a6e20da08dc3ef10ba096c2c784a10292078c08d84030fca207c0e082a482e707b40f7873882930fbc42e825b0b1e12840f184031032207a09fc7e90ad103de09f80f70e5e0e4408b86cd00f6010c01d858f12b2096c38f817307ce1e2c25e896f0ad20a8c0a4417393ce1b9c00b81c9055a17d42cf898d0be618dc2e585f10c3a1c8c393867b00f600ec42e849312c224f40cc87330dd6063c0c6885b098204d4396879b0ace0b741a5806107f2242c1b7413f80861b342c780f70e5e01ec01d895904b61c7c09f83e703c612f44b78569020605263758410827f1c740fa807b022e00ec00b80b510ba2584250878b02e6130443a8597027e1cb43f581c5039a05220b9c08f0ace1cb41fc897682930ec438e81f507221c8c33c8727016a1ccc2cb8435027e1cb41a585b112ee08cc2f0841707fa14f43f3863b06b904fe1a9840b093903de02186cd07de217433d858f09421e2c201881f098a132c39e842c81cf03dc152404380861cd44d287c701ae1d341c8811700261e343d2869d002e279c37f85870f7e0d2c10885d30bb61f7c2d988070bea11bc0618673131a253418882ad013a05cc0e385811216258c33b843f027e12142c940d78f8e10642c387be811300d4178404381ce269433388650cce15d44f386f90a420e2429186950f0a004c00b807b0086130409a82dd12e20ba41a584d50402070c24982ad021202243e182110ba6176c2ec861d100e162c3f989c5020e20f40e583b307fe154c169844d0c5218b2044c20109821104044849f08e61f6c111854b0ad1010e333857513ce1be41ac85210712004c3e2839b0f720d2c06b81090226062c3e184350422010c2e9807d0c3a05220c5c5750f7208442ed8807020e154c2e885750f7208442ed8807107a0b3408383cd06961f14290838913ce004c1ac861f0b5e062c03e8149853605220c5c2110bb6201c18885d30bce15d43ce801703de010c12584330876116c4b184a9031a1c4a0a4c54d03fa052206bc5750f3a1e1406b4185881a15aa06bc017055a035c0bec1c7039e004c247838d069602f44c6809d121616040f8843d0b1a154c31441498ad623ec1ab41358fb2148a07dc343080a23a2079c01710f615d439787ed0a6e174c06d87f708aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12da04ac26b12d900fe2a686130d1500f600780d5007a00fc04a80b9012a096428285410aba12b40ee885d134613441f884bd03c50256007850504c61b5c30786eb01dd00f64e8803c80bb030408e80bb007a142406080a50a4202540b9807d04d6017451987be80bb003c2ba805d01c90306500803c812b025401e80c107460e24052811d017624d401d80db0f7d03062dd803c814b029401e40bb8e6a00f45008666814f080c13d40a58a12161a01ec00f0f6a00f400780a50de900f600787b5014e1d0c06087ad0176045c1c7803c817700fc00787b5014e1d0c06087ad013e13f403e854d0fda174c3fb885104d2176c2d987af0ad2038401e80bb0712009c260828281c3003c08683388183003c05385750e861ebc20280c112fe132427980931191029e007872a812b095c01fc9d1001e00fc37a8213012a14143074095801e1ed401f80a70de900fe070803f01da003c04a85050dd603bc1d2887481ff12c42a0855d094a21644d1814281df0434007872b0f5a14840f6809f0712205a076c00f13a21b5a072c7af07261ee2070c03f0d3102ce28c86250c4217942ce821d09d211a201fc00f007e02cc2bb86f507e621640a940b38166003c06ac9d10de902ce01f80b3017308ec40040b3807e003c3da80a7801e02961ef8936807f003c01f809593a21d0a01fc9d1001e00fc39581830fda174c3fb88510dd61eb202ec26b0a6d00fe01f8575001e27443da403f812a01f4007803f04d601743d785090e5e14841c9818a80bb003c01f862f00b902562a6800f007e01744e887ae80bb2804007872b002607b402e82090ba61fdc10d85b10432024c3d68155080a25fc1ca80f280bb003c13480c10ad21f9420484c5097a20b426c865a807f1d0c5008746807b1eb401dc63d0fd900662028018802f12e429c400f801e01ec00b805d0f92045c1c88095007a00fc38087c106961cdc2ba88bd0faa1c6c01d84ad04b2156c0708764812b01ec468403f80f6003c02e803e807b01ec007805d0f9200f411d857280bb00f4007807b016a1cdc00981db0f820e341ef821107520d0c4e985d30bb60b7430e8807138a0cd4083403d80f6003c00b874f0e6e14dc3e0803d007f1f242ba86eb0fa900f615380b513de003c03d80170e9e1cdc29b87c10992024c2c384f31192101c20085050faa0e5c09d87cf0fda174c3fb845502aa1f7c33185db100e025c0f680130f221a8c3d486a10f4600fc3e9803d086a05741a180d509ae135424984890aae17ec27185310a660c3c1b182d30fc500fe35187a311be111402f85fb069207ec26b806b064210c201ec07b001e005c3a787370a6e1f042c385050faa04ec3e787910f521a8405387d2801f005c007803f007a017404a801309de13d41ac85050f7e1a7c1a5838d014a1f1c08b85f905361e6c03e87ef03de22042e985db1176105c30e8807004e0d1c4e281a51079029600785050d3e13bc27880b501da02bc28a4095813a14dc28287be80d3075430580990bd20b841b9405d807a15d4009803f001e13c400b806913ae02cc3dc879d0d2a141c1a5805d012a0a6c03e87ef03de213c44085d3116e10d41e683db0c3a07543e2809911da235204ac03d00d2003c283805d0aea00fc3dc834b002e02cc4eb801309de13d42b5856907f212e426087c5086a213c03e83410df211e410885d30c3a18fc1b8809508c901a601f80a5001e13c42778069015f13041d4813f0a5101a605a82e500d102960078507007a00fc27784f1002e0a9c05a80a501ca02e41a585370cfe02bc26085e308e627bc3ee8616815f19fc00980b505ca02bc21a884f00fa122c3b640b9807e003c27880170e8a1fb42e987f708aa055446c803f0e8a1fb43ef85f5002e13240078507014a0d6417280af01de0e2405c82ad06860bbc0e18a1681df00fc3cc87810d22029a072c0b50ad2130417280e50a6e19fc245866081cb15a426080af086a1f9425e8149067e15ac20480130e8a1e6434987810fda07b42d286610ba6176437b80610fee1fcc33e830309260b4c22b40a58f7614dc3a4403d801e1da4333800f09de13c415380b50cf600f426085e3075214a41a18909027e1e8c123403d8e6600fc17280b5007a1c74034c3df13a500f600785070e6200fc396838d09de17fc39187270cf619e420a801700f6029401e80e50d9a01f41fc876d053a25bc413812900d21e2a072c51b013e0e341a580170cb225dc2c886250c3e07e40fb85e50fce255410b815f04f102f628285070f990276282874c8087017c3b68a04807f00fc0078505066500fe00784ef002e010c283805d013a03942b585750e5e1e143ce87c5002610d4079809309921d1c14d80ef044a01f424c85510fde07bc42785d30bb60d341a785e70b6600fc1c48528807f005c182803f017903ce27983830b2e0e1a072c09d001e141c02e84ef081e15d439786970f8a03943a387ab01de124c24d87130e82283a077c0ef0b561be2077c23b124d0396007850700ba02742ba87c5086a1cbc00986970d2a1e743c2840f09de005c1ac87ed03da16942e987df0df2198c3d180a701aa037c02f8347041a283a06fc4c50ad2134414e8493141503562a9835b0b25029e3f685d90fe6174c3fb81ed086a004c00b80a702260c0c169880d0aaa115a053c0170fda174c3fb845502be) (ReplayFast.packedGroup 6 0x644f88776803300643e580ab01b61f141d688a68033112c064876101fe1f4405580db0f8a1ccc2b887d3075a1fbc2e987f713a2195c4d28343047a02643a5826b08e2024c00c82e501a10326089855d0156032409282a701fe099c05580db0f8a1a6c03d83ad0fa60a7c3b680db0f8a02ac097869b0e820d2409186ef120e1594201890f0a1d049615380ff04ce02ac06d87c50d3601ec1d687d30a9a19843f28569025e078425e86ef0a1e0c8c344411380f61f4a086c1d308f903ee1ee85d48157036c3e2810d015603ae11b8656815703ec086873301561f4406d87c50e961fb43ef866302261ecc240865712f20b9409582b901d61b7c41d83dd102103ee399821101b61f1407d83e90f660f1c08680ab0fa21b0c2ed87df100e198c08387bd01d621542ab87cb0926126c1a184d703be1c5a07dc3c7021a1ccc05587d101b61f1434d811307ee12041a1865705ca08dc07580fb0e961fb40db811d8fbe240a089c0db14021f12086c7770d86003c4e887b2810b027c04240ab81b6149a03ac037015604344258074821b0e7447840df83de28da06dc73301b61d840f7811d0dbe08242ed85b301be1f4408687770a0a27c437589450d861ef44d0874a81bf036c3b08535023a1b7c1ec873303de044c08687770d3608243ef86630ade155c3e9849309361c5c0ef89d10f6628dc3de858709ae13bc06f8347015904760868777044e27443d9873301b61d840f78113021a1ddc29a83d304121f7c33185570936147206dc10d0eee094c08687770dbe095412887d10e2e044c24d811d0e66105410885db13a2201c29480db0f6504761ec8733021a1ddc11b82430e961b0c3f685db0fbe201c33189d10aae1ecc1c88606815b0a6405641138f9604343bb873302261ecc08e86c30a0e2514453874b08320e6c3de411d821a1ddc28388be822703043e5410d859603fe4e887b3001e26fc36140c984ae032200ec2e1003a18040ac857881d714b429780eb10fa1f4a07dc0fb084a246a075c5350a5e1d8414787d281b70ebc1cd89430d85032638b87d3075e229c3e588750a4214a44e887330fa208f43d9849b0e961fb42ec87df0fe6198c2ba87c501320b3422b84e10aae0f1c1ee83ab024a1b7a04cc343075e14a408e82ef01920064172400186e20db404c800080d310dc21a8068819b0c7c16d40cb802607bc29d8592818b15bc3db40af861a002c00482c505920da2053c39f112614042c2407f886a056c03f408f900e0d92046c4c11451020e28280ff114d02061a589a1126616ba03fc4ed0bca087203cc013086a11e43fd893c805700ac390404980da00c6028834713d500ae015852900621ac411e873b10f21bb406680c513a21484453876f062a13cc282877505ba1de43f6881d0bb61ddc40388530ee20d2c02483430ee60e2c3fc4049805614a406680cb05ee0b6c509831b040210c40a64031806221543ba802b0b0e13cc05a89d1011a01fc4298777086a03cc048876f09de13d43758779002614a4343807906861004203808100be020c26a84d710e612fc0dd81c1037e284c2188789014e08c408e810500921d440b980270e12213c103835b08cd020e0eb81b3036a08c41234081868604a44bc83ed10e60b6c036811c80f300c42c3802b09e602d44e8808d00fe214c079876f10aa1dd427786eb0ef21a1c3b9810d07a6103c03c87510bbe14d43f787090fbe1d0433180df0aae284402f40798062161c01584f3016a2744046807f10a603cc086840f010213bc294868700860d1c03c80830e7501e60188587005613cc05a89d1011a01fc42980f3021a103c3b9876f0dd61de434382130fda21dc08984930cf900c603c803113a20432018c77113a21dbc1a5838d016a024403c877b005614a4343876b134a229c278877500621cec11d89d305ca08440b585db0e7a201c4ee897880630d2c1c680b5042607b449187070a6e21dc45b806501d60a1c0b88030810b0a0426440798ee202d4009802b0d0a1dac3b388a710ea27443ba87790ede02341c6834b00f20214047875103de213c2c688b7086e10e417c408f86862744046808100fe1dc43b7834b012200ac29084ef09e214a4343808f0e7621dc0f68889058e1bf2047c23b015e036a042c0b513a20234040807f0ede0e34048802b0a4213cc43a8779002614a43b9813d07a623041fc89b30c22186c16e861d0bba203c32c87ef0e761d44041c23b01b500ae1c483a5075e0ea41cd876f0d621dc4390808d012204340038085010601fc040813d07f200ac308861b0c3a177432c873b0fde1d44175851f007d00ae390810d0ede004c1a5877311820d7c3bc83c70a0a280c015888d10ba216412d808f083e1d443ec87ef05ba050e2e9861d138904f6086876f06961dcc4b7813d11820d7c3bc83c70a0a00ac2c783c50f1104f6308861b0fee177448b854d0ad609a414d8868827705542b4826908a904d646c84c102aa0594268411d8752263a047c7790e42141439d808f090e1dc2089c3d30bb61f7c40386630aae138c43c89730d610436334877a821304244d040ef87f60d2c32c89f90c3d03b642b808a81cb06240ee815081c30f940bc403f8d160a6c037814b04ae00fa06dc68b03722122015c01305ae150401540d580f61edc00786c681830e9445340bb929e0532052c2ff0616)) (q (ReplayFast.packedGroup 6 0x4d629080ff09de04ec0af402f8bb6201c0e888a70f8617643f9858b0ba61fdc03386390926269c06586f903da02d43ce869505a600bc4de84f1026904164ba877281e30d5400840cb820a1d7439781ef03ae1dcc12080f10db6019c40085290f5e0e241cd80ca82cf281c05641578a960612082c01103ae09443b940f18022075c12e877281971ee41a588128023004439740c1940e063402a816080d306cc4954053806e014a008c06900220b9c3a340ab8a0e2102054c1fd015101a638980110d7e01a44548443001e03043d740698d7e0414042806700261e743c286950f86126c4e8839b0f5e1ee4007800504220d2c3b984430db6174c2ed82530fee1874403875d01e202ac41e831101960b4c03441058712021629085290a1206ec22140118e2600440b3402d8696027c40d401d86360c5c17b4011805a007437c87ed0bb2162c008826904261dcc0a681870a9a074c0d08084805b27c4008401d90f2004635f801d0022073c07b87728023112c35f81ed0f3a1a5437c87ed0bb616cc40380c10f5e21543dc89cf013e0d2c491821f09b6004401681b102ae255a00ec9d10f8607b435f8067041217643f982690936041437c86830fbe198c2ed85b30ba618743fb87af001e1dcc00e852109de074c3e482810a5e1d7441c8a1a803b07b400987850d2a0e241cd821f0f72027c1a583730076248c45b8065003904160e787730482079429482bb020a0e943d7870707361ee206dc0db038d059e3f8845502aa07b40bc807b0f92075c37c88af01fe06241d7816683af073c43c86be82f31fc43b98179048214a443c839b0d7e21443dc416783da059c35f41798e261fc40bc87c303da08242ec87f300ce1be434181d713e21afa0ebc1ed02cf21440b387b882f303dc37c81ed115e11540aa80db0226141c29182430d7e21440bc41d381fe15a20e8c389073e23f43dc41cf80f607343e4406780ce1cba0e6c171007906ee00787ae835303fc2b3418580be06140264099908e0262098c5690ace13440d58103011206d404582a4819304c40dd80c9045a009c49c41a785a600ba0bfc05f0ad5021604287c281331d1c0c388fe80cf27443d780670f8e003c4df86be810b0ebc45340678f8e1dcc32a87c70dd61f1c4e880670f921afc16b87af0a0a1ee424384430a45019e3b9850513e21afc12a807d00ce27643dc80990109019e3d7817f0ee627c435f87c300261a543c284430482019c0f686f90ba61fdc30e86eb0f72273c1a5809f0b6222dc26d89b706e60a240ad802d003905fe3b9825500fa215432a8a090f721afc042c0850e8d03de12088a881e3003c3b987c90026148c29484ef07120e6c3dc834b01e208143a340f1852a261c47d856a80cf03dc221402f82b607b4009821d11fe03c4455817f0352019c017407582b610d40f6801309b61fb440e85c7013e026c2e985d905be18fc2c58605034e05fc01685828007000c03a40ad800602b2021c0030085072e001867c80a7000c02940f9800603e20cdc0030f4d0586001819a8233000c08c414f80060b12057c0030521029e001879e8117000c3cd408980061db202fc0030531015e001874080ab000c0ec404d8006017a012c00f0ca60134328850d016a00941f9808a809b003c32983a50006003c3298509016a0bf41838309015e022c1f480a6804b000c17e830706120094321800f0ca60e940574025816a0582011c347011100861c08384803f131414b856c800b0f74002820f0bb61f7c4038663001b181c2ab400589ca13ac30a400393a2009400f80050006003432683af114e0c52006c005000600343118025003e00841cd831480430034002800310aa188a006c0050006013402b8055105a008c0068021083218ca011c3a900460014453814e80631174018408d88ba1122024c45d00910066046801882db05b400c41c791b2006209ac135003103ce22e80f2827f04fc00c40d781ae00620e2c45d050906ee27f8018816f02dc00c41b988ba0cda0dbc867003106be1008018834b0dec00c41a38fb20062029c0530031067622e859683371a0400c4199923a00620c9c4450031063e42d8018831b178c00c418b938200620c4c9d50031060e473801882fb260c00c417992e200620b7c90d003105ae179801882cf221c00c4165921200620afc8db0031054e429801882a30b8c00c414b898600620a4c4bb003104f622380188263059c00c412988ba05ba092c4770031048e2398018822711d400c40ff89820062072c46d0031036e220801881a3117417240c98fae0062011c00500060324011864300f61a8a011c023003e001400181710192190c01e866d048a22a407240c98046007c120882a81570f340ce40218cfe001400189d10ca60084321800f05ce19b2010c0210cfe02662828944804319fc34f809901561a1c0688023003e008411a822f052a1a8c2b780c881a3008c0108003046e208c11784f5052a265c351856f07521a5a064c1310d2d02ae026805700aa00140558511001e20b434f867f004a15d434b80b913a502ae34f867f004600140108003047a08b427a88b9014f15d400640998d3e19fc0128023000a000c05586530132190c00780a70cd9026600280030cfe008c0108237045a08bc27a82950b6a026435140ab804a00841c98350813315bc00640198156) (q (ReplayFast.packedGroup 6 0x15242a5865b09de13dc07982370e8600ec37a84b901fe02cc3f087b081ef03cc11b874303da00ec37a801303a615a425c80b30f621fc411340f393e200ec37a85290a4622a450e84f509de1ec450381d30ad212e40598743130e06e4114810100c32544094403b807627c435d403b8482280c3da85290712148c0f288c5140e03e40bc80610e1e097436b83d9021e03dc134828f052a1d643a184630076157c24987ad012606ac0b7856501e503de027824103ca0aec12880730eb2072c249846280c307944628a07048203e40308a030f6a03dc3d88179032e126c0d282bb00d620fa0d2c0130d1a1df4134828f052a1d643a181730c9614d42e987df0fee179c331827f043611541258557012e06b41ec83cb07ae08120b6c17103de1ed429a801302f227c435d87ef0ba617643ef87f70c3a1fcc33182270f62126c341855702da069420b841d05ba1eb41ba8093013e1d0c14a8986844f27c435d8a0910aa1d0c3d6809f043a05540ad80da844b0944387417982f2088e27781bb813214820bcca07045605e40a48225044e1c3a0bcca07045615ac2b381bb00be132c0bc8133044508ae116856b00be07a4115422d829a0154026822b830a135a113ca07032e124c0bc81bb029a01540268133030a073c26a8743097203fc25e85650cb60aec25382410f621ff437a41bb8ad625bc2b3805f0cb6132c0998321037505e60bc8047014905e62a081790956128432d814914060abc2b541798a0a150442e81050342196c25e896f0ad205e415884d2844706ec0d087b5078e124c39584630445089625784a30cb5088e1288758843f05f4041c1330242020a10bc0b50a0a27443db80d50ef6161c3e089450a421d3c20c8098808f02644534041808e010203ac04700e9083e0238496841b011c3f141d5808e0752104c0470ac1081e0238928840b011c4c04203808e15f2100c04712c507ee02385c883f3011c2c141f7808e13e2025c047009507ce023877e83e3011c3c1414f89ee142c3f085590a8a150c27b850b0012002c0a7845a83c70adc0d841db8d52003c38441d9824201320ebc185026600420e8c17d09ad011e02387268107013402a814b09a901d623c807480ff146403f402f810600ba0e7c237123d000e11a8002826f105409b4139882a04e20dec415082100462178010837710b400841b7885600420d9c429002106c62188010825f04bc00841338266004208fc11f002104860908010834f100400841a187c200420c3c427002106161a2801082fb0d0c0084179884600420b5c4070021053620480108293100c008413b880a0042095c3ed002104161f5801081f70e5c00840f182560042065c3a10021023e0a4889e80bb05440894047808e1adc02e876b001e27443ca405d819608dc39f80470d6e0174047832d0656004c4e88795000e1e641c685a11389001e1cd858709e213cc00340cb808e1adc29485230a1214143ca80cb0f49011e437823d04861cfc3b589bf0f4a011c03d87a9011e1fb4075c5d30fee04d202ec05d0f4a280c12286b702e209043b5807b007a1ea202ec1710a9e03ac122824104761adc3b5807b00ba1ea2075c8790d6e14a429185090f2a032e075809987520042047c08f0de221e404c4047875a011a047c099065e023c00882a10e7e253c3d080b38fda24fc29c408f8132023c4f880b28133023c0658011013202ce2ba876a8133023c35b80cb01e21bc4008832d0656004c059879507220f4c07589b3046e02643cc40b38a121adc059838f01f502ce28486f10d6e200411b873f02b602cc07dc5870f3102ce196832f0656027c059837481e3004412080eb10021e52075c32d0656004c1c883d31366249c3cc40cb8d6e269428485070f2a1e84007876b0196285437840cb801e1dac195881d01d61cfa047c08f071221d43d2408f8f4a14144e88795011e1bc44df86b7001e1dac1208945142a276439f801108321e62047c013065a1bac38686210b3a18942ee808f0a0a0cbc00786b7075e229c29287a1047a14e439f409990aa1cfc40e87a0811f1dac12a87ef0ea902164e8870e80cf229c38a40478aea0042017c5090a42267c1f883e506ce226c2fd402d8346062a010c33d035d00464e8802d00421b6c008802f0a2501063f685d90b16174c3fb843508f2069c426402f8e5e03c43b980cb0df20924017886f047a0262017c6db0022065c4ba8011005e053402389bd009a13bc0c6402f82960ebc4f889bd0312053427781bd03a500b601087af0022065c35f800f0209008639787af01961be401786bf005a0e244e7808510aa161c10987c309e213cc0038479011d001e0a8817d000e0082016c041005a1ebc03380fb0c8200bc35f8011001e1dcc0ef801301961be40478a0909521d1c26881ed02b612e41dc8812811f1ebc03380cb0df21e7434a87c300ea084404285db0736023a020c02d0f5e019c07d85c5005e1afc007877301961be4008813b0f86010410882cd0bb605ac047c8070af61ee2016c7af00ce03ec30f85e107ba00bc35f800f0ee60044016813b0f86084400285db08a2023a09dc1df0a0e12a445381b705da135a016c00f0ee6004c06586f908f21f0c50488550e8e1ee40f6802c805f019c17387470fda0f7401789f1029900be2ed880703a2174c3fb80cb0df2229c3e1802f08f2) (ReplayFast.packedGroup 6 0xb7402e87c1069615d40be811f002206c41fc83bb08260f1c1bb85fb01d2085409582ad0dc6044410482d306c503ce4f8803901e61b1443a809913a227c401d86eb02f21af2079c15102b627c436380f30a5215bc0d540f382a227c407986c68317273400841858a5e126c2ab418384c6019a0bfca370d4905e612a807d04c2057e06f86a482a7152c0a4817e82a3056c0aa815f02e2084c0aa815b0267071c0c580ff0a46148427b89bd0ad20ba426a82b3048d049e00786c082130ebc1d280ef8d7a003c3d64093873605440a980930225036e29182bb09ea240408c40cf807a1a9a065c11f002103060fa8281111500e6067873500720e94395839b0e5a0d2c04c80690e6e0fec06086ab00f61c84065871d0cb2187c3f3892f0f1d032e034873700f6032c4a28720819f00e404c80690309032e03487370ed203cc01c40c1875e00e2055c29500b204040bc896680ff15b4099856880d300e403488a90e6201fc3908081086a0e241d2839b10de148c04c872b0e5a1aac50184ef0ed20d2c50380c101f20d1c26b84d5015615ac1348295051e1c7438f853503ea08ca055c493009e1cb42b281bd0576029409382510d9a02ac38f40c180d2148c3b484ef115201fc39080810e62077c0f4805503ca019c02f86e7093615ac2b481010972261c3fe871c8103148c27780c080ff01a41d2886f00fd01a603480cf0d5501a60348721001e1cac04080cb0aea1c8203fc72b001e1aaa034c51f13f61b9c04c806900fe21543984069874a090c35582370e3a1cb404f851b0a3e27ec373809900fe1cc4040872b07a6042436682530e3e07d4034815b043a27cc2f04069830603fc06d82e900d2135203fc2430d56020411b871d074a0e6c395872d0696027c077852d0a9a15242a5871f0f1607d419e807f056a05920dbc1df00cd020604080990071020639a8039074a0e6c395872d001e1c8411b871d01021e3a0b0c25100cd00e629080390e421da42ba84ef00721c8403d873702fa05840dac4c509aa06d42b4416182fa00e439089b9001e1aac284850700f61cdc08f80110362053426e89c905ed00e629084ef02c200e439b8a0702fe058c0a681490626013201cc17d114e1cc40db8529046e1c744dd86e713e215740e7803905ba23d4322863f0bca225c03e82510c6a1a0c03341cf835614a20b0c8a70e6214844dc84ef036e14a411b871d13761b9c4f886ab01de1cb40038185140e02b40f4834709ae1354249880a81df027c1a580ef02121cdc3668a0704a61c7c29a81f500fe074c159816082ff075c0bf41b78ed214820c2c56f0e6d05be12e8066810b12f4042896e82c705bc0db81b1029a0612075c275043502162b481030379020e06682f680cf08ac38c806701d602d4042800f03b60e4438180830dca20d412088c504721c144a484f50ade1c6c0b181cf033603e403980050d9508e607580b5010a076c04186e513761c0c033822b0e3208bc1cd871081070214075870300ce08ac38c80b503b6092c11b8705010608bc11c408381d602d404281db049608dc38281710e0619d4283851f0e2a01d4041424b8e0603ac042822b0e32019c294839b0e2221c446042398b0e1c42117c86d118108ae07580b5045e1c0c2828947045603ac03387ed0bb616cc4d086eb0e2108c604f84da8107004c38280eb016a274429080070e1e13c4388834b071a027c3f684db0ba6055430e88d70225019e11880eb016a19d4033871101f6229c38a89bb0dca14a411b87050e0601d400340678462019c37282410371019e041809900cd020e0418702845b14240658520810708e4382823101d602640be824b13a2020c38781b106960e34116424b81d619d403a4239846208dc0dc4235846e0a5448f8055029a2872118c0eb016a08be0ed80848457098436540eb8d520ebc115870f0d5221e437285210e060b9c382822f0a52090c384807b0fda03ac38d422f8d52141c38a82e70e0a1c0c33a804084571aa41d385ba83b3183417541338a9606f2002c8cf000904be09781d9057504be09982ba815714d4513405383f6205201bc56f0dc1000e0298239006e000c40080ab075e034418a411f825e047c02641c1832e099a0c2c1850099039e2b3856b011602240e080e6818b04bc062409382aa024c115422d878e2412106c2cf0419085e3ea82170e6d041e1e381070f8108ae0098842844f05f44394095908e0252112c17d036107fe0cb826483bb03ec0ee416b835206340de4121824205ac00841dd82fa04ec0eb801f03b200420dcc0990a5106960ee84d682df0484099804c829f053c45140c5830a004201dc03b0f6e1cac009816f048608dc12086bb0e861bd40f680c502b606942e985d90fee1fcc44b821d0eb2027c3d6822507360dfc42a86830f6101260be803985ea012401c41a582de08dc4488742818b05bc11b874300761edc06282810482090c35d872b000e1eb44238850818b1d640d281b9007603120dcc16f035b02640d5c17d010600440d883bb056a21ca0b7c52902de02620d2c2550f6905e611781ff025105be01d87b70ade280c3da416d8a5203ce2b7809880771cac01d86f501e60a543a1816d097203fc05987b1055e22a20b6c0f301ef017c0f4889481e700ec37a80f70a9a152c2a485410eb2196c079880903be05b438740f381ee)))) (q (q (ReplayFast.packedGroup 6 0xbd406880ff027d008e035807105ea03440b24011800a02640be81bb09de06d400e88a713a215ac00880a700d6074450982f6803b01340a680e70021006e0be81bb09de06d404c801d004601340a6801a804700cc06282f50276034200ec0990a5208f40dd84ef09e2229c0be89d1000a03fc09181d302ca06344cd80a7054a010c26e81b1008a007416d40218cd609143384005800a23142a082a700d2008401180610101008e11180048043001427781bb00d200142a6807d0a961524462854109de13dc4e889f10b0e00ec011805f0d221af43df883707a61f842318085092601d4010405f800a150403489f109de274401d85210712153403e81ef0026152c2a4852d09ee0d2c20c86c5025a0f4c3f086c10fda174c2ed87df0b26201c331835d089e155a011c6f70d4e08bc37f4005854e01cc25c80ff000a07a402a81e500be059c2b5814d0202261c4e889f1007601a401188a91406020404280b3003d02062ae80030e99008e15a8004803f1bdc20c86a6800b001403980ff140e27444f880ab007601a400f88a9124e03e450180d10046018435386f70dfe08bc374401f93a200ec0348a07015627c4002823704821ba4353801f08321bda002c073140e05c403080ab00d200142c38a07015602044e8803b00d205c403082a70aba1d14001809f0e99001607f84b9054e157428380050166000c04e40ab8132058c0a98226813f21d4130825501321b3c06f807c8103274401d89f100e603fc25e84b9140e01a40f680b3000a229c1c48099010207b420c820b0bb61f7c4038663013e135c24984a50f7e0f4c006409f868e0cf40ab883681031af41a58a370d4a09844ce86c480e703dc2b4401f83da161c37581dd09de1bfc1c883d3140e02b42c683470fda138c08e84d6800b01a400286fb010227c4360801f017a1f340c789450e92056c2c382310f75007e04082a70aba007c03980030e9208dc4cb812f09de281a039c9f1000a1bec00f89d100761b0400980810a8e02ac06380af02b60cf4439880909ae12e42628493063a058c17783d30732034c16e864109ce11a200fc9d10102151c4f886c10076007c055809f018d007e153855d00061d2411b823500e6061c00f409f815e27c4002809f0d8102be07f88088157197c0a4840b045e1eea04fc6fb02b6136c04f839b0f7501ce4f8803b01020a9c2ae812f00060e6c042400581020904462852313760aec50380f9017a14241c48069023201cc01d80050db9020602f80ab0df6090429189bb0a1202040ce80228157017c05b82950e920a3c03e81f504d222bc2f085d10fde01a2042c7bb08321b02018c30b0109000e01580b1000600c4030c295046e21bc2918529130e287427a84ef0b1202040558229140e0182018c23710de200429486c700760e6c1e989c70f81000e01580b1046e041400181e5137602e41c4803b07a6042c36385d50b5e03240188003046e02bc4c380db057603d409b410b846e148c27a80b9137607940018081123e066c0ce8913004604da058c10500561d3c05881e50482231429189bb0102281c284819d01f2008e5078a13004502c608287490e9e00ac08580b113e21ab2058c6e9016a08442ed85d9100e23043a285870736001c27780b1068e059a082c02b020a042e4e8803a810b15240424105941222a412186ad07a6141c2c389c70e890026005800881e71cec3a1800f0d59009607987b0802f0d1c05b801709a9002600480250c9903ce093877480cf069403340ed821a019a052c1970149015e02b806681c3065c0f540dd832e065206bc4a300cd032e2578066812312b4033402f833e019a00cc505128a00bc28286b100f61b1c16b89d11406035c43a81a3003206a435586bb0d7a0e2416e86af07f2004c0a187ee805f141401789450d6100be355802f13a2141403d82d70d8e161c043402f805e1b042bb86a700f60b5c36382a70a0a023c35789930926156c048826507ce20c42c38084812301ec363850501960cc425e80e10d7603742c386bc805f01ec16b86c7054e1294017899f026212f44188090815302a451481d9037e051409440dd811e098c0af86aa818705f404c81e30a51023e06e86c700f61ac4047825f029e0984076408f82fa030c25080dd0d8e01ec358850504aa1abc355808f01e61a9c0e581e500b20712079c7ef0ba61fdc4a286ad050223fa06ec0dd018605f445040dd81ba12ac250812d029203cc04c81b281e712ac250812d02921504265856681bb141442e40c38342030a065c4ad0116078450740c3820a04b205fc1c30392135c02ec4a900cd012e103894d05a20802022c34700660bda00dc17d0195005601c815b002a229c1c4844b022201740bb815900361fb42ed85b302160454025864708f5005608889d100ba02d40bb815b042605c43f685db0b66044c3f685d90fe6176c40385b313a203cc02e817702b2006c01d8391129a030c05f80dd057a042c08a810f012e08040fb8203086e16641698457002a125402241138f62044c00387ba8227027c1c680be82230264079815b039d03ce02e80b502a2084c0b8802b01aa091c40040e98f9e01ec3ba405d82b605440ba8155032603cc015807b0f221b1c01c85fd002607b443a87d50fda174c2ed87df0fee187440385f5114e14840c487cf09e214240a581130f6e) (ReplayFast.packedGroup 6 0x2c0db852f1072124c0e8400b8012023c3628001000a1b1c03d802b007208dc356852f0fda1f7c33180470d82126c005883901e21a92007c0990091002e004808f0d8a000400286c700f600ac01c82370d5a1fb43ef8663030a0f1c001c09904490006000800b005600240028529124e06e41d2803b001e1b1c3e08039045e000a007c16d000306e400080bd0a45000600480010d8a0024282800b005609843528529124e25141c483a50d7a1ab435d834b07aa0d7c30d85dd0fda00e2000c927001e002c015800500720df429185050a121a743c687bf0f6a0e3c1fd84190696027400086e1021e037c2c8828d00f900061a5800b0056094c03e87ef03de14ec2e985dd116e13b430e843508720002007c009000a085c363400b800a002440080d4801300144f880bb001600142958009000a27c41d7802b01d201ec38088750faa27c4015807b007207b400980050d420ebc05a87ed0ba6176c2ec87df0fee201c3f9866313a214843db84f109e6010404987c1069615d40be8011002a003c21b80e2802b126416783db0b82115a008c9f1005601ec00289d10f6e00e400983cd0a66155c2c9844f1109003e2ba801303da01ec3f685d30fee1f0400785d90fe6162c30e87910d4207ec40180530c020b841bb80a1002209cc10a81f702f600a401381d505ee164c166855108ad00463f687df0bea17642c585d30fee1154156801502b2060403281f6801f028c075400b93e200aa004c00513e221bc015823d00f61d3a002c011000a00ac2ae89d1001e0d1c19e800b0036092400b85410a0a1bac5018875001200c4077838905d209a404580f30a3607d40348247039a1aec06f834b0d4a20c40c1899f10ba009424984cb0032192c2b3804d0ba617641fc899b0fee18743f9836d024a0864230845f08a5006e005800f067a0d1c002802b00fa1d4c0448008802f001401589d1001600ca004c5470ad215ac00484c5081a0132005c00f068e0044002802b10de21e411e83af0a4221d403484f109de002c00d807d002e0134262899b01da048c249802c802f13bc0c68017020600842b3401789de005c0c6401b89de02240e98017804215a2005c3af0a4213bc27a806910ea21bc11e8879001e0cf41a3801700fa022402185470ad6016407e840d049e002c06e40178022001401587ef0ba61fdc2ba86ff0e9a025409a400f8022001401580170036003c00e886f10f208f41d7852100d213bc0da804d01c2063426a802189720082007c01713a20014015800f01ae0174065802f0a9a022402181d30ad61034207800901a20ebc011402f801e124c00d8069002e0044002802b00fa007443c83af0a4213bc0da804d031a00b62ba80bd13261bfa00ec0050036274401a400f93a2006c008800500560074437800e803b133c25c8067035e274400d806900220014015801d047a0ebc29080218aea02f437f80b30e990076007802a8037006c048802f09ad006e00b8541036a013443a83af0712280c002802b0dd60424450850513a2004400c84d710ba038411d81cd00d203cc35d883103da05fa00cc541031a145c002802b092612942558025001210d41d8840d0ad609a4151829f01e601f42eb81f5007a033c01086b30d7609dc1a587ed116e018c2e985d90a7a1fdc3f9821b08aa115c050815d0419005e4e88011000a006c1d78017003a009401f8057092600640b2819d086a0bc416680cd00ee04e412d806900fa1fd422b4019800a00ac008801b073600c41d7803f00ae12ac004804f008a280c282854113a20074012801700a2070c0f384cd019e01fc2b3826907820efc02f802d00c204f407280dd02661a2c00c807d00d2045c08d40618a822234091813f028d017e2498a03075e06742eb82f101e60364110888c80af00fc2828541003a005c00d89d1035e067416082f0808b015c04884d6807f274400d83af000a00d60158033801e004200ec0170022006c1cd8031075e013c4e880050056141c454801d035e072c26b819d00ae0bc416c80090a9600140158011048e003c043885d07ce07fa007c00f02d1007600d8005005600441d784a502d22744002802b0022003e007859a802f006c002802b073604240088031075e0e244e88027006a01b40b284d509ae124c00b85071152129c02e84a5001200cc05f82470a96145c034801d00fa1fbc2e985d90fbe18742c585f502f6060422f803f07f215ac134841b055900fe4e2859a803b152c14d856b03820f041df803e802f00d41cd83af009e274400880050056009400e8563037a15941e083bf002e147c019804500d2264c03e81fd00de02341274045800a091a00bc06d006a2744002802b00d200cc49e89930c6a01f431f80a9002e03ca00ec9d1000a00ac00e8a1d04d201a4019893d132618d403e87f7053623fc079401d806a00cc1238069132601f42a688e48037229c4e8801b00d601c450b82f68037004402788a710ea148427884ef003601a402889d1000a00ac00e84d509ae12e4249802305ba011426e803300f20092022c08300ed00ce027805109ba00d4067402394260bba00ec011009e229c43a852109e213bc00d8005005601b417a814101a1006e07f819902ca06bc0b580a500ad0046002809902fa06ec29484f109de06d400d801d002204ec0a48023036221cc0f3806d048e)) (q (ReplayFast.packedGroup 4 0x201c2d98013072209fc08a82bd03f200343ea81f101820644025400d929a0f4c107800c802b1d3c3678261047d00460f688f702e5003e0048490800f27440008241007208dc3748009000a1c04001803b003e1bac2b783328007005c0038039002206dc04c817d03a2124c04880d70196000c007801901a21bfc00a8952800705f404c8007002206dc10f818b000500660038011036e074402e8039012205f426a84b90196035c2498099002e003c16e80d100f20ccc063801582c2069c03e85a903650046004800b800a0052003c009000a005400380170016003c06886eb0665002e0d68000800f005c0058001001200140088039045a03540158237007608442ed88070032001c08380028033004401c82110fbe198c00c8185078e000e0028009045a0354015821f0005006600081bb0a3e004401c800b002e011c116800500120354015803b0422176c4038237000e05f410f87bb078606c2008c011002f00040048005048200ac11680d4802300040048005002208dc00ac02b13a20352008c0090002091c023854f002203ec0be812100aa0744052887301850046068800f80120014007400b8012002c11686ba8017001400486c700f600ac005801102de1a92008c009011e1b1400080050d8e01ec0158039046e1ab43f687df0cc6) (q (ReplayFast.packedGroup 2 0xc12a8036800f094c000c07d000a00240008003046e00e4003803b001e004400a8013001a1a94371866f0daa082c1c882810ba6176c26487f70bce16cc4038097013622d402d8115129a08140f983d105a10036009826102de1fbc2e987f712ca003430186c6801b1fbc2e985e70fee09f43ef86630bb6) (ReplayFast.packedGroup 0 0x2400589d1000a003c00386e30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723994 : (runProg 6 (evenMask 217) (s1723994,get4 s1723994 0) p1723994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h74 h82 h94 h100 h116 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723994 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1277 121),Z2409,Z3644⟩,⟨(R u74 (R u65 Z418 65) 74),Z1566,(R u37 Z2716 37),Z3907⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),(R u121 Z2944 121),Z3998⟩,⟨(R (R Z996 u18 18) u28 28),(R Z2217 u123 123),Z3327,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1368,Z2457,Z3721⟩,⟨Z509,Z1597,(R u120 Z2781 120),Z3937⟩,⟨Z794,(R u101 Z1939 101),(R (R u124 (R (R Z3099 u116 116) u123 123) 124) u128 128),(R Z4019 u90 90)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u100 Z2260 100),Z3385,Z4120⟩⟩,⟨⟨Z267,(R u124 Z1438 124),(R u121 Z2516 121),Z3786⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1677 1) 37),(R u120 Z2837 120),Z3954⟩,⟨(R u82 (R u65 Z840 65) 82),(R u120 Z2053 120),(R u121 Z3132 121),Z4040⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3477,Z4146⟩⟩,⟨⟨Z334,(R u94 Z1542 94),Z2610,Z3875⟩,⟨(R (R Z673 u10 10) u30 30),(R Z1788 u36 36),(R u57 Z2923 57),Z3978⟩,⟨Z945,(R (R Z2141 u10 10) u58 58),Z3237,Z4060⟩,⟨(R u120 Z1224 120),Z2358,Z3574,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2418,Z3663⟩,⟨(R u65 Z431 65),Z1572,(R u101 Z2729 101),Z3914⟩,⟨Z764,(R u101 Z1899 101),(R u124 (R u121 Z2975 121) 124),Z4002⟩,⟨(R Z1021 u116 116),Z2223,Z3334,Z4092⟩⟩,⟨⟨Z153,(R Z1389 u123 123),(R Z2482 u128 128),Z3749⟩,⟨Z526,(R u64 Z1615 64),(R u120 Z2792 120),Z3941⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),(R (R u124 (R (R Z3103 u116 116) u123 123) 124) u128 128),(R Z4024 u90 90)⟩,⟨(R u7 Z1137 7),(R u124 (R u100 Z2266 100) 124),Z3424,Z4130⟩⟩,⟨⟨Z293,Z1447,Z2537,Z3801⟩,⟨Z580,(R u101 (R u65 Z1703 65) 101),Z2858,Z3960⟩,⟨(R u65 Z853 65),(R u120 Z2057 120),(R u121 Z3142 121),Z4044⟩,⟨Z1193,Z2330,Z3515,Z4152⟩⟩,⟨⟨(R u7 Z341 7),Z1553,Z2620,Z3881⟩,⟨Z705,(R u100 Z1849 100),(R u57 Z2927 57),Z3982⟩,⟨Z958,Z2164,(R (R Z3259 u123 123) u128 128),Z4066⟩,⟨(R u120 Z1228 120),Z2368,Z3591,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2430,Z3707⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1584,(R u101 Z2745 101),Z3923⟩,⟨Z772,(R u37 Z1910 37),(R u57 Z3010 57),Z4009⟩,⟨Z1032,Z2236,Z3341,Z4101⟩⟩,⟨⟨(R Z164 u36 36),(R Z1393 u123 123),(R Z2487 u128 128),Z3762⟩,⟨Z540,(R u94 Z1634 94),Z2796,Z3945⟩,⟨Z803,(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57),(R Z4028 u90 90)⟩,⟨(R u7 Z1146 7),Z2276,Z3434,Z4134⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1528 94),Z2553,Z3841⟩,⟨Z589,Z1730,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3964⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u121 Z2093 121),(R u64 Z3160 64),Z4050⟩,⟨(R Z1205 u56 56),Z2340,Z3545,Z4160⟩⟩,⟨⟨(R u71 Z368 71),Z1557,(R (R Z2641 u116 116) u123 123),Z3899⟩,⟨(R u7 Z722 7),(R (R u100 Z1867 100) u116 116),(R u121 Z2932 121),Z3988⟩,⟨Z970,Z2193,(R u64 Z3268 64),Z4071⟩,⟨(R u57 Z1244 57),Z2372,Z3614,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1363 u28 28),Z2439,Z3713⟩,⟨Z497,Z1589,Z2770,Z3928⟩,⟨Z787,(R u101 Z1934 101),(R u57 Z3014 57),Z4015⟩,⟨(R (R Z1098 u18 18) u30 30),Z2256,Z3373,Z4116⟩⟩,⟨⟨(R Z188 u66 66),Z1428,(R u57 Z2497 57),Z3780⟩,⟨Z553,Z1649,Z2806,Z3950⟩,⟨Z807,Z2011,(R u57 Z3117 57),Z4034⟩,⟨(R u71 Z1167 71),(R u37 Z2294 37),Z3446,Z4140⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1535 94),Z2573,Z3866⟩,⟨(R Z621 u5 5),(R u100 Z1750 100),(R u57 Z2919 57),Z3972⟩,⟨Z922,Z2117,(R u94 Z3193 94),Z4056⟩,⟨(R u120 Z1217 120),Z2345,Z3568,(R u120 Z1217 120)⟩⟩,⟨⟨Z387,Z1562,Z2651,(R Z3903 u90 90)⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3992⟩,⟨Z989,Z2201,Z3319,Z4077⟩,⟨(R u57 Z1251 57),Z2382,Z3632,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1280 121),Z2411,Z3645⟩,⟨(R u74 (R u65 Z421 65) 74),Z1568,(R u37 Z2719 37),Z3908⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),(R (R u121 Z2945 121) u123 123),(R Z3999 u90 90)⟩,⟨Z1001,(R Z2219 u123 123),Z3328,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1372,Z2463,Z3722⟩,⟨Z512,Z1598,(R u120 Z2783 120),Z3938⟩,⟨Z795,(R u101 Z1940 101),(R (R u124 (R (R Z3100 u116 116) u123 123) 124) u128 128),(R Z4020 u90 90)⟩,⟨Z1129,(R u124 Z2261 124),Z3386,Z4121⟩⟩,⟨⟨(R Z269 u5 5),(R u124 Z1439 124),(R u121 Z2519 121),Z3789⟩,⟨(R (R Z572 u10 10) u28 28),(R u37 (R u1 Z1678 1) 37),(R u120 Z2839 120),Z3955⟩,⟨(R u82 (R u65 Z847 65) 82),(R u120 (R u100 Z2054 100) 120),(R u121 Z3136 121),Z4041⟩,⟨Z1182,(R u101 Z2320 101),Z3483,Z4147⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1546 94),Z2615,Z3876⟩,⟨(R (R Z675 u10 10) u30 30),(R u100 Z1799 100),(R u57 Z2924 57),Z3979⟩,⟨Z948,(R (R Z2142 u10 10) u58 58),Z3251,Z4063⟩,⟨Z1225,Z2359,Z3578,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2420,Z3665⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1579,(R u101 Z2732 101),Z3920⟩,⟨Z765,(R u101 Z1901 101),(R u121 Z2977 121),Z4004⟩,⟨Z1023,Z2224,Z3335,Z4094⟩⟩,⟨⟨Z155,(R Z1390 u123 123),(R Z2484 u128 128),Z3752⟩,⟨Z529,(R u64 Z1616 64),(R u120 Z2793 120),(R Z3942 u90 90)⟩,⟨Z800,(R u37 (R u7 Z1971 7) 37),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z4025 u90 90)⟩,⟨(R u7 Z1139 7),(R u100 Z2267 100),Z3427,Z4131⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1469 u30 30),Z2541,Z3823⟩,⟨(R u74 Z584 74),(R u101 (R u65 Z1704 65) 101),(R u120 Z2888 120),Z3961⟩,⟨(R u65 Z856 65),(R u57 Z2067 57),(R u121 Z3143 121),Z4045⟩,⟨Z1194,Z2332,Z3528,Z4153⟩⟩,⟨⟨(R u71 Z365 71),Z1554,Z2633,Z3895⟩,⟨(R u7 Z713 7),(R u100 Z1853 100),(R u57 Z2928 57),Z3983⟩,⟨Z961,Z2170,(R (R Z3260 u123 123) u128 128),Z4068⟩,⟨Z1229,Z2369,Z3608,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1341,Z2434,Z3708⟩,⟨Z493,Z1585,Z2753,Z3924⟩,⟨Z775,(R u37 Z1912 37),(R u57 Z3011 57),Z4010⟩,⟨Z1041,(R u124 Z2252 124),Z3351,Z4102⟩⟩,⟨⟨(R u100 Z185 100),Z1425,Z2488,Z3763⟩,⟨Z541,Z1637,Z2797,Z3946⟩,⟨Z804,(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57),(R Z4029 u90 90)⟩,⟨(R u71 Z1161 71),(R u37 Z2278 37),Z3437,Z4135⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1529 94),(R (R Z2563 u18 18) u58 58),Z3850⟩,⟨Z597,Z1732,(R (R u120 Z2909 120) u128 128),Z3965⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u121 Z2102 121),(R u64 Z3161 64),Z4052⟩,⟨(R u120 Z1212 120),Z2341,Z3563,Z4161⟩⟩,⟨⟨(R u71 Z369 71),Z1558,(R (R Z2642 u116 116) u123 123),Z3900⟩,⟨(R u7 Z725 7),(R (R u100 Z1868 100) u116 116),(R u121 Z2933 121),Z3989⟩,⟨Z976,Z2194,(R u64 Z3274 64),Z4072⟩,⟨(R u57 Z1245 57),Z2374,Z3615,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1364 u28 28),(R u64 Z2445 64),Z3715⟩,⟨Z499,Z1592,Z2771,Z3930⟩,⟨Z788,(R u101 Z1936 101),(R u57 Z3015 57),Z4016⟩,⟨(R (R Z1102 u18 18) u30 30),(R u124 (R u100 Z2257 100) 124),Z3380,Z4117⟩⟩,⟨⟨Z247,(R u124 Z1429 124),(R u57 Z2499 57),Z3782⟩,⟨(R (R Z567 u10 10) u28 28),(R Z1657 u128 128),(R u120 Z2833 120),Z3951⟩,⟨Z810,(R u100 Z2048 100),(R u57 Z3118 57),Z4035⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),Z3449,Z4141⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1536 94),(R Z2588 u116 116),Z3868⟩,⟨(R Z625 u5 5),(R Z1763 u66 66),(R u57 Z2920 57),Z3973⟩,⟨Z926,Z2118,(R Z3205 u128 128),Z4057⟩,⟨Z1220,Z2346,Z3569,Z1220⟩⟩,⟨⟨(R u1 Z398 1),Z1563,(R (R (R Z2668 u36 36) u56 56) u60 60),(R Z3904 u90 90)⟩,⟨(R u71 Z742 71),(R u101 Z1889 101),(R u121 Z2941 121),Z3993⟩,⟨(R (R Z991 u18 18) u28 28),Z2203,Z3321,Z4078⟩,⟨(R u57 Z1253 57),Z2388,Z3633,(R u57 Z1253 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1282 u90 90),Z2414,Z3651⟩,⟨(R u74 (R u65 Z422 65) 74),Z1569,(R u37 Z2720 37),Z3909⟩,⟨Z758,(R u101 Z1896 101),(R u124 (R u121 Z2973 121) 124),Z4000⟩,⟨Z1004,(R Z2220 u123 123),Z3331,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1373,Z2465,Z3724⟩,⟨Z519,Z1600,(R u120 Z2790 120),Z3939⟩,⟨Z797,(R u101 Z1941 101),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z4021 u90 90)⟩,⟨(R u7 Z1132 7),(R u124 (R u100 Z2263 100) 124),Z3390,Z4128⟩⟩,⟨⟨(R Z271 u5 5),(R u124 Z1440 124),(R u121 Z2525 121),Z3792⟩,⟨(R u74 Z575 74),(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z3958⟩,⟨(R u65 Z849 65),(R u100 Z2055 100),(R u121 Z3137 121),Z4042⟩,⟨Z1184,Z2325,Z3509,Z4148⟩⟩,⟨⟨(R u7 Z339 7),(R u94 (R Z1547 u90 90) 94),Z2616,Z3879⟩,⟨(R (R Z678 u10 10) u30 30),Z1817,(R u57 Z2925 57),Z3980⟩,⟨Z950,(R (R Z2143 u10 10) u58 58),Z3257,Z4064⟩,⟨(R u120 Z1226 120),Z2361,Z3579,(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2424,Z3666⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1580,(R u101 Z2738 101),Z3921⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),(R u121 Z2978 121),Z4007⟩,⟨Z1025,Z2227,Z3337,Z4099⟩⟩,⟨⟨Z158,(R Z1391 u123 123),(R Z2485 u128 128),Z3753⟩,⟨Z535,(R (R Z1627 u28 28) u30 30),(R u120 Z2794 120),Z3943⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),Z3105,(R Z4026 u90 90)⟩,⟨(R u7 Z1141 7),(R u124 Z2268 124),Z3432,Z4132⟩⟩,⟨⟨(R u71 Z319 71),(R Z1470 u30 30),Z2544,Z3830⟩,⟨(R u74 Z586 74),Z1712,(R u120 Z2889 120),(R Z3962 u90 90)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u57 Z2070 57),(R u121 Z3144 121),Z4048⟩,⟨Z1196,Z2335,Z3530,Z4156⟩⟩,⟨⟨(R u71 Z366 71),Z1555,Z2636,Z3896⟩,⟨(R u7 Z716 7),(R u100 Z1855 100),(R (R u57 Z2929 57) u58 58),Z3984⟩,⟨Z964,Z2191,(R (R Z3262 u123 123) u128 128),Z4069⟩,⟨(R u57 Z1239 57),Z2370,Z3610,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1358,Z2435,Z3710⟩,⟨Z494,Z1586,Z2760,Z3925⟩,⟨Z776,(R u101 Z1932 101),(R u57 Z3012 57),Z4011⟩,⟨(R Z1072 u69 69),(R u100 Z2254 100),Z3353,Z4114⟩⟩,⟨⟨(R u100 Z186 100),Z1426,(R u57 Z2490 57),Z3775⟩,⟨Z546,(R u94 Z1643 94),Z2799,Z3947⟩,⟨Z805,(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57),(R Z4032 u90 90)⟩,⟨(R u71 Z1163 71),(R u37 Z2285 37),Z3439,Z4138⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1530 94),(R (R Z2565 u18 18) u58 58),Z3854⟩,⟨Z602,(R Z1735 u36 36),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3966⟩,⟨Z917,(R u121 Z2106 121),(R u64 Z3172 64),Z4054⟩,⟨Z1213,Z2342,Z3564,Z4167⟩⟩,⟨⟨(R u71 Z370 71),Z1559,(R (R Z2644 u116 116) u123 123),Z3901⟩,⟨(R u71 Z736 71),(R (R u100 Z1869 100) u116 116),(R u121 Z2934 121),Z3990⟩,⟨Z977,Z2195,(R u64 Z3280 64),Z4073⟩,⟨(R u57 Z1248 57),Z2375,Z3616,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1365 u28 28),(R u64 Z2447 64),Z3716⟩,⟨Z500,Z1594,Z2773,Z3935⟩,⟨Z790,(R u101 Z1937 101),(R Z3024 u60 60),(R Z4017 u90 90)⟩,⟨(R u94 Z1111 94),(R u100 Z2258 100),Z3382,Z4118⟩⟩,⟨⟨Z261,(R u124 Z1430 124),(R u57 Z2503 57),Z3783⟩,⟨(R (R Z569 u10 10) u28 28),(R u37 (R u1 Z1666 1) 37),(R u120 Z2834 120),Z3952⟩,⟨(R u1 Z830 1),(R u120 (R u100 Z2049 100) 120),(R u57 Z3123 57),Z4037⟩,⟨(R u71 Z1172 71),(R u101 Z2310 101),Z3454,Z4142⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1540 94),Z2594,Z3873⟩,⟨Z629,Z1765,(R u57 Z2921 57),Z3974⟩,⟨Z932,(R Z2138 u58 58),Z3211,Z4058⟩,⟨(R u120 Z1221 120),Z2348,Z3570,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z410 u10 10),Z1564,Z2700,Z3905⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),(R u121 Z2942 121),Z3994⟩,⟨(R (R Z992 u18 18) u28 28),Z2205,Z3322,Z4085⟩,⟨(R u121 Z1274 121),Z2389,Z3635,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2415,Z3661⟩,⟨(R u65 Z424 65),Z1571,Z2722,Z3910⟩,⟨Z759,(R u101 Z1898 101),(R u124 (R u121 Z2974 121) 124),Z4001⟩,⟨(R u82 Z1010 82),(R Z2222 u123 123),Z3333,Z4090⟩⟩,⟨⟨Z141,Z1375,Z2468,Z3746⟩,⟨Z525,Z1606,(R u120 Z2791 120),Z3940⟩,⟨Z798,Z1957,(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z4023 u90 90)⟩,⟨(R u7 Z1135 7),(R u124 Z2265 124),Z3408,Z4129⟩⟩,⟨⟨Z287,(R Z1441 u90 90),(R u121 Z2529 121),Z3793⟩,⟨Z578,(R u101 (R u65 Z1698 65) 101),Z2850,Z3959⟩,⟨(R u65 Z851 65),(R u120 (R u100 Z2056 100) 120),(R u121 Z3138 121),Z4043⟩,⟨Z1187,Z2329,Z3512,Z4151⟩⟩,⟨⟨(R u7 Z340 7),(R u94 (R Z1552 u90 90) 94),Z2618,Z3880⟩,⟨(R u94 Z681 94),(R u100 Z1846 100),(R u57 Z2926 57),(R Z3981 u90 90)⟩,⟨Z952,Z2154,(R (R Z3258 u123 123) u128 128),Z4065⟩,⟨(R u120 Z1227 120),Z2365,Z3589,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2427,Z3670⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1583,(R u101 Z2742 101),Z3922⟩,⟨Z771,Z1905,(R u121 Z2980 121),Z4008⟩,⟨Z1028,Z2230,Z3339,Z4100⟩⟩,⟨⟨(R Z163 u36 36),(R Z1392 u123 123),(R Z2486 u128 128),Z3759⟩,⟨Z538,(R u94 Z1633 94),(R u120 Z2795 120),Z3944⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57),(R Z4027 u90 90)⟩,⟨(R u7 Z1143 7),(R u124 (R u100 Z2269 100) 124),Z3433,Z4133⟩⟩,⟨⟨(R u71 Z320 71),Z1499,Z2547,Z3833⟩,⟨(R u74 Z588 74),Z1729,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3963⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u57 Z2074 57),Z3158,Z4049⟩,⟨Z1199,Z2336,Z3531,Z4157⟩⟩,⟨⟨(R u71 Z367 71),Z1556,Z2639,Z3897⟩,⟨(R u7 Z720 7),(R (R u100 Z1865 100) u116 116),(R u121 Z2931 121),Z3986⟩,⟨Z966,Z2192,(R u64 Z3267 64),Z4070⟩,⟨(R u57 Z1242 57),Z2371,Z3613,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1362 u28 28),(R u64 Z2438 64),Z3712⟩,⟨Z496,Z1588,Z2762,Z3926⟩,⟨Z777,(R u101 Z1933 101),(R u57 Z3013 57),Z4012⟩,⟨Z1076,(R u124 Z2255 124),Z3372,Z4115⟩⟩,⟨⟨(R u100 Z187 100),(R u124 Z1427 124),(R u57 Z2493 57),Z3776⟩,⟨Z551,(R u94 Z1644 94),Z2804,Z3949⟩,⟨Z806,(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),(R Z4033 u90 90)⟩,⟨(R u71 Z1165 71),(R u37 Z2291 37),Z3443,Z4139⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1534 94),(R (R Z2566 u18 18) u58 58),Z3861⟩,⟨Z605,(R u100 Z1749 100),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3971⟩,⟨Z919,Z2112,(R (R Z3183 u30 30) u58 58),Z4055⟩,⟨(R u120 Z1215 120),Z2343,Z3566,(R u120 Z1215 120)⟩⟩,⟨⟨Z386,Z1560,(R (R Z2645 u116 116) u123 123),Z3902⟩,⟨(R u71 Z739 71),(R (R u100 Z1870 100) u116 116),(R u121 Z2939 121),Z3991⟩,⟨Z980,Z2196,Z3318,Z4074⟩,⟨(R u57 Z1250 57),Z2380,Z3620,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1366 u28 28),(R u64 Z2451 64),Z3718⟩,⟨Z503,Z1595,(R u120 Z2780 120),Z3936⟩,⟨Z791,(R u101 Z1938 101),(R u124 Z3094 124),(R Z4018 u90 90)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u124 Z2259 124),Z3384,Z4119⟩⟩,⟨⟨Z264,Z1437,(R u57 Z2506 57),Z3784⟩,⟨(R (R Z570 u10 10) u28 28),(R u37 (R u1 Z1672 1) 37),(R u120 Z2836 120),Z3953⟩,⟨(R Z833 u18 18),(R u120 Z2051 120),(R u57 Z3124 57),Z4039⟩,⟨(R u71 Z1174 71),(R u101 Z2313 101),Z3456,Z4145⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1541 94),Z2604,Z3874⟩,⟨Z652,(R Z1787 u36 36),(R u57 Z2922 57),Z3975⟩,⟨Z935,(R (R Z2140 u10 10) u58 58),(R u64 Z3215 64),Z4059⟩,⟨(R u120 Z1223 120),Z2353,Z3572,(R u120 Z1223 120)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1565,(R u37 Z2710 37),Z3906⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),(R u121 Z2943 121),Z3997⟩,⟨(R (R Z994 u18 18) u28 28),Z2214,Z3324,Z4086⟩,⟨(R u121 Z1276 121),Z2406,Z3641,(R u121 Z1276 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723994 ok1723994)
