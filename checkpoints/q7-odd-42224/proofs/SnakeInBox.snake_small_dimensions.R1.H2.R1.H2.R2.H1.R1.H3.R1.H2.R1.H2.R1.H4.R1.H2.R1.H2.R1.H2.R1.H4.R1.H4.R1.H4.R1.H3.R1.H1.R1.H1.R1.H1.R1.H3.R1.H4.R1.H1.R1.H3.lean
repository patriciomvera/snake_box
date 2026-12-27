import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136351656640566) (lf 286725) (lf 286725)) (lf 15369347237) (lf 1958095) (lf 3178765)) (node (node (lf 385031) (lf 15034081376) (lf 385031) (lf 385031)) (lf 12819226791) (lf 9150593986187843141784) (lf 3195205)) (node (lf 47832447000599) (lf 94905178124557991190806554) (lf 13208364209916567142438) (lf 3441009)) (node (lf 2080595991) (lf 55531042054213) (lf 1657386792662138960) (lf 85772107743256))) (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 11879637157) (lf 1080987069898670280) (lf 3473689)) (node (node (lf 3288473609) (lf 136353669906516) (lf 3288473609) (lf 3288473609)) (lf 132504104607919) (lf 53332690034775) (lf 3342673)) (node (lf 18143619768341) (lf 35738356211759) (lf 128108608659657) (lf 3187075)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 2040023) (lf 136349643374616))) (node (node (node (lf 7231862348606289805445) (lf 1695939) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736874783114616866) (lf 14564368581) (lf 3309867)) (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 1585320401457250336) (lf 3244383)) (node (lf 972865490711134356) (lf 106115691372719) (lf 1925227) (lf 11543085063)) (node (lf 123705863954585) (lf 114912455614601) (lf 8523833451) (lf 131951865233436))) (node (node (node (lf 10268778629) (lf 17047249022) (lf 10268778629) (lf 10268778629)) (lf 1433647) (lf 136903762043081) (lf 3522871)) (node (lf 5704458261) (lf 105015642742935) (lf 1603338648727339044) (lf 3539301)) (node (lf 981871590655615122) (lf 106115624206496) (lf 69826572574827) (lf 14227767303)) (node (lf 2886000675) (lf 1794255) (lf 3227907) (lf 131952938975276)))) (node (node (node (node (lf 548899) (lf 13087752250) (lf 548899) (lf 548899)) (lf 30239724199971) (lf 62128917192781) (lf 3244303)) (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 6376087579) (lf 3260743)) (node (lf 84023517438318590189256710) (lf 104466155389082) (lf 1908841) (lf 3391859)) (node (lf 6375858207) (lf 97926681079912863791333380) (lf 16175194321) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 15637815463) (lf 5839167571) (lf 3195163)) (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 69825498701855) (lf 3473749)) (node (lf 10330428900450345598984) (lf 69823350956063) (lf 16712016103) (lf 3416479)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 2089143) (lf 102265050841116))) (node (node (node (lf 319495) (lf 14362894422) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 1761367) (lf 3211569)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 466965) (lf 1013431976446263456) (lf 3375457)) (node (lf 1269787) (lf 140200686117023) (lf 13355992209000575549482) (lf 12482723847)) (node (lf 123705863938201) (lf 128107668971721) (lf 2089087) (lf 102266124582956))) (node (node (node (lf 110511187435657) (lf 117661166649416) (lf 110511187435657) (lf 110511187435657)) (lf 4228243499) (lf 136904298930389) (lf 3326269)) (node (lf 117108257235091) (lf 104465886920854) (lf 15638241445) (lf 3457383)) (node (lf 2214830101) (lf 106115624206496) (lf 69826572574767) (lf 15033171975)) (node (lf 11476983971) (lf 1925339) (lf 3326211) (lf 105565330604086)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 10847144907794593103878) (lf 62127843385361) (lf 3358995)) (node (node (lf 1433759) (lf 16644694136) (lf 1433759) (lf 1433759)) (lf 62125695672337) (lf 1843419) (lf 3457353)) (node (lf 118207768879251) (lf 483373) (lf 66528037642343) (lf 3252619)) (node (lf 12819112095) (lf 125908377182341) (lf 1007699) (lf 10201194520))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 96768164659336) (lf 5839151123) (lf 3522847)) (node (node (lf 11879456905) (lf 125359358771296) (lf 11879456905) (lf 11879456905)) (lf 16174686353) (lf 105785658228184424664121374) (lf 3408215)) (node (lf 88520954929289) (lf 69823216705567) (lf 136904835899593) (lf 3441023)) (node (lf 53328528744465) (lf 40136939708425) (lf 2039929) (lf 109961632350236))) (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 1540278906820018198) (lf 3473717)) (node (lf 1677893651) (lf 34638441930775) (lf 7181492323) (lf 3490145)) (node (lf 10404369013426501148690) (lf 140200551866543) (lf 1925349) (lf 1597447)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 1720444884832075838) (lf 109962706092076))) (node (node (node (lf 1155085) (lf 131954818023496) (lf 1155085) (lf 1155085)) (lf 91277957943850287122169894) (lf 136903762026649) (lf 3375425)) (node (lf 117108525670533) (lf 35737953558553) (lf 57731273482311) (lf 3359083)) (node (lf 10537361549) (lf 581699) (lf 110620845065368920025317422) (lf 15435874311)) (node (lf 6778298403) (lf 1695823) (lf 3514795) (lf 12214460470)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 12282355879) (lf 132506252353737) (lf 3326231)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 1843357) (lf 3244363)) (node (lf 100615985488019) (lf 368669) (lf 62129454227529) (lf 3449251)) (node (lf 1318945) (lf 1026937276495052932) (lf 679987) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 127555161342088) (lf 186922681647124) (lf 3211559)) (node (node (lf 14027202705) (lf 139653010145376) (lf 14027202705) (lf 14027202705)) (lf 417827) (lf 1843297) (lf 3539287)) (node (lf 119307280490633) (lf 106115691405495) (lf 16712081641) (lf 10200743943)) (node (lf 87046201075363972919820304) (lf 12101424440460528091144) (lf 206716307046456) (lf 117658213859356))) (node (node (node (lf 9739988966106397196292) (lf 16107724912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686315) (lf 119311441764505) (lf 3408183)) (node (lf 1946361877) (lf 11437260579666835947542) (lf 57731139264549) (lf 3391845)) (node (lf 102815008776339) (lf 9371806279240076607646) (lf 1876141) (lf 13422878792)) (node (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 140203706269886) (lf 117659287601196))) (node (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 136903761928345) (lf 3506497)) (node (lf 1237015) (lf 8120705081) (lf 61029808136231) (lf 3309935)) (node (lf 720662262378037388) (lf 1630403) (lf 9372022478413690945710) (lf 16643981319)) (node (lf 10773348923200854310916) (lf 909391) (lf 3211529) (lf 123157516910646))))) (node (node (node (node (node (lf 548869) (lf 139650191573046) (lf 548869) (lf 548869)) (lf 15369281669) (lf 1712209) (lf 3244301)) (node (node (lf 9961593105864873607174) (lf 15301640271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 9150593986187708924056) (lf 3227973)) (node (lf 47832446984211) (lf 105015911211163) (lf 15638257831) (lf 3457393)) (node (lf 6375596059) (lf 55531042086981) (lf 1657386792662138928) (lf 94568200896536))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 11208532105) (lf 1008921229322158224) (lf 3490073)) (node (node (lf 5435957257) (lf 139652204838996) (lf 5435957257) (lf 5435957257)) (lf 12953460909) (lf 69825498701915) (lf 3375445)) (node (lf 31338296188951) (lf 35738356211743) (lf 15638257893) (lf 3219847)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 2039991) (lf 139648178307096))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 14564368533) (lf 3522861)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 417829) (lf 193520556703776) (lf 3277151)) (node (lf 972861642219094152) (lf 106115691372703) (lf 7449960547) (lf 11543830572)) (node (lf 123708011454623) (lf 128107132035269) (lf 8523833435) (lf 136349911810076))) (node (node (node (lf 110511187370117) (lf 13422420040) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 119311441666201) (lf 3359035)) (node (lf 5704491029) (lf 12819292327) (lf 13134550210374361710628) (lf 3359079)) (node (lf 981886983952621714) (lf 12953567408) (lf 62129856929839) (lf 14228185172)) (node (lf 6644097059) (lf 1925327) (lf 3252619) (lf 136350985551916)))) (node (node (node (node (lf 9518817198302440767492) (lf 109963645616186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 53331750395921) (lf 3260687)) (node (node (lf 1695889) (lf 16107044943) (lf 1695889) (lf 1695889)) (lf 62125695688749) (lf 12765696389844703002650) (lf 3342663)) (node (lf 84023517546408279781031942) (lf 12550750362) (lf 62129454243941) (lf 3424627)) (node (lf 86441664369572614550798358) (lf 125908377215173) (lf 16174948529) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 11879620745) (lf 6107603027) (lf 3244315)) (node (node (lf 9731940489) (lf 131955757547606) (lf 9731940489) (lf 9731940489)) (lf 132504104607917) (lf 69825364451415) (lf 3490133)) (node (lf 10330428900450345582600) (lf 34638576148511) (lf 15638257865) (lf 3359103)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 1892567) (lf 105563585773596))) (node (node (node (lf 581639) (lf 15033172035) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 52232641372183) (lf 3309873)) (node (node (lf 10403111059) (lf 139654083887216) (lf 10403111059) (lf 10403111059)) (lf 303125) (lf 6913040483) (lf 3408225)) (node (lf 10404224882845128286226) (lf 105015911309487) (lf 1958123) (lf 12483354682)) (node (lf 106113677893777) (lf 119311039013001) (lf 69827243663423) (lf 105564659515436))) (node (node (node (lf 13490069641) (lf 123158724870216) (lf 13490069641) (lf 13490069641)) (lf 4228243495) (lf 123709622493337) (lf 3277119)) (node (lf 86321931657349) (lf 4362543159) (lf 15369543845) (lf 3506535)) (node (lf 10477894764999764770828) (lf 12953452704) (lf 69826438324327) (lf 15033491552)) (node (lf 93469629776035) (lf 128657491869890) (lf 3350935) (lf 12214362166)))) (node (node (node (node (lf 1597573) (lf 117660227125306) (lf 1597573) (lf 1597573)) (lf 11745419427) (lf 62128917192721) (lf 3211543)) (node (node (lf 1695903) (lf 17046683727) (lf 1695903) (lf 1695903)) (lf 62126769446929) (lf 1794261) (lf 3490121)) (node (lf 100615985504407) (lf 483357) (lf 62129454243913) (lf 3375481)) (node (lf 14966595743) (lf 1026937276696404162) (lf 1007667) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 127555161342116) (lf 1744981) (lf 3178785)) (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 105785658223678075989245982) (lf 3424599)) (node (lf 119307817394327) (lf 69823216672815) (lf 16712016101) (lf 3473791)) (node (lf 53330676293657) (lf 44535120453641) (lf 25233924200) (lf 10469629980))) (node (node (node (lf 1630343) (lf 15435874371) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 1540282755446259734) (lf 3506485)) (node (lf 46730922074131) (lf 34638307680279) (lf 6913024035) (lf 3514795)) (node (lf 102815008792731) (lf 140200551866527) (lf 1925293) (lf 1105987)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 1720444884831944766) (lf 11543371820))) (node (node (node (lf 9887797112474236461060) (lf 136352864600136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702699) (lf 136904298930377) (lf 3408193)) (node (lf 954848893111279762) (lf 66524816023607) (lf 61029942616135) (lf 3391851)) (node (lf 10805813397) (lf 680003) (lf 132507192058031) (lf 15436144742)) (node (lf 3020201989) (lf 663631) (lf 3547567) (lf 13893025846)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 123709085524113) (lf 3375385)) (node (node (lf 1140957193) (lf 125358553464916) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 1745053) (lf 3293515)) (node (lf 7895918115861830975622) (lf 1423172670513840156) (lf 66527500738633) (lf 3473785)) (node (lf 18144022470681) (lf 1630279) (lf 1666398938913718322) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 127555161325704) (lf 1531270608053633044) (lf 3227943)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417811) (lf 53332689952801) (lf 3359067)) (node (lf 119307817394313) (lf 106115691405487) (lf 16175145161) (lf 10201653272)) (node (lf 88521357631641) (lf 12101532526851584983048) (lf 206716307046456) (lf 123155772080156))) (node (node (node (lf 9740205138888510980100) (lf 16643981379) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11611234469) (lf 123709622509769) (lf 3424567)) (node (lf 46731190542357) (lf 11437233557518980268054) (lf 55531981545509) (lf 3424613)) (node (lf 120407194820755) (lf 1581121) (lf 131957100675244) (lf 1695751)) (node (lf 1335331) (lf 745549) (lf 3162371) (lf 123156845821996))) (node (node (node (lf 85771571798148) (lf 14362001487) (lf 85771571798148) (lf 85771571798148)) (lf 11745452199) (lf 9150593986187843240136) (lf 3522881)) (node (lf 17044108140563) (lf 8120639513) (lf 13208364209916567371846) (lf 3342703)) (node (lf 2214846487) (lf 1613893) (lf 1974385) (lf 16644104312)) (node (lf 11611185315) (lf 1712335) (lf 3227913) (lf 125356540198966))))) (node (node (node (node (node (lf 286727) (lf 105565599039546) (lf 286727) (lf 286727)) (lf 1026915284114751620) (lf 53331750395977) (lf 3162383)) (node (node (lf 1187975) (lf 15302516836) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 1794139) (lf 3211591)) (node (lf 47832447049751) (lf 12752216234) (lf 131407143297191) (lf 3482023)) (node (lf 4228112407) (lf 55531042021381) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 15637733541) (lf 1080978823360086160) (lf 3522841)) (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 69825498701911) (lf 3391829)) (node (lf 10330428900450345598996) (lf 69823350956087) (lf 132506789404873) (lf 3244411)) (node (lf 18143888220177) (lf 127008023060679) (lf 2089191) (lf 94568469331996))) (node (node (node (lf 73735) (lf 14228676692) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 14295802005) (lf 3457327)) (node (node (lf 82814444134824463330082835) (lf 136354877866086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417813) (lf 15101272225) (lf 3318163)) (node (lf 972865490711134344) (lf 140200686117047) (lf 8255299691) (lf 12214255623)) (node (lf 88521223381137) (lf 128107668906181) (lf 8523833403) (lf 139648446742556))) (node (node (node (lf 13490004101) (lf 13893173320) (lf 13490004101) (lf 13490004101)) (lf 4228259887) (lf 136903762043033) (lf 3178813)) (node (lf 5704425477) (lf 12819292311) (lf 1603336999258325028) (lf 3408231)) (node (lf 1286173) (lf 12953567392) (lf 69826572574823) (lf 14362001415)) (node (lf 11208532131) (lf 1794243) (lf 3260675) (lf 139649520484396)))) (node (node (node (node (lf 1106053) (lf 12482895930) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 62128917192777) (lf 3293455)) (node (node (lf 1302663) (lf 16107823216) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 1827035) (lf 3375433)) (node (lf 87421443301523) (lf 104466155389082) (lf 66527500755045) (lf 3473779)) (node (lf 10805829787) (lf 117111478853765) (lf 1085498367650955440) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 15637815461) (lf 5704933395) (lf 3277083)) (node (node (lf 10805715085) (lf 136353804124246) (lf 10805715085) (lf 10805715085)) (lf 12953460881) (lf 69825364418591) (lf 3539285)) (node (lf 88520954929301) (lf 69823216705591) (lf 136905372803301) (lf 3383707)) (node (lf 53330676293661) (lf 1646665) (lf 1892535) (lf 10469531676))) (node (node (node (lf 1122439) (lf 15033983072) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 1540282755446358086) (lf 3375413)) (node (node (lf 84672462880915) (lf 139654620758136) (lf 84672462880915) (lf 84672462880915)) (lf 1387139474911428628) (lf 7181475939) (lf 3440993)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 1925291) (lf 12885426183)) (node (lf 123708011454621) (lf 128107668906121) (lf 69826438225983) (lf 11543273516))) (node (node (node (lf 13490135177) (lf 125357748158536) (lf 13490135177) (lf 13490135177)) (lf 7449468967) (lf 136903762026697) (lf 3326271)) (node (lf 117108525703317) (lf 3825655833) (lf 127558718357668) (lf 3539303)) (node (lf 10805813403) (lf 1597507) (lf 69826438324271) (lf 15301640199)) (node (lf 1351717) (lf 5436448837) (lf 3416479) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 12282290339) (lf 101553310987325458780586000) (lf 3227927)) (node (node (lf 1695919) (lf 17047347326) (lf 1695919) (lf 1695919)) (lf 11215908654132681342992) (lf 1794205) (lf 3162443)) (node (lf 118208171548823) (lf 532525) (lf 66527500755017) (lf 3408249)) (node (lf 10671579287) (lf 954873085387358340) (lf 811091) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 131954281152576) (lf 10000375941) (lf 10000375941)) (lf 1044931881714614408) (lf 46734814781461) (lf 3277089)) (node (node (lf 11879587985) (lf 131956428636256) (lf 11879587985) (lf 11879587985)) (lf 450611) (lf 9371954918371161129118) (lf 3473751)) (node (lf 119307280507017) (lf 69823216672799) (lf 15638241481) (lf 3506559)) (node (lf 53330676293649) (lf 44535120437257) (lf 206716307046456) (lf 13892812828))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 999917878962077846) (lf 3522869)) (node (lf 46731190509587) (lf 34638307581975) (lf 1876069) (lf 3539297)) (node (lf 102814874558611) (lf 9371810785588751483038) (lf 1974501) (lf 1597575)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 1720444884026638398) (lf 13892943916))) (node (node (node (lf 86321394720901) (lf 139651399532616) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 123709622395033) (lf 3440961)) (node (lf 954848892909928580) (lf 66524279136281) (lf 57731273252903) (lf 3211631)) (node (lf 10805813389) (lf 811075) (lf 8855513644349823500462) (lf 16107044871)) (node (lf 6778363941) (lf 647239) (lf 3383707) (lf 116560447045686)))) (node (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (lf 15503646887) (lf 132505178546321) (lf 3408153)) (node (node (lf 5435957261) (lf 126458065109076) (lf 5435957261) (lf 5435957261)) (lf 12953460911) (lf 123159933780124) (lf 3342667)) (node (lf 7896026205551422750854) (lf 1564735) (lf 66528037642313) (lf 3506553)) (node (lf 53328528793629) (lf 56630687899719) (lf 2089209) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 1695811) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 1531270608053633044) (lf 3309863)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 193520556818512) (lf 3162463)) (node (lf 720660063086346376) (lf 106115691405471) (lf 16712016073) (lf 10469212167)) (node (lf 106113677910173) (lf 12101532530700077023240) (lf 16712016089) (lf 125354795368476))) (node (node (node (lf 84122371432581) (lf 16644595832) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 136904298930391) (lf 3473719)) (node (lf 1677893637) (lf 11437260579666835849238) (lf 57731139018789) (lf 3457381)) (node (lf 120409073901723) (lf 4362592289) (lf 1957999) (lf 1105999)) (node (lf 2617548835) (lf 876621) (lf 3187075) (lf 125355869110316))) (node (node (node (lf 94567664820356) (lf 14362992726) (lf 94567664820356) (lf 94567664820356)) (lf 12819226795) (lf 8265118743802991411352) (lf 3547567)) (node (lf 30238247673875) (lf 1531963) (lf 13208364209916567371814) (lf 3375473)) (node (lf 4228128799) (lf 46734412161093) (lf 62129856716849) (lf 17046683655)) (node (lf 15369281699) (lf 1695943) (lf 3293449) (lf 126456051843126))))) (node (node (node (node (node (lf 286739) (lf 12482797626) (lf 286739) (lf 286739)) (lf 1368103) (lf 62127843418185) (lf 3211535)) (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 8255168603) (lf 3227975)) (node (lf 84022336846697872777953286) (lf 12752216218) (lf 1071984270166769830) (lf 3359091)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 1657386792259289136) (lf 102264782405656))) (node (node (node (lf 4630585349) (lf 12885549120) (lf 4630585349) (lf 4630585349)) (lf 11879637129) (lf 1080987069898670224) (lf 3162395)) (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (lf 16174686381) (lf 53332690001951) (lf 3424597)) (node (lf 10330428896601853558792) (lf 69823350956079) (lf 16175145191) (lf 3277179)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 2089175) (lf 100066027552796))) (node (node (node (lf 188423) (lf 14362001475) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 118761551593620) (lf 3178801)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 3422855189) (lf 123709622460577) (lf 3342687)) (node (lf 972865490711117960) (lf 140200686117039) (lf 7449960491) (lf 12214919222)) (node (lf 106113677893785) (lf 119310502109321) (lf 13946306040904549089338) (lf 100067101294636))) (node (node (node (lf 10268844169) (lf 116561655005256) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 123709622493385) (lf 3244349)) (node (lf 86321931657363) (lf 12282290327) (lf 1603338648727093284) (lf 3424615)) (node (lf 18143888236565) (lf 106115624206496) (lf 62129856897071) (lf 14362402902)) (node (lf 11476967587) (lf 1925315) (lf 3293443) (lf 102266795671606)))) (node (node (node (node (lf 1204357) (lf 13893058618) (lf 1204357) (lf 1204357)) (lf 10846928735012479320070) (lf 53331750363153) (lf 3326223)) (node (node (lf 1433735) (lf 16643981391) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 1794203) (lf 3408201)) (node (lf 100615582834835) (lf 532539) (lf 57731273498697) (lf 3506547)) (node (lf 10805829783) (lf 125907571875973) (lf 1007715) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 15637815433) (lf 6107619411) (lf 3522845)) (node (node (lf 10805715081) (lf 139652339056726) (lf 10805715081) (lf 10805715081)) (lf 16174817457) (lf 105784551419033653416149022) (lf 3359063)) (node (lf 84122774184073) (lf 69823216705583) (lf 16175145189) (lf 3408255)) (node (lf 35736342700049) (lf 44535120453701) (lf 1761463) (lf 13087506460))) (node (node (node (lf 1237127) (lf 15301640259) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 1540282755446358038) (lf 3391797)) (node (lf 1220629) (lf 1499191) (lf 6778806307) (lf 3473761)) (node (lf 10404369013426501156891) (lf 140200551866551) (lf 1974507) (lf 12886007872)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 1720444884832075870) (lf 13087637548))) (node (node (node (lf 7379382255801213173892) (lf 126457259802696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 119311307448473) (lf 3350935)) (node (lf 117108257235077) (lf 8120639543) (lf 1892455) (lf 3211625)) (node (lf 10537361557) (lf 565315) (lf 69826438291503) (lf 15301927012)) (node (lf 3020202019) (lf 5167947789) (lf 3449251) (lf 109963377180726)))) (node (node (node (node (lf 1335431) (lf 125356808634426) (lf 1335431) (lf 1335431)) (lf 15503515811) (lf 101553901283135817486237712) (lf 3277079)) (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795126800) (lf 1843413) (lf 3195211)) (node (lf 118209782161559) (lf 532509) (lf 66528037642341) (lf 3424633)) (node (lf 12819095707) (lf 1026930679425286276) (lf 811059) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 136352327729216) (lf 11074117765) (lf 11074117765)) (lf 127554490237064) (lf 186922681647172) (lf 3309861)) (node (node (lf 14027071633) (lf 136354475212896) (lf 14027071633) (lf 14027071633)) (lf 483379) (lf 9371950412022486253726) (lf 3490135)) (node (lf 88520954912905) (lf 96111964126363120197550110) (lf 136905372803273) (lf 3539327)) (node (lf 87045020344130017658339344) (lf 12101532530700077023300) (lf 25233924152) (lf 116558702215196))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 11068262641749675245580) (lf 119311441764553) (lf 3359031)) (node (lf 5704425491) (lf 11437260579666835947558) (lf 57731139264581) (lf 3375461)) (node (lf 120409073885339) (lf 9371810785588483047582) (lf 1974445) (lf 13422362631)) (node (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 14093884496544365527102) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 136904298930329) (lf 3473729)) (node (lf 954848893111279748) (lf 4362543129) (lf 61029808365639) (lf 3285391)) (node (lf 10537312397) (lf 1614019) (lf 9372026984762365821102) (lf 16107233392)) (node (lf 6778298373) (lf 778319) (lf 3178761) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 139650460008506) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 132506252353681) (lf 3424537)) (node (node (lf 2214731785) (lf 131955623329876) (lf 2214731785) (lf 2214731785)) (lf 16174686383) (lf 1826911) (lf 3178833)) (node (lf 1253401) (lf 69823350956091) (lf 13282160193960349040712) (lf 3539321)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 2040039) (lf 131951596797976))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 10994520702001000833058) (lf 186922681532436) (lf 3244331)) (node (node (lf 1543675923) (lf 136354743648356) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 193520556818464) (lf 3211615)) (node (lf 7969714099905612644488) (lf 140200686117051) (lf 9150666052579048063176) (lf 10470088732)) (node (lf 106113677910169) (lf 12101532530700077006856) (lf 16712007896) (lf 126454307012636))) (node (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (lf 792728653582860428) (lf 123709622509721) (lf 3506487)) (node (lf 46730922074117) (lf 11437260579116744491030) (lf 1603338648727339076) (lf 3506533)) (node (lf 120409073868947) (lf 11806208975238511067168) (lf 62129856929895) (lf 1695879)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 3195139) (lf 126455380754476))) (node (node (node (lf 94568470126724) (lf 15033172047) (lf 94568470126724) (lf 94568470126724)) (lf 16040452267) (lf 9150593986187843240088) (lf 3178821)) (node (lf 30238650343447) (lf 4228341787) (lf 13208337187768711561254) (lf 3408241)) (node (lf 6375612447) (lf 55530505183301) (lf 62129454063665) (lf 17046757502)) (node (lf 11611185285) (lf 1827023) (lf 3326217) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146c2dc4a61886a10da319c6330105297e25e83af089906de04181b70c671814390863294bb0224043835894b7159440c4a5987fe0fec264466b8cd6020a305c6f70c15295e247830694ab205440f84a51025240620e890094a701dc0bc4a5185de0bec3c24a4f83fe08ea1ccc377073129360cc8366942b10a450a85b6886b165421a84e2949710a421c4a49807603d2523c0f90279291608b846300da0512521c5110b6529060368146947f0d0c1a08096947b0ab44a74a3b822e051251cc6af0e2528de03380ba946b038c4f54a3388020fec2c64a3188521142517c40d0b0d28b6036847a94571d2c04b4a2988522752513c1fb048a097a512c24503d5288e158806b0471288621784a10899176e39085db00151a0e3888682943f098c2c14a1d85de1fa250dc5170b65286607080e3036d285e03682388e2f161438b87190e0117ee38885fa942b24d421b4a1385460d8a09bc0af005e04dc0374a11921210e2507c5390b7d28361c088c08d3b1a741ef4a0b856a0b6a504c3150fc9281e20783bc928f10342dd89470e2d281617d80e10255280e214838108761b7426f4a0180da0f52268c4d109a6239a4ffc591087127f607f80fd11e527ee15a82cc93c70e044f146a5881a0efa327c64f0d4a27e61668599087127de08082d893eb14cc27649f385520a6c04b4647852a191c04146258352130a30fc7190c3d17ce2f986248c0f181c04149f1873a27be26584fa91c307d44b245f58bea040447046578cae17d4139c7130b6d0946139825093db165427049eb885216e44f4c9350871279e20684c28d331a641ef490b92161a924f2c429086d278e26584de93c30e0428c84e693bf06cc09241638196058a4eec0e313b124fe49f84e293b70e044a249d9870210fa4ebc30f103d2756070843a93a70c4c40f49d1826208c20b1c19502c5273e2dd81250e3a188e3698622939b0e3c27649cb808e012416d46af8e5a1aba4e4c339060d271e0e782ad06d119ae30586f70cd527162998203046d064e0c989c3816a025a290c38b0a4213b24e0c203072213b214fc29f012d1a56077844680c7018c1c683d485670acc15080968bbb177434a83de937f159425285d4937b132c27049bb85b20b5c081820d041623ca4dcc7230bbd15de14984130b0d09fe2a58577050a09fc18249b78142027c1af49b58852113a4d9c3bb01460eda4d8c207043a23144d7c4cb09f926b62c985d284f30a0c13c82388d4f1c643534995854626524d5c32d05b126a60e9836a839311d40e4499f933e264c04b499f8486267a4d3c29d06c226961408238934715942c049a18d2e0f7a4cfc34b06092676295883293371f9c18887c693330d441a98096932f20c42aa8834932b07ec11841c9839204fa4c9c153069a0c1a4c8c2ef0b6d257619d895c931f12942e94977831a0c1c185819112ed263614c8096931708641a582e8931314f44a8498783f60c643f1498586321f2a476c8ed0f49260e18a830f0f9126061b2897f868e0d2404b497d8472079411d497b853e08e24bcc2a7040208ea4bbc27d012d25d60fe823692e71c042f7c5ef0e2e16ca4b8c4770b7d1a2637b8688926724cc4b2496f8b3e16841d5496d86d606441b1496b871613b24b4c2b505de23ee47d82cc92cf0ad417782cc92cb132c28684e292c7074c23b814492c3007c4afc37706f20f524aec33d012d1b7636e87050d51255e10c895692b7085417446d98996138c2f6c6d90bda1c542d9495984ee064404b495786820ba24aac29d043208e24a9c3fb07fa0f5a4a8c4790b7d18be2f9862e91c7238c36c494f853a025a37fc6ff129b1ca436c493d927a10fa4a5c23b04720794102494987320f524a3c4c30bde1b324a2c429087524ce36c85ed0e2a24ca47cc5ef0e2e16da33dc51706be23e433d49438a2e16d24a0c6130c531c8c314493f8b2a10ea48cc9190d4924f649a85b8927724ec15182a7106924ee3e582af0fc1240e48186d8927311bc0748142926f0a8c118493591d61c52499c50d0b692116422801e926314442da492f8ec621e404b46db8e321b6a404c8090e96007a496c2af047124ae23c8463115924a6157858c924f14cc2df49258b9e248e39586c892430cb42e9491f824a247632b872d0c35159e2b3855f1237020c1ef86070e461a5a476c55311d91b4636986d092331ca436549178e561bf2373c7190dcd19862f98660922b06b425f472b8e5a1caa489c7190e2d244625284be921f1cc432dc7190cb5243639886b38e321aca32ac5f30ca9242e394861c921317c4329490783da08ea383c7070b352416041805b0c0a1c842fb460f8d1617ae04185eb0c1d240e2f687150b69240603b80ba91ff07a410f48fd8386075404b48fb8caa23e62dc85f30e3d23de1bd843a8d57119443445f18be21aaa371c72d0dc523d6396865691e7002c04185df0e46181a2f1c00b0bc3178c2f048f18e0a1b72477c5f30cf523b624983ea91d71ca435248e98706239e00583df0bc21c4434c48e5883e0ac42c645e9801617ac2f448e38e521c52470c65705b1237e394864e8c8f1814390864691bb202c40b8811070210da1f3c3e7003d236e080845091b308342b384fc91af0414253832311ab113c2cc82d891a7102426148d191a222ec28888bc91a3145c28688c2919f1d1c3a782f30ef5) (q (ReplayFast.packedGroup 6 0x3ec4e7472d90f21cb2571cadf12812b862ab8adc95bf155456ec88d003a004c00d801e9283221400e801312812b3e2ab8ace95b71f842aa87dc95b30cd4199860695af06ac2614a118b0e284420986068ac7177c2f186070ac61a6256acabb057a1faa022c047008a04a2569c3f307f21612568c3ed087d2b3e2ac88bc82b31a742ee85e90cfe0b040ac8388959b0fcc1fb84c09597102425e4ac99546182c3618a4b095d2b1e2ef8638958b0dcc1b7843a9587177c35f84ae833f067c0c38124891710ac251848a958310a421689b99372042a54fc5c5030e2a7a55fc60711fe177a319c17d02fe174a0dcc63303712af61fc83f70b9d2aee1b983750e0d2ae62e284a9153d28462c385830812284255bc5c5065e15a42e84ab5954e139c1c186bc956718443984ab1863e174a557c31f15052ab61a182b2955715942e74aa9898215f42ea4aa7899a1382552c0f902492a8e2158438954315842c14a9f8662174a396c0130e592a761b58365068627ca54cca9911512a6e2d187c691db20a44764a9988522a1a424c01310912a5e2ce85a310052a560238045024d2a4e343878d073e0b3427d869b0ca12a4619383290bcd2a3e2e2831f131d15d62a58574951b1fcc00e801300361c32545c6af0c352a2637f8582950f036c21c4a858b8a263a541c5c513f92a062e7890d089929fe1c084e2880b103c202895e94fb1b442614a118ac21af24fec5650ba126862f38687074125be2148a10909b004c4264845802621124afc4a30952246a062c42d01fa0312428c7d5002621424a0c01b0ded23fe216843891db007400d80130e15218601b870e8df3020c37c85708c431a44310485d8812246a42cc49f0736115242ac00b0c820902428c01b003a1bc2061c0c3029a2504084484d803a006c4044849803a006c381472d803a1cb22f0c4890bc1211600e801b0e1d183e1fa860f074521062cf85a1115120fe1ca84ec90770654065811c90470db436288f28fdb09140fd821503d50436074810f021a04f44c58067012d1f3e1518360875311542d583a88f5f01a420e80ba8f1b0ae415d85e28e7f1cfc183476380be02ea0acc4cf0e0d0436086815901991d7e247830a8eab0ad416c4751856a0b5a39fc15f07c91cb600d87248e531ed44764727811a257a00fc777003d1c663b587188e231cec388470f8ef61c3a386c7470e191c2e3a7870a8e4b1d8c42247098ece1c22382c7730e091c0e39f87028def1dbc37b46f38efe1bca378c7430de11ba63ac86e887d71d7c1f546c58eba1b12337c0430cdd0de6029837886db1d4c1b6472387fa25ba390c05111fd0eae1fe83aa874f0ff41d343a987fa0ea2369c75f0da50e8e1fa83a287430fd41d0439f87ea0e7a1d1c37107450e861b883a0873f0dc41cf43eb8eaa0faa00ec01d07d5004e00983ea8037006c1f5401f90b2007a38cc84d003d1c463c6801e8e1f217400f470d8fda007a385c823003d1c26424801e8e0b215400f47038f5e007a37bc851003d1bce430801e8de31f3c00f46e99076007a369c841003d1b1641f801e8cdf1d4400f43e587ca007a1bcc379003d0db61b6801e86ef0ddc00f466d8cde19b2334c66f0cd1186633786188bff19bc2ff43df8d8a0f7a041c6c50105002e362800a8bfb1b142fe45e58dee179231dc7110c75185638886148d0f1c4434346bd8e4626822efc7230bbd1a0639186808c0b1c8430246278e42189a33ec7210d79062e33e818a8c8719f432146118e321842306c7290c19182639486088d6f1b4c35b46938da61a4a138c70504e11aee38287028d371c1437446918e0a1a422a4c72d0a91122e396848a818b1cb406245c78e4e171a322c7250b8d166e386859a8c631c3c2cd46118e16166a306c7090b35152637885488c131bcc2a4448b8d76122a1efc69b07bd09c63228270831718c40c540c58c220312041c60d0105181630280828bcf1824041400b8bce002a2f2c5e5001525de02389fc91db1ebc476469787f21a5a268c37509a1251e28e894684ff100413f495f812625da4a4c95f129124160228904944714ec511406388de018a4dec50d137926ae15e89aa92f314bc4bc420f8092083a083c047020d08460248210882f0fcc20b438986de0e222b8c3f90ae112ce1fb84b2895f0fdc25744b187ee12c21c3c36f070d016e022805a80b3011402c43a380960e8a1d0c04b07410e7e025839e882b0fcc20a410b808e042a084c0470211064e1ff819292df0de44b7439586ee0e52037c04d00dd10961fd842488470fec211442787f6109a210c3fb0841046e027811a823b013c08e48ff84f623fa2bac4010ae9087e028821e896b0ffc25a439386ee0e4a1cbc377072d12de1ff84b687570de41d543a786f20e9a2bcc4010af10ea61bc83a8826f013409b4a7b8aca26ba53cc34506d129de2148101089d28061d28a0094eb185c305c60b010526e600589b90c2519ae33583368bbf177c0054a738152191a4acc71b11e2139a331c72d0cc502d605a8958931b0a944c64a7180da2092537c5150b651c1e396870694db0914182490180d2240237ac37b086d17860a6800b0bc218aa34bc3df0ae21a5c39186f494d71cac389403580ce28dc0a3803500fd28ae4078a2a94d3091c1824a67809e0144174464f81c2193c39487150b6d29962a6830494c7) (ReplayFast.packedGroup 6 0x10e40368591085a08c41038aba909b103425e44cd899a2bf23a5c10f1271158e18b880511ba20742b182fb0f0e074c17787e7101e1d2c54e8b388ac7158c46e881d109a145c40d8557167121365c1884d0f0d2e0e18b880513522ce618c87c893530a8c4d4484d8e2a23ac06c8bb903ea07c40fb87c9167220444078749100e20342488439087e2134216842b07062e0a5dcc715129a1c7c32a82cd0b2e13825dbc0d90e3e1c5432a88eb059a2ec42cc8a8710212ed60b484c29767128c25e4bb186322ce43e443878bb619fc1c34bab91c613825b8c1130289063e0a3818f02852cc6133826309f92cb61c0843a951707c42f1462d81c6276a0b5c1cb0c59054646e881d02a205ac40b85171036155c4c1469f84460f4a0b5c1510ab2260a0a8c8dd103a054440c85110a1a05aa0a8c5630e2623d40a88207043a1f9c3a8831d0d3e205c2ac87c906322a2c3d4469f900a237440e85170c5f206c20ac2af06c5054640285630e261abc0a887c906321ea428488dd103a1054545880b102e145c40d82af0c5e1a7c2c68573144628aa34fc80f0e96106420e80970ae6141c2d28b3107360e94408881314aa2d82317c1bd06d5054646e881d0c5e080440b851702a118be40282a30a1208ca316c1bd012d01f603e81788ac723742db881c882b237440e851b0a3a05ae59688168137237440e8b3910221d24403880d013605462ab881a8137036c17a85b70e3e19544b381f1056a2ca438d86bb0e2a2534475862f0be6145c5b88bab0bb617942fb869f0c5a10e421f842b0706026c0d481a5033610542b18580813704ac092805b01fe026c0a8816a975f016c5d6c0a10146161a5d5c2f50b6e1c5447580db11fd2ea60e3836a974f23742dd881c974b028c04f84c097472bfc2264ba1920626f25cfc06b07a52e76018806e8cbb04041ce8b9d08a216642ca82db0cba13fa5cec6b90d6a198434d82db0b2e13fa5cdcb431495248e2f98736896b174c49184be891b123425a4b9982020e745184b978d5e28c25cac56510352e4e05f85de97231b944758436971f066409e4b8d894e128448d4b8b8d361aa25c4c2bb0bbd0ca6193832912352e1e10e8818970b15a42b0891a970715044734b81805e00ec11b4b7f806600fc11b4b7d881a144c4d14b0f961e0efa5bdc693077d2de659a86ca96ef02fc0834b758a1615944f74a7b8a1629ea4f8c56513e12dce07c819902892dc628e838113aa2dbe2ca84de923f247c3aa4b6d897616125b5c9fd0b1e13ea5a6c57d10ba17042e8465b8cbe196c35b87311699246648c84be96d307d44f046018c0a18040394b67881a130253ec35f14fa19e25b2c37d1596246421b4b598b822d625b1c5690ba92d86214844c96bf26b416b49af847208ec103821d040220644d7881696bb0edc27d86e30d192d6e193828d06bd257e2b289fd0baa17044af4b598b86246a5abc055051208c25aac59509f52d4e07784470066050a5a8c5c30b9d1a561c6869490bb104c42e4907920e138a5a7c10113ee16642274b4d889e16444c74b3b8736114a46ec8dd100a0c5c4c187a90aa6203c59d4b3591d610e2598c54f166923762d0881311ba142459888150b3a167c40f8a55103214cc29c853d102e206c40584cb0aca0e74585c4fb0dd61b9c35b8731089a03de2c88b1a81e703cc00780f6929f2d1c5858a3f037a253c1b14b4783962cbe156836a9517125459748dd968e168c3f382b5166223744a8878705da168440981010b7e11b42ce881114aa03842148b1315160c745a4c19906c9247616d891d024d237640585a30fce2cc42ce85bf0b42204c52a839d16922d3440880e308521ea422684950d622cbc47588dc969b11c424d878701b21ea25a4c2b516962044238849316721e1c59787c905da040440b81f5059a2d242294b4b885210e42268b4391d61ac259dc49510992cc659d85bf08e6167c40c8b31102e125c40885a110262d0c4054b498d6e194a5a3c59f10312d162f8865e9687143c5a04b3b8a121684409849710222cc440b852910322cec5a0c4cb08520e0459fc4df0dbb1b7421b4b3d8872242c09248dd885210cc46e4b3b8a7a202a59cc55316692a2e2278a8b02492cde46c8976966b203c249884c966706a40924b3189222cbe407855110990ea607c849f07512cb62aa881a965711bc2234abb91ea2aec4e582db05ae17940c2861702110ac6214842d09fe177c342839e84f709ec1584b2983ee0b32593c155060d2c4e4fb8b1314ed0ac60f4824e853f0ac414f4b25856a0c9416c4a038996280a591c39f16431a1c34c465d8d36197258fc42f0862239a58ec3870d0217e258dc4a50b9d2c6621f8aa306fa246a58bc43b1216049a58ac4df0b2a10da589c6b70cbd249649284bc9623038421c4b0f8d221aa22b3c5870b06104c2048566961b0cb415e8a85121e27da585ca3f06c92c26216843a960f0d941b582a912fd2c1653585d2960705ec0c384be96030b04267860c86570af407f832a95ff165427f4afd8d32133c2f144ad8d321a1c48d84ad073d2bee19685d095f30cb4180456d8ada174257bc2890b052bd60d080ff02512bce2b085d095e30fcc1fb84bc95df0dcc1b7843695db272c3a24aeb87e60fe42c04ae9819e23da573c55f09f52ab61b58aad06c92b9603c804086570cac16c40fb81a6))) (q (q (ReplayFast.packedGroup 6 0x2254070811f096a2cf40d487c50b422edc457831d14962d144fb4b3d8b46200c070811f096a1684457842902022cf230ec5a31006038408f84b510721684457810113be18744758a4a96ab10a45884a298996143c270473f894a2c4a0afc15f0032003c1f4873f17c20c2a4d8c30706160cec12741238a260e7435786e316aa114208dcb9d0b5e2e745e582fb17fa207417b8837136222fc3bd84b90af622b45fc84a50b5a23141d5811b0d621b2c3978aab0b22048c227411b8a6a22b419c811f11d630145148c070a6a0ce421383d304460ba408d8306980f0ab403583d3016e0d82514c37b071628a44504c058a6a22b44b584ed11420dec5144c038a6a109c5404bf9915a2fe44394c01855a2dba5ffc20106221f8a5fecbcb173a0bec4d888bf062215643f14bfb89361f0a596c0e1165926c64d882fb17f216bc4564bf995762ec62d688c493630bec17b883710e62ce42d688c50b5e22b45d889b097eb0c4c3e149b1823e16b446285650a1626c436486d717921f8c1518bf517ef2f1c1b04bf58b5a23142b2850b023e26c436b8bc90fc60a8c448877b147e01ac11881ed17a92ec608f85650a1626c436482071762048e09184be93631b8c39589b10b9e17542e2831d103a0ba44e48bf38b5e046a5efc2e917a708841b048f78b2a23dc2764bcf97921bfc4d143a780a60e9a5e5c5a317392f260fa8bd4973b047c5e084b5173a2f225e0c2ed05f620025dbc36306ca0a740b54b9d8b3e16845e58bc11577144c2b28aba94ff00f427647278a1e132c53f42838506168c39342f190521e4c17887f291cb12944c7859108991c9e5db8726850714e42ce84b5055e16fc2cf85a311ca0a0c2c68423011202cc5e742838a9616242bc8283011209e45ce823297a3163405b842291cb0abc5e88233047200c40378089177223925e8c2af0506131c20f83690502087c008806f12f92e5e07c8b9697970bb43fe4bc985da1fba5e2c6b70c612e1e1b58363068e05aa587c381081a2c3c4ec4aff8d6e1b7a39dc29d06c51c9e5e98784872f0e5c223405f854a017c52744f195fe114225ac5a3096a13c42ce8be2896b13c417685a3096a171446e84f10a7a2edc5df87470b3e1c9c5e844b589e21cec2d18bb705da12d42d087f6896b0bb45c38bdf01c22f142cf87fd163615945dd82af09692f162148b350e5d2e1e29e8bf4950301941c783d28237032c08d473b8b4613c429e8beb17b913c629e84f117d61e62393c2ad053a25743938096864f0c9c2b785d089e313c42d1878489e32f242d087970b3a1e8c3c9873b179614f41758b87055e0ab414e879f012e16fc2cf846d0f3a1e5427885c511ba2574393c72706c913c62148565056a12945e28b1b15021bf4397860d09e2160a5e4c5a10f2e16743d1853d0b46167c3c282eb170e2fcc5e4879517eb11b42df4bc9894a2f143648bc897e71e4c39d853d0b8a2f4446e4bf180ca2fbe101823a96f306b45bc4bed8a7a2fae23985be97d3028c4824be78aba141a5f2c82d051e1f625f1c2ed10052f8613e824e97bf0bb43fa4bdd85da1fe25edc04d00a208e25ecc33906c52f2e5e582890b46167c5ec8a97176e12d629e85bf08e61fe423087f7094a1fcc3a38bd106c60dac46e831d033212d25ecc2ed17972f2c2ce87a297af2b6430384a90ba52f56265850b09c12f2e2d1853d0f0a16fc236879508e61e6423087970b3e1e4c39d82891796171446e8bd117a70bac3c44b7996f212fa5e8c36312ba0cec0358bcf84722f364be821e979712945e286c905d61e245e4c36b178f066425f4bc5894a1abc39589b505a2263a5e1c2f7106912d62e284b497830bb43fb4bbf85da1fca5dbc2f7176d2ef61768a9697770bb43ff42838b1a0a0c5dcc54b0af12ede5c387e8976312942b28bab0dd61b9c35b873101ee113a5d5c4cb0a1613f25c3c2ed0f112e0e036823a96df01ac11d457d90ba15f42a44b398b5216bc46684a51159046e0ca811a961700cc1cc4b0581c603643ca4afd918221d44ee88a290931ed44244abb873a1294585858f0b2a2a0252dc2f30b6e0c9458249c391221544422418d831a270a4d7c8910a9e21123a4c27d050207aa2b1cb6f08750e1e2cb8bab0b71026e18c87c914b61e1c1c3809b0fcd0ece25184be870f237440e8a5b0f0e0bec2b18815035203640a885bb0e3e17cc09580550e3a1b4438986e3062e201418c87c905460e1c40585ad1032132c3a481ed0462081c27f83b309851d2646e881d14b61e1c17d8151176e16ea1c3c8dd103a0c5c40283190f9216a440f8a5b0f0e0bec2b18815035203640a885bb0e3e17cc09580550e3a1b4438a894d11d6195438986e305461d2440383ad0aae206c46989af0a56206426583870aca07b427e820704610e1e06c82fb12ca0b34013859905720aec543838694b70c5c40283190f920a8c2b1881511ba207455d8afd00da2ce42d987130dc61cac5c18557103626bc295881909962e1a4d7c239135e087452d4b878546159427e8207046226540ff8809021e0ba418e85af137e204a5c1c5a9103d2ce646e881d0a1214345c3823895fb237440e880b0a3616cc38a88eb176227744084abb8fce2aec5d8881095770ad446e881d05de0c5c402811f06321f2415180e302a216dc49e89eb12d21c4c38a8381070a07b40f888eb1016) (ReplayFast.packedGroup 6 0x10046118829055e28cc2c688850a4e24a2614c50d174124a64948888984f0bac15a832505ad29be2f684e0925324a429d8539112207d44de894d0e2a29ba494c3fb080224a418a8828946714bc1578a3294df29bc4324c25857e03f416d4c1f85de1fca1abc21d15c107a64148891111207a41ab8c1b8ab222120f4c7d508020ffc5ce8895093207a41f1857b0ab52e7619f85d883d322042888a4303fa159441e875b07e21c4c38d872b0d76160c2c0828905220a2c204840d12be219418e8535060a07a41194a7389362c4443c49038a220bbc4818bc886af132c28888290eb60fc4129824514da2e7418e8339112a1fcc2b282ef056a16d4389871b11ea1b8c39586bb05b223642ea85830b02061c539424d8b3e0d5c24c8017005e16843a48197182e20bc41987cb105a093418e89bf0e5e25345e4883117cb15445cdc49511d91d262d0802f0b4612641f183e1111222043f9887d094a2aec24d88650e5a14f44a8879301c22e6c53b43578b3e0d6c01785c90b460d5c049809518490d5e12683570aa23072126c307060a055c126801c86af172418e81970b42168c1ad8499092a0074126830b02a60d5c3a481ed183e306c1ad856517aa142c36b86db0e561c042ea8583051e2f9425287da984b0d5c5368c23862a1f52610c1fd03f6156a60fc3150fb9307624a801c98370c543ef4c19862a1f1a544cbc90a162a2260bcb4712ba2eda60ac9e10a321b6c380840d0b01304e0c2812497172e2c5ea498d87021fba0cbc245032e26340a9830a9823165c16b4c0f95de035c2ef4a2781c21e820cbc19714d9289610b8a24931b005c4c68a26981b097c0f684e09817238c4de425d856a27da0cbc245002e01dc4ae89990616065c4cf835704ba1d22604c82f106a209441c8abb1065301e2a9801c97e30cb416b4be389262a325f0c38705992ef606988fe973b0cfc1824b8d86760c225c5c56515112e161c0856296a70abc1b34b4d8ba609bc2e74b4191d627e259ec2af06d52ce6121825e963f055c1834b19892a2c5e2a78a8c944b07ec5124b0f88ee283a57ac3f316990ac61b982b0895b0dc4256410d802a043254bc373152d031606980c482bf00540af4ae780a2014c2834ae187fa1004283415986de056255fcac5157d15f61f9857c95a72b1458c4ac987ee2b222b3cad30acd0ac62ca82b0895b0fdc2564adf8a322c3a202c3f708092b6e1fc8b8490bb0fcc42e491f85da247a560c3f71719208e33788229407144c5014a97808e2b024f8c50b13e1031615f80c493c7143c4f14a818a6a2a02506c53517e1122e2e1848a8c1f012c30749c5908a214248ec5a3167121162a98ae0903b154456f4723959e2b6a35fc89110890eae02983aa8cbb237440e45f5912a004c59e4407885610b42f4868b0d3a0e7c573402f8b3a00bc451840701c2101c5de859d0bea00bc45185a1115e2a5c15a896f059918764858a868beb101c2ce802f11461684457859f118e2a5c2fa88930d7e14f42998a0d10e917d6203859d005e228c0708a9705da0ad40f685a1115e04043bf87230b3e231c44986bf06f600b427688c1070221d42fa891d00aa0f54239861d117117d62ce859f118e101c01788a301c22a5c17682b50b4222bc0808207041a08dc02a81270c3617d4203859d005e228c07085a1115e224c54b8a4b01c20bb408086a30d5a1abc2f98a77024a197409346bf81c20bb415a810108522c5c4ea80250d461ab447a86af0be627dc16d8a7717320494106865d8312027c48244078b3a1e8c203898910e9101e32e859d0f4600bc3bf83ad0d7e2304203820303fa1bcc10087e50aa22cf4188815f11b9101e2cf85a3080e20fa35fc59d005e228c2cf88c70a1e16845a088ae8cbb1674284853d0a6621d4460859d005e228c2d088af0852167c463862187021b744f144b1971610ea217c39d0852132c287838109c61b5c36f86af0d2617c422883bb087603e402a80cf0285101e008838d80c22714078c23b04ea087a017c59d173a00bc5de87a3007b11c45a9402f8b3a2f8c60388c1173a00842d088af0b3e231c449877d10be2a5c01785bd08da11c423488750f4622e41ce850f0cba0404103820d041608dc02a803d01e2186c0938af501a223ca078c8f50d5e1d54229845103122c7a01ec40f03620ef43108128805f167460388c1173a00843bf87230b4222bc2cf88c7152e168c5a987a302020e3406780f1007a00bc3e2840711ea1abc3aa842f10ea14f41ea442f8202224c3be885f073a143c32e820d0416114c2288189085e10c42ef86bf0c0e12c4207805717c218841de44078c362f8424b88b8871b16745ce8b530f46111c1bd838d0066101c43a4b1f886223ca203c59d0b3e231c54b85a1115e301c460850f0cba082c103810117c6132c5ce802111261df442f82370a72232c26f839d0dae1b7c35781230d2611442af83b7080e2c7a5a9c00f0b42168c077806116a62fe60c7811c97c72a5c2ce8b9d007e00ec22384710f46167c4638c07118211b443a81ed0b462f8c15a849b17f203643e24c07973a080c5ce839113e93016298896a97fb091c1854bf9859a19444788a28973b126c2ce8b9d0f892f865f18bcb82022cca5cec59d06321f942a9849316792d160438067023a051259ec895003a006c379461d8c3a168c40182b50efe)) (q (ReplayFast.packedGroup 6 0x303429e813700de0c0c09880cc82c322342cf87490032168c1ab888907c2024c1f186d302c20c2c4d8825b04b21564119836b0462221429e85bd026e00cc43284470391091600c872b0dc6168c3f982b50b3e2224017888d078e0c1418e82450b4221f44df888112e21e4c1ffcbbf13ed0916444802f111a14cc12243c78b3e168c1ab8889005e223404a83e3049e096c12c855904660916442853d10ca27c41e640198b3e168c1ab888d0af60f8404983e3003200441268c2102c20c2c122855b0a6613b42df823708820f1c1ca4357911a0f8404a8093043e1c8400c824d02c20c2a0b6c16d11220d5c1f8c59f11110d5e0b6889106ae0f362d0887c86af05b4448802f111a0fc444083570fe61594389872b0d5e129458d8abb0b1e21941e685bf12a211b43c98a7710f10fc61ab87f3111a05b4448802f0aca1c4c2d0887d07e22fb461588650f26040409143f182da22442d0887d06ae1fcc446802f0aca1c4c39588f510520c942e885930b1e0f344b8879305e227da1e6c88d02da224401785650e261b8c284853d17e213ea1abc16d0b4622420e4c9e310f105b60b688290392126c20042c58a560d5a0e4c16d1052072443e82c50b4e225419285af0fe50b160b68829062a1f5460d81c910f21c544a688eb111a145c1e6856310f207241e6888d0a2e21f40b6882905f21c4c371883d07e20e041c1838510ca19a416184db03e20b1438385ab11120ffc3f985a9112a17042e18b2316e90ffe38d86bb0e261b8c47a888d107a0ff41f883ff05b203e422a846308b61e4c4408577166d0b1643e86e3111a20f43ad83f1080e0b12334c879070a0e0c446851702da20a417c8715129a23ac38f8655107a1d6c1f882cd154e1e345518698879b21f41fe83fb01c20b2c3c983cd06f60e04432846300da0f421e6c87d0e2a25344b282c58b5622220e4c8790e2a23ac21483cd086e18b41bd80e30f6a03843c980e5019e05b441482f90e261cac44683fd07f60c5416287d503921fcc2d488950ab222141c0886500da0f4c1e8852b08ea22244df8880839305b4414871311ea306c16c810501f20dec446883d0eb60ff41f883fb0702219403683d3039214ac4408889137606d4149867a8c5b10a44f443cd90f210a438a88eb079a10e2200c3170f690f3618e8429079a203c0b688290e2a23ac06780e101c61e4c3da8b27062a1f5453686d300c201e40ff86f500810f360b6830f105105b62d8871511d61c4c47a888d07c20ffc200816d063a0f3444a8b9d068a169440787f30b4e222415e887d0a2210443c9866905de1d5407c862d10f210a424e8439038e033c09e8a2d028118b620083ff173a203c24d8c3c88bf104c56b441185ea27da1e6c16d012a024c2e4862d10fa0f342d78358879b05b4316887d111a0c7438d86bb0e2a23ac38f86550e261cac47a83390fe60bbc3aa8751040e16ac44485110aca27f4106820b0baa163c2c884870b82061c34f83cd03da27ec208879301b229cc3da4411817e21f41ff83fd01f2115441e875b023e116408488790c2603942ef43cd911a03e42d588890aca0ffc1fe84550e361aec41e875b046208cc1e6841108be220442e89a28823219438d86bb0e261b8c446883d07e2022c3c9806f00422cdc20885808d3f2bdc446462d82da18b434f87f3067230fc407469f8c5a12643da871511d6223451985110a2e1474444888510ca1a7c43c8aa58852038c21c4a3382da18b418e871311ea19a43c9810105ea1d52334c4990f6a28cc23582ef188d18b6446816d063a1c7436887130e561abc41e875b11022a144c784a5101e16442e085c30baa0ce422785690fe604140f4c85d097905b60f4816c845f19a418d416d8f26223411788950e361aec17d862d0b5616bc44487f30a2215942c1828906ce1e4c11788950e2a23ac38f85f30e261cac446809301162a940eb8a7302da164418389fd186a203a552c1990f260ff41ff8499092e13143da8b05154a1152316c71d0da221f43168881045e225443e84a5169212fa316c22f112a1c74368871511d612643da80d9185d07a611788950e2607a42d785ad10fa2224316888d0aca144439586e30d5e22042528b1b0b1e164427e844f040e03e4174462d83a60d92117c3ff080217620f4c7f305de1c74368871511d61c4c39588f5111a07a44078c351882171454182070ba622242d58ae10a5621f42918865094a2214440849914661ed4235862d10f107a63f982ef06b616c444683e1012a024c1f18305060e312c13d824f0032058424c81c703d20d84570852b0b5608bc08e813d028a03b423d4c4b87c2024c3e789a90332071c44081610196312c488887c989722341fe83ff08aa118c4a388649893103425284bc988f28d443c4c458bd21a2a621c1c70f9d310615e8c3505ad30fe24c8c3d86261ed234fc52315c20ff41fd838b0d3e14822f7c5ef0e6130ee1ce844c987322341fe83ff1312167c4328889157621f423284548a03112c2804c378206177a61ac3ff08020c7419685d9112905a60b484be986706ac2604bf397e60ba2618c1c706c130be5258879092e220425281a9097d30b62c88aaa985711dc5194c2381f2114a5f8c39d10c9296615e8bf092b30e044ac85b89467074c52c488d87c22114446495380da254a494c2fb0b6d22363ea888d07f6) (ReplayFast.packedGroup 6 0x26d443d82e3115615945558acb0baa0c7e2e085c306510b8e036853b053e1ebc4be823b006e1c2213bcc6f00da10cc2d68277118a24ac48e842918561f0c171813d01ce03ac387835712b608543bd898b0fda0d343f18097144623242b2828f151212544e188be85c71dec03681c503760d5404b82e3016a262c11c865d0a6a171415b8a8f117e1cbc265860c84ef31bc23185ad059e047c13b8259048a0c7c1ae80cb8196096218fc429094a13cc0d181b5035a1cf43d982f90b6e1c4c38a86af0e5623ac22785d50ade315a13bcc6f00da118c13b831d063e25744098a5505f210a42db87150e3a23ac3688439097e033c5c7495d85d2264c1aa81c518e204f213bcc6f08c60eb42d6827710a6221c45482f9164216da13bcc6f00da118c13b813d01ce03ac5ca895d14da085411b81fb13052e56637806d04ee04f407580e7019e118c5ca84a50e121fb4639c3150fb131c6171816f060d2e5617c85b70e261c5439588eb13fe174a13bcc6f00da118c0cc81c503760d541718aaf12ba09da557c98b012e005400680170e1213ce252842909e612fa4aec5090b661c4c395853b172a129452a8aaf11550d56533895d05d109de1aa827704712e56284853b0b661c4c39585d30baa17145ca44f38d921b34357872b122611342ea84f30b65032e25282f90b6e032c38e4c6f886616bc23d4ab18b8a2ac236ec4cb07021b742714c6d873a312a635c49511f931a63e184710f6d319e4568471112d319605381b698c70d7425f4c6186e20dcc42384a50899317e24a801298bb1efc1ce87b098b7011c025845298b30c5c18a87a498af182c21c861716ed2c1e0268b0694a700540aa8a53012d315618b870298a712944da4c51893611ea627c7130b65313604d8816989712945b049a187ea2682623c30702ae29a44914c418e561abc1b888e5108d30fe023804b14621d92590c71d0da21c4c39586af094a263c4728a15097a17042e183a107da2c82530c381129a23ac53089d8987b068c25f4c2190d230843d84c39914e1ef4610c4a5184130d607380eb0e1130be07380eb0e4930ae4508c2188522de21c9c3930081307e0f885de983b055406649b3877626cc02c4b7981c62de260dc30f102528ce51983190f4d2e46009801d1721305e075805d038a04fa603c403076d2fee067813c97e308741744beb839e06fc04b4be780c203ac5724bbf840607f43874bb788ca16fa5c8c01b0e212e1e0e28096969303ac073870e920307144804b378aa61ed400d80130e2125d610a897480eb080c03a8040964701a457b4b0780d2025a57bc1c5028d2b8618788dc95af081c1cd8be6955b0c5c18a87c507fb0ff43f2495390720c5c4a94a2d945a2a7618b830f0f5129ce18b887894db0c3c4044a3f8fd20c5c18a8a3d8f4e1f1c2a98a33892a2a32516c80506261eaa501c9b10f8527ce18a87e313d30c5c3e185531361216607c88589363125435f499f94d20c1c0ab86be93331f1c2a98be292ff25fc45e851b10e1260618b83150e5125fe28e851710d9257610c809692a7126c3e2494f892617d2491c0130036007438448fd8036004c00e871887230e441f5801b003a0dda44ac01b003a004c38248918da212f2446c01d0dd1222641a854f11d905b618b816c910b126c1224881913221f624c87b690f322e424c87c48e53126c39448658aa61254396483d830a04a2414c207101f0c741744019803230723f9c019182d1f5600c8a3c8f6b0064603479380322e1a0cbc019032d063600c818c8eb700645db47498032253a0b5c01902d51bfe00c8b06853f006414f46f580322ab2369c0191539004e00c80128037006400d410d8032043234fc01913e5007600c801c8cf7006451f40b5803202d2334c0191331196e00c897e8567006415945bd803223f22cbc0191301100600c899e87ff00644ae40978032025a1fec4950aa617d21fdc49909220fc642485530f490f8e188865c87c30c4c32e43cd81c20bdc4ef43c789261afa1abc30f0cb90c0e05980b904710bc629b85be858b0e3c1bb4259862e1ee2122c3170f7d07263fa849b0f4d05b65fd88a0812b126c249884881270c5c5fd4019911a05b400c88910b6e16cc521851d111221941628c1e803302544408019092e21e200cc59f11120f3404a888103922234017856501261e4c00c882917d6168c43287f305e20e74289832517321ae435a86610d3627dc2cb84fa8393024c3c9888d0a6614f4442886502c303845014093805e223404989710b3e21942998889092e0e74442887916ea0e042148b90812b02541f84137894a196a04ac3cd003220a4017888d07fa0fec55d88650a7a024c3c984b50366025443c846d07ae168c02a87f302020c940948923137d032e36884be812b2234017801910520f3455d886501261e4c04a85a30fe50256252832514ee24344df40938a7a11e44a9408b93c61bfc2c0407b929a2f2200cc019101e01ec50983110fa901ee00c802f0b92025404985a306b100662cf888d003219644a6807b0e9215643da83190fa9006600c85a3005e02541f182450dae168443e816100f614cc2ac824f13620c14065831d01161e4c4b88c391101022e3f982b507fd01ee045888d0b3e1d240b0800f00f6168c1ab88890af60f8c442855b0a16132c5ea82a3142607b4119836b0462)))) (q (q (ReplayFast.packedGroup 6 0xe744058a6d12b901762d782f90b6e1c544a687130d5e017c4348c1b112e29b41c08c7112ba23840278197186a017200cc5af0756017c00c806d18e22bdc162849b0b5e2abc64042c58ef622fc29a83d512ea0b1257bc8bb0a6a0f544ba838f0e092abe17c85b70e261cac54786af155e205c18a85590f912abe252806d12ba03e417289b5089e0c1c44d859102ae2aac40e4019893616bc55788c5117e00644564aaf8b5e0be42db87130d5e1c743688aaf113a22a443784a515ed2abe2d782f90b6e1c4c39586af155e29b460d8a8f102231b44054a6d80ce01342d78993012e262c1a580f914da12946414aaf8b5e0be42db87130d5e017c64084a5190603e40a181730289257602f8145038a06642d7899312ba262c18e8aaf125d320e4da8453073a219a5c3c993028a262c5c34c81914e12542a8892298ff03bc3874c7d92fa258263dc9b501f2032e065814498f319742e282b715662a3a470c8a911c21f62637cc6f0b6531de18b87bc98eb0c5c3e14c2385f216dc38986af062e308a638c10f01ce050a637c8290e25006624a8551103a0064009801b18af2aec3744c5198061f7a61fc559187312542a8831510a1308e3db8c5d189520a63578c23105130ae3df87c115761ec2610cabb112d300e3ec87d115761f825d1c49311d92e560c2844e95ef10a452f8a1480bb16bc200805d15ed2e3e0a18141131602bc04b405d8802065c02e87088b772a3c53585ba863f02543db4075861e205a02fc5a300be20e445c85ad0b5e22bc03a831f119a0be42db87130d5e231c451846f10ea0e7451085150e361aec371877f01f2043c089813508a61144253859509fe081c5ca8b8f0de60c5415287e4972b231c43a88cd0a2a1dfc42f877d04620a2414f856711952e3e0ff8a08863f0c7c558c3170f890c7e451877f063e275a03ac05f1072233417c85b70e2a253447585ad0b5e22bc1d588c7086610a418b847b0f8a01d4067843880eb01b441c877f1562043c08982e700ea1bcc15287e5171e25f44ba829f15c92e3e29d853515cb232c5e488c0854b07ec1188299054a025a03ac77f00ea23045728239046e0a7c0ff8b7991962f243f24ae58a760f144658bc90fca07fc5724ab18efe04f4125898b13ad017e2d1805e896310a41c084b113e1166e4f8869b0b3528e6252842918422de455d87c0941b0e2421b497981c62d2a171cabb113d09de61c889a821b0864118405f821a20bc1718117021e04cc09a897904ee20bc1ab805f105d01d61c7807518060a7c506405f8ed60c543ed87ed080201dc152871901760f2402f4979905e11ec48ac31709361eea171c5af05c60c3c40a891504ee0ca60758328922b1fb4472c3150fb50b8e3b588e500da04f41878815131609dc125c2e30495239623d88e504ed24062ef8639041d20a6395882891cb1dac18f8357861e2052194c0e70e3109de18b87ba821b043413b84a50b5e20b213bc10d106e16b4419827701f2045c0878113026a20b4194882b08de0d5c4124329905a1d3c41b8433136a11ec35787130b66290c284850d106a20c414f8975141a1c2a13bc10d106e16b441982770f5616bc41688e5105611bc4128515073a0ca42d9871310531abc371844d0b2216542e9882909fd239641688370866038c214847b087201b447587150b66290c2868835106225e44c24277821a1d3c41b85ad106609dc415845908de0c7c4168825100a14541ce8329150a16cc18e871305d21abc3718207174509de08688370b5a20cc21985af105a11ec03688850e261cac430831d12b60ba410c8276910b16cc52185090a1a20d4418897504ee08644bd42778e9e0d3438580e704ed2186036874f150a26fc4028835131614ec1a68993053e025c480855512950d3603080eb04ed092e0dd8096821b092c0868860863f03b4171898b063e0d3404b48619142126c18b8c6886af14541ce85b31472114a194c5150bdd0c7e171899306a9043612585ad021a03e40278117022604d418f846f112e227425283290e261abc395844f0b222aac44f853b053e0b9c11c431f88f6126c18f84a504b10c7e17c85b70e261abc12c8453062e3172086c24b0b5a0434231846f112e227417c85b70e261cac54788110f5e262c4c9892f05c630bc10a895b14460c744df889e821b092c0868357094a218412c410d849616b4086888511390436125835710c211ec54e810d08860c7a086c10d01970664065431f85f216dc389871d0da20c7c18e895b122a01844724915922a1c0a18fc31f11cb2f1c09e431f8e561abc4c5804d00c2019c04b834d12b61ba418f870890c311643d7c3170f6d0d5e2d78c50863f0e7447242e380ce071409e4277827a06ec5c3424b886616b4637827701f2013c087811302660b8c462892b094a30ac4da87c30d5e1acc3648731151e197418f809706960c1412589b0863f12943bc885b111e02641ab88c9137e2aac565831e86af01b429d829f0f5e25f4430823a85c709dc07c8c6f08c60ca438986af05c6314c12c42e398de09dc027810f022616b423180f914aa0ca409982e505c6129460d830702ae299449142e38e261cac35782e3136a025c1ab8a6d860e0c140ab824b1245295645482f9094a15be4da84f3947216da1abcab110250ca617c85b685c70264389871d0d5e1cac3688c61187e) (q (ReplayFast.packedGroup 6 0xc3c3e1865d032e295438781f980c207fc075839280eb118c22486fb04c20c5c2ac82a70c6e01d43d8830f101626dc0cb8a5501d61ba203ac1ed05d616dc38988f5184e2c9438a88eb04a6047c34481f9017a035c216843b06f60e0463b8075032e2f9c37b468985962b1231bc02103ee31dc03a819714aa1bda0fcc1dd064a16dc389872b140e23d416e86890016146c31b81f8854f0c9417585b70e261cac50388f5184e2c9438f8655062e118c22482b5061e0b3406780e501ae0a9c4db4a0787f20fdc2ea49b78f62202c0cb8a550dd201840ff8392854f081c08f89b70a12146c4bf815118ee0a9c0cb8a550dee01840ff8234936f16dc38a894d0d120dbc1ba84e3109d1a2619285b70e2623d416e871d0da21a4c38f88ef1606042430986170c2a177c344820904160e8c2f389b7140d0986130882b151f0c543eb42618df6047c1308315104e1d3441b82ef0b6e1c4c38a871d0d5e23ac3688c1d133b11ec41684a5154a312c4da81051846129439588f50ea2175454784f91339308e199895c951f129439588f50ea2175454784f91065307641b82ef08c6307441249598a36256260ec5b70e2a2e1c41881f514c12e1e18c8be50f55098637d87cb0fc60c9417585b70e2623d4613826108c61f443e5832505d61f8c2db871311ea309c1308c1d170e1f7260ec7cb17fb0c5c3d28bc7892a2e3e2a8885084c31f8c2db87130e561abc23d87d9075a129462582610df12e1e5c385ab0fbd2e1e38a894d13c5298628d8a60968b15945444b23838a2c8c0738b44823b0184075818f0286168408e4a3f83fe07ec38646fb803228fa34bc3150fd10ea61d485d28ae3129417983250b6e296c389871d0b2616442e085c311ea1abc39586d105ae235c22685d5098209b427c840b90ba15c434b86fb081617aa5bbc49506321eaa1aac56506a92dce09b8754951f23d4357872b151d2d9656d8b590ba12c862ea85d30ad216445b28b5895ef10a4216810891ff035c47f490f8b8a296448785d295eb12542a7872c95af192c00f4aaf8fbe065c3258704951f1d446258ad70ba9264e4c9876494ab12540aac15517fa006a325c4950aa6004a14bc0a901062bd432582969293252401f83d49413171432e493981ce24e24ebc49311f90b76023804905b9264e02381371395257625f8c65097924e60888c1c91c331141d048858aae1f6a430c383142920a62a9801b00261ba237cc4490b6e1c4c3578c4118960fd4590439380f20e4a34aca5b135a17542e08aed07f21be2207c7dd07021f421ddc60d0b9613f2130c4f90ba9017e1cb803f088d006600c89530032228c2d1805e849710bc460405f8b5a006441c88b9119a0be42db871d0d261c5447587130d5e0c5c3e2877f11261df402f82cf023e231c2d788af08520eec02a806d10ea14541ce844d14620ef425380f9081e10e40678b770282185c12582610c150eee00c805f10720c5c3e28c71077603ac18786f3103e1fb450443bb828e0714504877f0802275a1aac6e30e5613f42c78aaa8033168c00c434b862e1f0213bc539151d00662d6801904ee1eec18b882e865330b422742778936017c2d78019114a22cc41782770ed60c3c18a88150fb6065c2008329164509de02f8019105e22dc44c842905f216dc38e86930e261abc4358515073a114407c827700aa0eec1c088b1187e20ba13bc76b0286051419481c503760c3c4ad809706962052065c5b314d62aaa00cc019106e16b43a7805f106616bc1d5882d094a0174412806d04ee1eac414882b11c21a54418850d0b661c4c357872b06aa01b43a7814512721c2c4ad831d032226fc065883490532a9435186a70d5e1b344da8b73097d0d5607c810f0226113c0658591155620d213bc4a500ba2094036874f093620ac13b80f902260b9c4da86af0e2616cc5218509151e20d213bc4a500ba20940368885028a1c4c0e281bb0e560d5418e886080bb14541ce8c6e803316b400c805d18e9032e036899280bb032c00c85af00be017413b83ab048a129417c85b70e261abc38e86d10e561434414839d062e1ec4036895d01f2013c0878113089e164455587c1132714ec14f806318f925760368bc7028909de00c827680bb00643d780cb0b5e0064122850d0b661c4c357805d00da0964252805f18f5032e00c80cb18e916ee03688e0819700642d783ab00be032c2dd806d18ee23861c5853507a916ee12282f90b6e1c4c13b84a5062e1ec462e8515105109de2d78258819700642d783ab00be09dc02e806d0a6a0f544ba838f18aa043c065405d9846096200cc5af00be126c00c805d0b76231445688a1099610a463c877b00da2e1c1728a65136116ee2d7805d00da017c2dd889d061e295440c80f90ee62e1a2ddc2f90b6e1c4c357805d00da017c28688e1094a16ec4ae8811136a03e40a180cf13d52576252872b0d5e01b44ae899301f2013c17389b5089e1644555889f0a762a3e14f823891c316bc17c85b70e2a253402e806d0756017c60d895d05ca311c47087d906f62f241ea853b115501762d7805d118a21cc45688a1123a143c1ce8381085220a4536c6a3086d01762d7805f05f216dc38a88eb00ba2274454886f061e0e0452a8819128a03e44c980cf171e0b16026814280bb0be42db87130e561abc286805d094a320c547882901f2) (ReplayFast.packedGroup 6 0x42c43287d682170be42db871d0da227a418a871511d61c7c2f9801911fe30fc4f78a55036628141e680e10c9e2c442618025149610fc54b8ad102160ed40f886130d020e2252ac0191473125459b49ef85f21e0c3ee81b3140a0f343278b11136f00940f88a969303170c25185d292bb0dcc1b7884313aa1e2a49cc0470ec20f3439c48e58b86128c63185d28033006437dc839062e1f141fec839062a0ff232fc4950be906b600881ac8cb31594371872b16d518de0fd821704691886472855318d5006600c85e9905e0e3618b8315061e1eec3ed881514aa065c3258718835b14cc1c64019835a00642b8c49b092623b43d58319054f154c3e541f998561ee20e4c7ff0fee2aec3f741ad9302006209fc553012902e624d825880830c5c0e44019803220ac18b801900821bec05c8a0f0b3e227444f882b05d60c943db81f9112e0eac5b98abb01f2219c036853d027e0f5a05cc82b0f5e11e44338465112e02e455d859f113902e657a889e816f16844164019835a02dc0208019141e167c0fc882d07563024036853d07ae109c04480b9179a0c0a0d6c0b70082119423c882d104a10a40d6859f181106b62cf8555106620c42878620827f109c0e28144823b16843dc40b7862e1bec020813f0082283c2cf86fb03f202dc08e8ae0816f0eac17583250f721efc5b98a3901f201b429e814507ae02dc213411d8082283c2cf83ab0df6006408e806d0a7a0f5c5918426823b0c5415382eb141e0c942b886590cbe23ac368811d094a2dcc0d680f9032e295431b8938823b283c45587d9049a295408e87088ae30a9c1758b2501f215c40d6819714aa17a449cc11d0dd117a62528a0f0bd21a8c36486378c6e033c07589db0ded18de0a1814100c206645b3801e8bd31abc625839d0b3e04743824571941e22ac3ec824d14aa30d4384806102850a9e2ac8315054d07e62d08040827f2b8423c8465027e0c540d681f90aae28e42cf87be83f3119423c81ad032e29542ab85710d9215640fc86e91892007a2b8c325094a23d4357872b184e312c2ea84f90b3e2aba0d6c4290fa20a9c20781ad14d90a9e2aa859f18a106b63578c4b073a167c3ef413f88ca1ee4639819714aa192c38440418df60104153882b114217a4179832510ee210c3b085b716e615c438f830f01f206b447788110f6e0c543eb8a55027d17a644b82f3064a16dc389871f061e23d44778811164a0c5c07c87b712722a3c09fc1970e4a30bc006806103fe01e460b813f033206ec1af809705122ce2153c637106e1bec17785b70e3a1b4438a88eb0e9a209c08f89b7066a0ccc15384a5154a2572153c6370df601044db832d066620dc17785b70e3a1b4438a88eb0e3e195438988f5056a1d344108827023e27bc3e58a6101c623fc4b3843f154610e401685910b2a156441881f107060a9c2f485e30bbe0b6c34e863f0c7208fc108856b0a9129863d58553173527be18c89b7106e047c5c38831105a0ccc19a82ef0b6e1c74368871f0caa1c4c37188f50e2a0ad43a6882712ba127c2e689ef05b603e45af49ef91d623fc41686e305de0ad43a68821133a07d45308b090bd2177c3458639073e27bc1084b5f88aa16ac1cd883313df14344f749b7906e0bbc2db871d0da21c5447587130e5623d43a68827023e1d443aa89b7094a2a9408285d504da2572590c1dd042126de41b82ef0b6e1c4c47a87550ea2047c4168b2116121f2c41b82ef0b6e1c74368871511d61c7c32a82b50e9a20842ac89b710612c86416883705de16dc38988f50eaa1d4438e86d10e3e195415a874d1042047c5c3883103ea26744b380d7054e2c261058a758b5620ca4c9c35f1326130a130c5b70e261cac47a8325094a09845af46378c6e27ca4f4c4a918790a5e1af84c304ce0a5a484c0e5070a2674484843e9327098c14b4695854e04241048a748c6f1bec17583250032047c2db871311ea309c4c98c41062a098431b87d884c30c942db87130e56281c47a82dd0d5e12942b8826111ae312c2ea81b5073a09b459086949327112437d82eb023e264c31bc5590c6e0c942db87130e56281c47a8c27164a0b7438e86d10e2a23ac38f88ef15de23fc5818109054e185c104860b137706d41af80a9098518de2db871f0caa039431b89669327112437d82eb0b6e1c4c47a8b25064a309c16e871d0da21c54475871f0caa0c5c15a811f13260c543ee87cd0b561f7c10589b7933a23fc153499d81ca2ca24c9c31518721e9237cc51b0b6509862db87130e561abc47a8325094a1be462585d5135a13e416b404184c2010441583c5862e01d643287b68083098437d811f0082209c3a6883705de16dc38987150e3a1abc47586d1133a20dc17785b70e3a1b4438a894d11d61c4c47a874d10420ad408f844908c6209403a855910620e040f881f70726002c153863d0eaa0b6c19989e304210e4e06b8b08854f179430b8b03021101d641b855914c220c2020c26113d201d423d83ad0df60c9415a82eb132609842db87130e3e23d4357872b188219546138a07040e15641c989670c6e0a9c12c8c1b0082065c61a439385d616dc38988f5184e081c192872b140e310435783ad056a264c06780e500820a9e2b886f911ae06d44dd404180da096460d819714aa1c240ff807900820f1411b407588c601d41308559062e))) (q (q (ReplayFast.packedGroup 6 0x102e1fc840a91bf142c5c5408b8a26022a256c04b09592236196890e899b0dd42664889840629fa432c50b179d0d36006834c854b005c152482988c628023d7c04b13410bae1758b248527125c4eb41af835e0a4c1af476b81f228c239fc3fb065d034e1c085190ac6137c06980df09991cde00d801311191b2e3e887b510510fee18b831507f51b062a98491109110f626d843c8d430dbc1ba84de8d2b2ee42c6429f8a760a7c5b7809681e303c45bf4677822a051233ac5c509b118265f880b5028917fe033814689b327f45358a4287730dc41ba84fa871b10a461d4331812e0a142c6432f8b920d6c219800285ff00b421f42a7921a26b2134c7ff16321e9a126c3b9077e14541d1402195b61602001c003004219e205bc26b09f90086010838d0032000c417824d04d228b4402878910562f9441881f503ee07c4198832f056e1714070874d1042209c33a86a30d5223ac35d80b70362181c32385df085a1c1c26c82ff09162842134c82f0f1220ac3a68821104e0bf415387ab035217fc41881f103ee07d413480b78d9602da134c0e111d62a8c21c843f177a16442ca83830bc618fc34c85610c1209a411f45ff863215643e5424d800600841c6882b00321e2441780e10d2a093438a88eb15461c74368871f0be61c4c3718837104e10fc5de8a4b005a20b439b8b9b0f5606a418c81250256130c4a384bf0f96061420985cd0ab216ac4828831106609ac5d540218006008433c424d8b6e20da010c003071a0064417869510561e24327883701c2100436580210f5606a405bc4bf094a02da010c6950f12193c41b831d01c2008440282b70cee0b32010c6950f12193c41b8be51062059407084010dca1d3441082fd164e093438580210bfe1ab4354865511e20b344fd878d0fd20c1c3338bf3063608745e488328bff10fc52589d906f620b4412853d00ca11841ea839b074a2dd4419438d80060e3433c44af8aae1f2a20bc43f098604ac0518ad1076a105c02d85ff0d410e363608003105e006434a838d105600643c4882f0d2a03843a68821104e1cfc35186ad0d4e1cac2f986cd054e1eac0d483b30256130c469802508261034257805b0b8217742fb42a79736154441881f5054d1cfe00c878901c219d239bc02d0e9a208441385410aa220c436ac1f111d11b06001882f105600643c48695106e16dc070871511d61c4c39584391496164441689fd14e91a563c482fb02362f0c14188368cf320d42ab87cb16ee22221c6c00300321e24417882b071a168c3f482b50e7e02da33bc6530be219d652580b68ce7168c3f44671870a1e32257c5d1095e174a1c6c64f106d0c9e5d281288587015411a4261885a1c1a001c00304c21eba138c10116e50986130800310c909860018a8e833f19544fd400380060e32085c4130985000e0018315062e0c94085819f0b461e9a0cfc10b00060c3c46e831d164e0c9454d81970b46192c386400382160f340d980e105ee0c5c18a80030f4a155c3e0819f0e6e1cbc39988ef0be61a6c36081ed06be04ac02a82890b3e091411d87bf040e14cc2b28bab0f79067e0d987a50aae1f043d687b30e7a0bdc0cf86730d960d7c1d982930ed5067e3d2855701c223ac3e0859f0f7e27fc4fe400382160f34001819f1271077e1c1843e833f12544224003879a06cc07082f70032000c39b872f0e6a1ccc47785f30cc223ac3688b5b06be277c095895d159a028436082c3004a067c13082d6833f06cc17b80e103bd000e1e681b313760bdc0018293082629f2001ca0701c206cc1388003033d09c6023891f0e89000e0d980e105ee0dc4001836f0fd62b1415a891f01fe1a8c35686a911ea23bc32a85f30d220b5c5ad835f13f604ac1038905051207b402a8235081a14241db419f940e06cc17b8993062a06cc07082f711be23ac4fc82c304e2247c07e819f0ce219d433c88f50c3e1b4416b812b03ba00942ef85f913ce016a138c0e103660bdc0cf86750cee19e430f86d103bf277c095802501c21a5419381df03ba0a342b48270833f06cc17b8b5b140e03840cf8439087e1b542c8802d0be617442e9812b0ac212a456989049377168c085432783662b344f48326932719cc36583b30ed7234c3b54939862a0bdc2d187c7056a1cfc472c5a10fb11dae5ad835f16ca12a455446c181c20bdc200469593d22a5c21c44af89522b6a1e6c0190799100646f8b40879b0c5c3c0831514721e0a193c02501c210fc26183b517d1067e0708aa303660bdc58889e90b22067a14bc5df0bf2016a085c10b13e5067e14b85d08217042c0cf8898848b04ac5ab835e833f00643cc82f90b6e1c7c18788150e2a23ac2f987130e5623d4070876910962ef43278b11149610fc2c8842b005a067c3fc8c27164a03fc52d81dd1585067e18a87db062e1eec3b58769109621fc00c8799080202642ac88b103e2178c3608a910ba6067c257410b80320c5c085878105f216dc38f85f30f6e03840d98a050f661c74368871511d61c4c39589e90c9e2c442618a4b087e00942c880a3076a096448285ab064e0912130c1dd12ed042e18a801905f216dc38a88eb12ba1c7c2f989390e3a1b4447787130e5623d44f488e502160b3c1928c27164a26ec34a81b30f2a23fc1308c3f07991a564f48af113250f3615a8af10f36242434a410b862a) (ReplayFast.packedGroup 6 0x130c25f841309522b6c2e88a990b5e1ff2099cbeb0266255a2ddc46f0b751e362d98715129a23ac38f8655110e214c3b88969154e24fc3fe869907020e14437878d059a0bec3ce81c714892a760d78aa6953325a460f8ad8952f2b6c4ff85ce952308443a84a3b8622206233ec46314750aa61b5836505520ffa312c79d0796230c08d859d118d0f2e1e587bf063218921e5c7730cfa20cc1e58a398fe620621e5c3110c490cc629d82af06c60dac198897d147208e2198c191015e0f2c19849f3855e14e42df8b3d06c62a440c8865b07fe025c140828504ee16341e589f29523022404380af179a09da547cbd910312a2e19c8c30924301845f7490b8626206233fc4710b7d19f618a86258aae1f7a2eec5c5124115b6044809103ad0fb624885511129066e07f819b02490ed60e6836a87130bd406d85b70e261c7c38a871d0e5617cc47586d10256049421f8aa313fe12fc31283b5014603fc01383ed071219fc33e86050bba12cc199856c8d8322a454c890b0d8129fe17a85b694fb0dac1b283430fa90a861b18365054216f253ac28f106529b617985b694c3154424a889494b701b42958236807300e41cc4a298202038415a86a30d5a23d435786550be6097416d8a31059a049c09289bb04d6009404f890501060e7431e8b20936f0adc2e287068a6f0dac1b181cf07fd00ce29b8950801f0e5c223800f0065260e4c48983113e0abc29c8b0f17b626da4f9cbd10b1a0da452e8422936f0d8c1b58beb050a2f424c1c471141e247e24d87c1092623e618c89c491e70b6c16b81850211211642287ca86531abc395832891c3171457d487d81b22f2a422c55311d918760f681f5127608ea301c4290c3a1b02300c00310710f1e4c48824806700cc1e343ef894a114a04ec493172101ce38f865512ce00ac15a83190e2623d4039829105160274108875105b62e4c56c409d8c7218f42ef8083017e0cd43aa40738e361aec38f86430e2623d412b85830b0e0fbc2b4809d00e6180430183350c760844608483d87fe2992360c0db1795156e28b82fb0b6912ae1f4855a88a310a431684ab0d32239c343810307421142316c429136a113408188e08c43113c22681050f5d15f62e785d504ca2d62152c215054903c601980f0878f2fe40a142c5809e0b120c3c1870ea90d2e0be883c851f0a3c1a583c58aa60c5c04a4357892621121a5c04507890bf62a983c6851f0a3c62c42f78a9e0f1a147c045062a126c3eb424583ea28a20d7c1f71515011602281a78e7e2ab2022c2f7008a2a7402281af061e011424c8983034e0b3c4f98151102a03845d389cf0e3e1c5438e85590be623ac36888170c9e2c4458189b71409069e02281a7035f06cc24c8356834f01144f98a5b09320c3c31685b70e3e23bc1af828d035e1c5447585f30caa1c4c47a88f30fcd01162d4873f13e618b40228245034e16dc3d3871311ea097443e4245808a27cc122828f062e18b42db871f11de0d7c14681af0e2a23ac2f986550e2623d447987a6851f011462c8557069509160228c59062e1b02022c04503661264310404593e618b439f85b70e261c7c38a871d11ea23bc32a85f311d62534368835f14b606bc147828d048a23e407080451409034e012805a808b049417e84990ff22c0c55188d30fe21fac02286050afa17dc4a28559004e1fec069805a91f327cc24c88f3808a16c43168433023e23e4070891f140a1d444fd895d01fe03f40ee802511e509163168c1901c2091252dc495062a271252acb01071128e6140821e848b1d444fd820703da09124e2c845138a153c3f049f38e7e00bc4f949f98202247a4ebc51b0b721c54475894d13ad27de40e8ae30a9e22f24ebc51b1709267e28d85b911c62e12316c73f155a1cfc017862c8d87144427e462d81c20bdc4cf831d062e0c5418786c30c5a16da4cfc5a7062a09643ec8553092a248a361c7c30fc6267c32e45fb81b627aa2bec0830c82182c36185e70bf604ac551857d096608fc5b3800100b515f630586c3154604ac56284b309822d9c4828027087616442ca857c91f3223c43f81b311f22b324ddc17d182524564ed8b43071923e647c86cc89e713cc5b0487d8f8a169c3dc470d93fe2b242e94213842607aa1fdc7130e562af205cc0b90e7e0c5c43e42a792b20b2c2b1416d802a003438840b98b920d6c00c832f0f290106020816c81270b5c16c820d041625da020c5a100820c941fd80931376047c25a827101720a9a020c5a30e7e01021fdc2a7092e2452153c5a30e7e024c4dd811f096a1fd444b832502020fec4fc84a5054d0fee5f6809282ab1f1c0cb81550e19024e1fd809307f6275a0b6c73f02d90a9e09b89f7054e2d3a508c551012928062a6830a93f31cfc44c43fb8b420fea4f7c5a30fe90fee4f48315062e0fec24d87a50aae1ee43dd859f185527a62e4835b07f6000a1d4c72b11ea17141d489aa93bf03a463f49d98a6a25aa289c5650a2613ea1bbc03f06ed275e39f88a09377264c1ad85c907f600624d0c4770031264e39f8795062e126c3c049398b462ec2487c04b009213fa1b7c8070b8a2b520c1c36f06ea213c28b84e282f705ec319859305b1060639588f5030606044d682d8921b0e0c2b144078852101a474c0e5181d1b7628786dc835b080c0d6464f85f6193a414c52b1051)) (q (ReplayFast.packedGroup 6 0x5bc00b816d01fa008c3b3831d05aa0a5c1628b530eed0b1628882c4852f05bc00b816d05ea16dc38f865512ce008c3b3871511d61c4c37185a7052e0b162d58772852f0eb40f6816f0ea61d74021877f066617ac2f3868b035e0e7c3b784ff0a6a23da12ec01702da003400a83b50e31034e0068015002e1c640b681a90e0605bc17a85b70e2623d40b985b105b20b6c069849b0905034e00b800d002a1c640b681b1034209ac0d980230ece05bc17a85b70e3e17cc32a8173075a115c392875d008618142fb860b0c6a05bc17a8a19024e034c4b34023802e003400a816f0e3205b417a85b70e3e17cc2d88173089211fc080802307da04a2011c01702de05b417a85b70e2623d412e8017001a005438c816f02da0bd42db87130d5e16c40b98449090223d439582c50de60f2c00b816d02de0bd42db871311ea04042d881730892120423f800d002a1c64357802311b60a5c22784a7075a1c74368875d082209ac1a5890503621102208c16f05ea282a14bc16f05ea13d4505402382de005c00680150e320bd42db871311ea1c7c2f983ad02021c74368859908220b6c14b84a7004606c409484418146130a011c26b02de0bd42db871f0be61d7402186050bee0fb409281290046016a1f6c017001a00541dac1a907690a5e0b782f50b6e1c4c47a85990822040416d826b0862005c00680150e321abc395871f0be60b1437983ad0e3a1b4422983cb09ea082c193829710460d2c06e8126869705bc011802512d10a5e3a9804313760d2c0118296864f06c419343cb8b4a1dca162c16f020212941f7844f0b32164416d8b1b09f215743b9852b15cd05ce0468053009e05cc3b384550b4e12320b9c085011e0234162892f002e05cc0b6816f05ea16dc38f85f3001a005438c887d076b126c381432f81ba2ca2162c01702e605b40b782f50b6e1c544758b5485430bd407f81a1139d05ce026804f028a0b1400a800d054205cc07a42e782de0bbc2db871f0caa01440268017001a00544b3831903da24dc37842a1802e003400a849b0e060c6437884930aa60faa0b7c16f002e003400a831106261bc438182818aa612541f5416f8e8e0234042808f145616a40b78339002e005400682810e0612643bf8017002a0034385808f011a0214197849b125d0a0600b8015001a0c5c385423f8e4a011405c416f94ce1d1a058c3150e8501ce058816f106601cc45981d30ee60dac1b287d505460cf451d87de82ef14dc1b282ad07fd05c61428578820f174413288e10a9218fc11f40b591d6100421f8aa311fe07dc36a40b1816201cc24b88b28163227408388bb0f3a011441980b5118a0384058817711a216e438f86550be605c41518a450fbd05c63ce80451066038405a88c5016201cc459877302e20dac1b182cd033216f40f68a0505020154118417780e622cc3b982af05420dac1da85bd0f7e0cec4854171856a0adc54787fc816b01cc45980b5092e2272083c07307da22ca05ac79d01c202c44438771108202d43fe80bd9452292a05ac5b1127102c63ce82fb05da23142d187fc80e701cc058879d0c4a0bec46240b180e602d43fe82ef0162231205ac0730b46231417c88330ee602d4437806d02920eac45485a9118e129405e80f905ce044c0b887d5113a08e411885bb0a1207b445d85b30e261c54357894d13da113a05ec77300e6168c46282f9106602d44378149115216a446384a5075601b41e582cf023e255c5f5813d028a033c221889d02e2292c5a586a711d60e8436687150d1612f458185b30c32100c28488d1020e2a044ba80bd0e0905c61e589b50d621abc4758713154a16cc3df8a6111a1052603681170cfa255c5f540b58b4623141e588c3081a14742d9871d0da212f42d488c7094a16bc45440ab888211140a34073816a15b43ce877300e60c6418987df10320a8c29b40738f7e125444a807310320c4436040738796230c2b6879d016223143df85b70e2a253438988f5016a221c42987710aa61f7c0a4817102ee27243fe878d118e02ac184823d0aa222ec46881f509ce13842678072815727243fe81c70ee60c741ff87550156291a0a4c0b50f7e154c3ef849b113a15b43ce80b1118a16dc38a88eb11fe253438981c70aa20524463878d867e29920a4c3cb110e1dc445d88d103ea13843c684e7019e03941c18179099a0524245416f862a0c5c3ef8aa90f7d02c605880b5947220cc44a8317092a1efa058c841089216c43b98939016a22542a987df06220c6440c87bf0a6e280441e81c7107605bc058813c816b1dcc24a87bf06320c4c3ef8819055214dc05a8a56948b07d45f04a3990660c54360c5530fbd15b653a811f09721dcc51c87bf06320c4c0d487df10320aa42b686c1118a16dc38e86d1097e127c1e5855911a222ec2a98575112a2e7424988c7148a2272360c553112a123c24989c9113a1ff42d086c094731dcc55487df062228e2554c4950aa6225254ec53d0b7d2a660e3806d08c6051a3c6c5b30e2a23ac551843309721724001894d0e261abc4438853127e2ad41c083830d0a0e843c68c4b11512a5e2f38a9d1235291607183cb118616cc38a88eb087e0e1452588a9129a243455189ff11fe1c6c35d87130e56214c3b88a45033a06ac54b8adb09761602522c3cb118616cc38e86d10e261cac44388530ee2) (ReplayFast.packedGroup 6 0xa8c2cb43418f32140415187db010a06fc0bb8311102908fe157823f06c60d0427545a582de0da2280cba90f760c4c27a881489fb0adc07280e301ae21542f0830082d720bc14988b70f320bec2db871511d61c7c2f987130e561b8c070816b024a049c0cc89ff013e18cc2808815067227241b08bf305ce088411482070a2213f2280c76910fe0c4c55b81b882d70a4c45b82fb0b6e1c5447587130e5603843b480f912ae140440a8313156e0c4454f87bb0fb605ac1518361063a05bc04c870c8a0303e4371833905d20b9c2d782070a2215941aa8501114913f62b28a7b09fa23dc458459f84aa160a2cbc3190fb515e608982e88aeb159417788e10ae729ac4984549843a1412149c2931132152439f802e8a930a4c01788990a6e20bc2a4879901c21da443f85a1114a168c3fc8bdd017915262a4898910d5152645885490fb6092446e85a1114a10a41c084370d4626dc26581d88a931684452842903ea262443586dd03b114de2ac85510fb623f424a853685271524149456d862223722a4c5530a7f1f6c24d853786321eea03dc07b0dc914ae2a982928a530e745188aff13c50ffe1ad893b07fd13c635786e309e1092615484f5037e067a109c2490425149e1568a368a4b02141b04523891e2b72290c4eb146e023c3e7400d801a29f20bbc00d02ed052600681488267003409942a9801a0aa2198c00d0661141e006850686ef00341bb44f5801a14da1d4c00d075113be00684f4853f003414f4277801a09da275c00d17d5117600687f287ff00343c9418d801a06321f3c00d0eb50f96006874882d700340b542b3801a1bfa11fc00d0de906ce00686d2833f003434f4193801a0f920b9c00d12c105be006867a82db00343344161801a196a091c00d05650486006819281a700342de4097801a165a047c00d07fd02360068096810b00343ea4053906a014c3e0833f14ca01ce24a8adc80a720d419f831914261f82028c2170501013602389b8808712a431984be804703645994019801a008c388835b07ce172400c8043047d008e1ad8022808712e414940238e160c5c006870b008a1c941f38094802f14ec20e8b9e802b0e7428a8565024603e44078658801b008c00b800d002a05cc00b800d002a008c026853d0dd201cc0b080430e322aec027c5a10e11013600b800d002a010c38c816102421bcc028804d004608dc039808501a6109c02985a10e122aec37483d707a611b427583988087008c00b8015001a013c23b8711010a023c0468469125e11cc374845d0e1210a40b7875d00860bb40708a29165a1bdc0398533173220fc35c81ed033d013e0b08017001a00540d98709092e013a011c0230ef501ce0b6807282e313bc0b8433189de0cc2283c4ef13e5141652d807281e313bc078450389de15d227ac60900e512362778694890718dc03941f989de07e20d6c4ef03591206414807288ab289403944458a4201ca10dc21b00e5110e2828072842f085c03943a5874a01ca220c57300e5087610e80728823140c03943ed8b4a01ca1f5c5ab00e50f2e2938072876b148c03943ab8a5201ca1a5c52b00e50b9e2d68072858b1494039429789de1c8210fc4ef043d0a06283807284bb13bc1d5424d89de14fa0ecc59f00e506ce01185a10ef505b6011859f0ef505860698776809f005c00a800d0e4a008c3bd804d009e06cc3a7896317da16fc0b687590a5214cc03981610edd06ce00b8015001a008c3bd804102e7167437940d3804604843bf804101a61d3a090c0230b3a1dea069c0230ef614e4028804d1259008e0118017001a0054069870306321bc42a9849107d5034e24c802281630df4126402382de0bbc0118017002a00340698725016205bc2db871f0caa038c4b383190241008e00b8015001a034c39280b102ca008c0b785b1059e0234042804d009e233c00c81d90b6e1c54475817317f610e20b9c4290b4e1d9a090c1ed03661bc2058c121002e003400a870b0e060a040584121801a005400b870302421d9c011817308c61d640b782ef0b6e1c7c32a89130e02071c00b800d002a1c64028804d009e04f4067896703da08c411b8289055e142451787768243008c0068015002e1c0c0e3816f009a013c17785b70e3e195409081ed17f6259a090c121036701440268936824305bc17785b70e3e195406981730b62112423d8051009a1d0c09080cf12ce07b40fa82370a6a1dba090c00d002a005c3818023038e0134027813c81a7034c0b782ef0b6e1c743688173004611bc3ac8017001a005438c849b0e060c6437882e7176a10341ab40d3802e0054006870b002e003400a849b18a9008e0b782b500461d9c0b7801702da0bd42db871d0da21c54475871f0be6195438986e311ea05cc00680150e3216c406981210e4a120c0708a05024a259c01281b3097e03840b78053009a1d4c3ae84c3162210fc20180a30b2a0dec2d583d300e6142404985cd05aa13f20d9c767002e003400a85a70de50486011876702e6115c3ac816f002e05b417a85b70e361aec00680150e3204843bb854f09260faa090c5ab0b4e01cc5be877e81a7005c0b680d30242003400a871903661d3c0d081b1033205bc17a85b70e3e195438988f502e616c4028804d12ce07b412e872509060a5c11b816f0ea61d74295853500e61dbc4ce8092852f))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec18e841481771e542ce88a30a720a0c2df80bb08e6118444b827113dd02ee29c85bf0d321edc2d0842301762cf234cc795160a27bc2d0889713f2066459e43f587e60fd42d246958622204213ec27d011919fe03582348cfb07342df467b905619ae18a831700eb01d43eb466985520d8c0ea808e8ae715cc4fe412383aa070c091465b963a016a323c553151918de5cd87aa82d7027c0dc4003800605aa1c4c003071118d60018a9688a3000c228447d800611f22bec0030af918ce00188e68127000c049460b80062d62266c00309991826001866a836f000c0db44078006101a303c0030c8d17fe0018bd68bd7000c4af41b9800606e22f3c003157d17860018ad88bb3000c48d4159800605622ddc00315690f7e00183de8ae3000c35e452780061a72283c0030bd5140e001860a89a3000c30340838006020a264c0030d31131e00185e6898b000c26844b9800625da24ec0031209126607088fa892f289c450401991da006c00e8013003112461ec83d088ff1e0c02287ca82430d8c1b282af053a048428185d88247023409184410b190e260d4838888fb0bb4514417b82fa05ea23dc049120111de176887c88eb14ec2dd446b839e149a234c6251101119e25c847a88b712e423f41d78972075a213c4b90939108e25c847c884312e4211441f8972109a20dc4b9084102d626480b483a3074405a41d583aa02d20e0c1c10169070e0e180b48833124405a43fb898a02d20e9c1d301690fe622d80b487ef11d405a43f5898e02d21f9c41f01690f6620d80b4879b106405a43c5893202d2121c46b0169073623b80b481a711a405a40bb839a02d201cc4670169000e00180bb0aa200e205dc3c507f6223c24880b50c6a18242db4039803a006c00986c4800700e405d83c507da000a05dc3fb111e02ec3f882ef11060fe41f980d3101a090c3c883cd05120abc44585170e2e156a1e6c039016a0fec44783c507da224c2b8892884870fe41f9852b1116145c4a1871b0d761602069c3fb111e02ec3f882ef11060f14283886306960fdc069894311160fb41578893111a24a41038a170f21034e01c8609016902ee1e282e680730f141fd888f0bc200e441382f90b6e1c4c39583cd0c6500e6283886307f6223c1fb83f50bfe1e4417d803908b6119c43d84f310ed00e6283886301a612643d983c506960c6418987d3101a0a8c3e7808f00d6106c05d83d9092e00e2069c1d501a607343d9831906261f4c4068243011e0c122ffc1d3135205dc3e983111019178644983c507d9141e1fd888f0bfe222c1fd888f0a0e02d42f085b70e3a1a4c1fa83f30aaa220c28d83b70702125c43b45e187f61784447463585de18ce17387f08ae31c4c38e872b0da2281c566831d1499141e1fd888f0a0e220c2b885ff8a3a25cc575450787f6223c28d860907f616cc447447388e602d21fdc1d9078b0fec41383c5111e010428343fb878a223c1fd85078b3a224a1fdc3fb0c66220c1e2888f07ea141c4458b750dca1b9c4a6873117921f4c503831d14250fee1fd83c50bfe223a319c3fb078a223c31985ff8f220bb42ff4633878a223c2d0853310f625c42ce80b5112626244318abb0ae3155444545078a7200cc33f88630c6621da1fdc3c5111e0fdc1fa83fb10ee141c4c48791008a209c2d185a10fe221ec15a8b1312f20c741f387b28a0f0fec43b83c5111e218c31988830a66141c2df85a10ae211f2319c3f907ea0fcc265850f07022d72283c3c5111e14cc4b8859d00060f1444785a110f6218c29985a312e200bc05a8abb0a0e222a1fdc3fb0c4b125c05a43fb95e21b2435783c5111e0fec01745ff8b461fc21fdc3c5111e0fdc1fc83f507e624942c8844d0b4221ea1e2c3c50bfe222a1e2c3c5016a0fec49886098e3a1b44578450188de14022b8c5710ab21f4a1e2c3c5099618243e98571863215c2304c55911051816300834906c91806042836a87f70fec44982ef0b521fc21fdc3c50b1e17842ff888b07f624c22ffc3c50996155444145e185f2209c17787f107ca06343d9831310190f161fb83f90c02220c28683c50dc61b9c38987310bfe222c2da82fb05de0be43c887f1104e0abc2d488930b9e13d42f046018aaa222c2ffc511078a1b8c2f4c713148517862e2880c8b770abc50b457189321eca1e6c325140d0f161fa83f909f5000e00185710c01000e1e68ab1079a000c1e28c58879b0f3402285bb0b7b126c45145bb8936000a2d6c2fb05f21e222d5c4eb043227444ab45978b1e29ba29fc535139914de0e785fe8a570abc27a4501871601b44ec81fd040605cc1afc0e9088d0a4e146832106bd06365ec833913920d9414e818c816b0a4c29f80b4868313ac0a242938a5602d20d2c3330ad2287c3a8416b8256049c0d28976817b29644d5821101fa2b1a05ac5e9052622dc1a08899016a0abc05e87f907ca1eec5ec8313102902f617d80e1017a16da083c08f060d02f638f865512ce155445881f5110902d614988b70682226445a816b0ff202f43fc88b705f622e42db87130e3e1c5438d86550d761da4425887f016a14dc45840b591d62c442ca80e113fe23fc4b3872b05f6145c0fa81f1016a06bc2b08107154102f617d80e10ed221fc2d380bd114905ae45a83411132047c1ad816b068a14041b1416b82d622e2280c3e50f76) (q (ReplayFast.packedGroup 6 0xfdc0a243538b6629ac542427f84fe00321a8cc570de50bae252835484ff03dc2d541e986d22dc404241c1873a14542788c4e83730b841b0419780ce16920b6c1130a4905ae45588af1506204a081c5af020504a64518489154a1f12081c0e901bb1c24374805d0de5029e188893a814b1f2418987a4814716cc47189e0814316cc389872b0b2e174204fc1d10382023202bc315061e206c3f083170f82065c24d889f008a1e7c05c88cb15ae00e60738b2702da0d441a981c514a500b6081878105ea04042db871311ea0bac3aa87ab063a1054081878102020bd42db871f0be6029409480830e2623d41758755066a1cf4199816b01a2037404f8655019e1abc38a88eb005a1edc505820713561ea438d86bb129a1eb422485c90f8200e402b849d098e029c1d685e30f7a0e9c10583b504fe0a0202bc0a10146015c2c287b10aba17342b2834b03d1029e26385e303c61382052c08302061e0408082f50b6e1c4c47a82eb0f561d5419a873d0e3e17cc199816b0caa033c357871511d600b43db831d0e361aec0cc81b9014a029c5a987c10072161a117c22f0a4d00e628b851d0f7a1ec41c58039088d027e081878102020bd42db871311ea1cf43aa83350e3e0ccc04185f305d60b2c0b5402d82020bd421489d501c228c44b38127024a00b41d8809f09390b6e1fb8a408207047c04181030f820b6c192c1d316790b6e3d580b9062a0d5c3d24103810611a417785b70e2a23ac389872b11ea1cf43d6808308521cfc3d581d302ee1ea42ba89ab14b226dc55b810303c610e410880e5158d05760ae830885ab10c4081844e85a3182c58d42a98e560aa41d08b1b0d0a17042b842a98b961c1c1dd8543074209ce34384c882d316dc2798a150e3a0ebc44840f7853a13aa041c4a504e60c9416882a901ee0ccc04185b30e261abc38e86d10e2a23ac38f865505de265c16a81690f56126c1c8882a85ab20d40fa84ae81071294139831d064a0cb41688083055216cc38e86d10e261abc07b82db0e2a23ac19982d5094a14ac2058391856610a421b8a5f0c410b6e3c487190f3d03de15485b30e3a1b44168827306660cd425282b301ed0aa6139832d05de05441398083064a0aa425282ef0b6e1c4c3578c5b0892318438e86d10a120b4418e841107220b6c4cb851b14e218721c8c4a504e60c9416882a905de16dc38986af0892318418e80830e3a1b440f6841118b623d428485b10a560e4422983ad12fe13b448f889f08ce0e542b78061111203e40a1445383da1424438806d0a0a2e0c30e82071276147c50581f303de30dc3774391894a09cc19282d105520bbc2db87130d5e1124630831d01061c74368841118b623d4284851d0a2e0e440f6886d00da14145c1820704360a8c50584eb0fba03e40a281f303de11bc316889a87231474139831d064a0b4415482ef0b6e020c0f684a50e261abc38e86d108923184208852b0b9214242ac84ed06f6154450a845312d627041c883a702be064c13f805088a7219c396850505a6057c10b819285b707b4284851d0a2e2094418855912d61f2c16d882a8823316c0f687890e321e7c28e85170f1e1e6c2ac84450f061e5416dc1f303de18b2154c2ef05510b56317880485a7080c29f42b3856612fa154c273094a16dc38986af18b61c74368871f0caa020c1998335064a12fc25e80a7036e05a60b489fa83d3081c16a8b3b050103de25287130d5e316c2248c610e3a1b4439582a90f5e188451080f70ac207a2154c71d0da23122041c4a5020229fc38986af08a60e6c47a82f504e60b4c16d820705a21cac2278591163615741408333066a316c38e86d10e3e17cc19380830c7a1ebc2ca8715129a08440ee82a90a1213841da83cb11790b4613984a505a20bd408085b70e2623d4357872b05a6113c22982db0b2213e458d42d38b320b4c22743bb8e561abc252859509ee1132168c2d10e262642168c4110e4210a4139832d064a0c7425286af0dc61cac4da8c4b05a20b4c16a85b70e2a23ac27b83bb0a1a2a943a189970e8e1e7c3e081c70dfe0d823a3c52b0aaa1e6a27bc58f09ee2c6a3a1c787100a206c3d482af17511c8613984a514861444389872106511046139832d064a0c7425282ef0b6e1c4c38e86d108220ca4288872185aa0d52208c4a50822201440d8719855e2fda208c71908221e543cf854f01391c66415849b06ae26143d544118a56102e48f889e84e70bbc13942dd80da11bc0a3427384e6129422488f50d5e1cac16e8c6111aa263c2ea89ad020a16442e185c105ae16dc226826d0e3a13e4368840b09790ace05384bc85531b44426425f83a60da211dc2af05660d8a0b5c12502d6049a056c2a905460634509808f015a02bc12f823104760a5c20847178aa6253a388c54f0cbd1c3607089668e0b0acc0e145f5883217d213ac275043d1bfe04282ad02a6041a37ac21b12f518ae475894d1629122607580e70de505362e282bd10aa178c57c862b09120c4c0a646f18686046417446d588321cb2369c16f06c51b1604c809280bb129402e46c19346245c54144738a7a11cc2df46bd8692058404281d506d50ace0b781d50019070e1b183650386021213ec19104f90a6e15984eb068e0a6c1b1469f83860754046469d94d6173a34cc3cd07ad11861f980b4817702ec2bd89828177) (ReplayFast.packedGroup 6 0x18c1bb8031006e0b9c12e800d00fe021411c85b1022e0932031c037003e0b9c12e800d00fe021411c8015086609fc00881fd00c614ec05085370732045a050c00d00fe021411c80630a7609fc0fe81fb0062005401b801f025e043c07c850908660b9c0f6812d14920d84545831d068a17b40f48b790b66028438988ab0d5e314a031c00d00fe021413b823880bb018c02e824a80c721d43d88c5316862a9201bc01f001a01fc04281d3025e0b941b0401f801a01fc042823900620b9c2d8827f00c6007c1fb84e90499007e031800d006e007c08782e906720c7417180e700fe16a404282390a1200c400a843305ce16cc11287130e2a1cac475816b137e04a2031c00d002a10cc01885b100c500de0068015086600c42d8803700c711d4233823a806f09fc0fe81fb0266003403f80850472142401882e70b6209341fb8361063a0d1419c81e90bda16cc389872b02d62de454289bf1035007e099800d00fe021411c8031002a10cc17385b104fe007c2d28203006e0f2423383f30499007e3848133001a01fc04282390a1200c400a82e704fe16cc38986af0e56007c07c8a31073a1ba429a81b30409007e38482e705d20c741a283390de620245428a830476007a01bc0370ec5003610c84eb0019005600a895509d602ac03180ed0e4a043c17180e70f6e044c08182e882270ce4189881082072f4c13f40ed802a255413f803b05c6044c042808d04720b844e3406381562554275827f00c600ec1718113010a06e411c40ab84fe07944be808500ff0d0c2bc406380fe090c031823f05ce16bc38480ab055e007c2d483508157018c03f82430472081c11f82e70b5e1c243748031038203e417185a9020501fe031823f05ce16bc4aa84eb006204bc5b880f9010a25f411c86e90e12081c0e0406385ce16bc12e823f12aa13ac237806316e205cc042897c802b0b9c018827f0a1208b400a81490a7614d412e813504be11bc03f83d1080602ac2d4841f006209fc0f682e701da0c7419c85ed03cd089640d83130f8102862b280a083d3230445e8675102d079e4de88c1117a1b0440b40ed839e0d82055c2e70292097423783d103a60f640b781e880ff1d2c29a827f044a08b4284837b06ee0f0c0f381fb015616a4018814905ce09fc0f6807f039e13ac0b782870aba0c1436c88c1114e205c2e285ef163501fe16e80ed00fe11ac2d240ab83a602aa12fc0150a7614d444f889b006209fc0f682e702db302c50d413584ba00fc01d81ff026a227c44d87d71792253438a8a1a826b11bc1a08537022f107c1e8401584fe089411680310b620b9c0b68015026a0e9c101803b006e093417185a9022e228c44b805d03a6097c0a3816f07ea28da1d3c27f006208b42d882e70e4a07ec0fe85af049a225c2d488a300ba097c0b783e507e601fc235413580620b9c08785af05d216a444b831d0672228c408805d0b8a08ec26c889e802b08fc09a801504ee00d62d486f2802b04d411f82e70b5e05b401885b104fe005438481fb03fa1f641d3824c802b172411f82e70b5e09fc112822d00620ebc0e9824306822dc40768035032612dc1d8801f002a17a21d8c1d304be11840b7403583a609fc11680310b620b9c0fd81fd049a097c0b783f300690ebe018805d05cd04d601885b105ce09fc1018134874f14ac18888128683074c121814682db09fc433823f04ee1ba4101816c84ef09fc0fe816c847f043c07482e282db0b9c01885b1026b08fc126412f92ae0d02018c5a3006221cc09a81c7025e03b416e412f826a09fc0978bbf117e0b9c265803110e6052445688a1085209dc5a481e503f611d43f188c917921b5c0b68345067223344db865c82db0b9c13f812f177e22fc09a88a104ee2d240fd87e3006221cc0f2847511922f2436b86af029222b4214895b02da03e448e844e84ef04d4018887300da0b8c089808505ca30c209ac7c307c204bc018887304fe04d41bb870f04ee00ec595427784fe04bc19c87c3006221cc0368a4905c609dc1cbc5a911990b8e4ab84eb027909de0188873029222b4450842901f205b42528aa51686113a0b6c1d302d904d619c827f03ce0c12097c03110e601b4087895709d604f407380c90f860c4c4e4865c806316bc13f81ed05ce0e9c07c810f022602140188133025e22b41ce8bbf117e132c28783971142090c53c88cd07de1ac44a684e0825f0e9c01881350266044c042810f075a09fc17381cd14f209dc097820303fa007c1a88708825f0e9c0898031026604d413b82e7010a29e40e6847101f209fc0f6812f00be0b8c1cbc39d14622bfc3934277810a06e413b412f806209fc0f682e718ce229c1c084cb0a1e138c36f85f113ba0f943dc40318b4600c202fc8c1157622f2018c031075e13ac4aa83a7025a071c0e9827f05ce22b43e1839d075a16a448e88cd12f22aec45088c90a5e017a018c3a7021e0eb413f81ed05ce00c409785a3115a1c3c0fe88bf072e10bc45043af874e0b940b643a792ae13ac111814504fe255c2758bdf0b4622b41d38243114209fc4ab84eb044604f42d488cd019e0b9c19c865d047623242588bff117d0e9e2d1827f12ae13ac111813d075a119c21989df01da261c634422384fe088c033816f05d10b8e17188a2872b07e43e2435792561aac43940ef81d203bc384435580da))) (q (q (ReplayFast.packedGroup 6 0x1f1c312815b01ef124c4e24097812e1f6401b87c701420bbc07b87d70226020c0e080a1012e1f6401b87c70226020c08187dd021a1f2c28485170a1a1f841e682af02e1044e3f281af03a204d408941d1835e028404b87d901ee1f5c01b87c705de07061e28a350f4906be3f280f70fae028404b87d9006e1f1c17782b5075a1f343a0814f178e12543ee89c5121204d450d89eb0e261c5450a82cb01ae1abc4a6838309c230a426684cf02d71284316414f821a1f2c3d284270626123c3e4833f060d03de04b87d9021a1f2c01b87c70142189404187e509361e94249831310a21e343e44097812e115c3eb84630f060fe422480370f8e02843e6874101ee1e940b581178352038415a82f512521c4c38f87150e3a1c6c1c4864f11ea04bc32a85f311d61b4435d832f03e210fc5de84170986178c26e8413034a131a07bc165012e115c3eb84630f0602845e387dd01ee14341f540f7806e1f1c15a80a105ea04343e687410b72126438a88eb177a06bc333831b02d60cb40e84097814207043eb8449012e1e9407b8783022e0fac265850d006e1f1c17a85b90e2a253427081ed09be0e141c188eb01b607c421c80a1006e1f1c17a85b90e3e17cc38986e301b60eb408687cd0e820ac42038207041a1f8449d80030a760b0a08bc0370f8e02843e687410fba0e2408140f7812e1e9408b810d0f96031627a80f702ed025e04b878303ca02840e087d701c200dc3e382ef056a04345e387dd02ca1f343a085a70fca0cb419a85b706361c4c38f87150cce199432a88eb0c4e0b34551814f018a06ba0f2c0970f0600dc3e380a1021a2f1c3ee81c10fae05943e6874102d6074607082ef056a16dc389871f0e2a23d4331872b0caa23ac16c832f059a077c55180fd03e206bc31986670b820c6c2e980bd0ba1025e08687cb038e074404b835483a3045408687cb038e18020e0c49b0f4a045c05080370f8e0bbc2498b8f138a21443ee8a651286169c1f5831d0e261f94288872b11ea15942b985930cb20b6442c85d48373021450b41b78436285a09ac135014104be0d08335025d065e26a80a10fa2103c28d893c82e3048c1b5415b85ea05360d48946826b14341f641318a22159a086cbfd02621f742bd84ab021a1cfc3f2885107da15040ad814d0e361aec09880a10a2e15dc0868715129a1c4c35788f5006e1f1c17987cd0e8204d461484cb09be0e0c0b887d911ae2b0426382d5035d05c6086873f02d7169c3f2415b862e0f143d2414d814200dc53687c6829323fc2ef88e905fe259a09ac6e311ea23641068321182104ce581832305b1042e0da810a82630c5c3d28495138904be07f81810952062a05fcaf709760e4421c80bf021104b6177813d01f2195c3aa4097838e00dc3e380a100da051423187d901061f945a38096817b0bd452c826d135603f415e832f0656259c0ee814d0ad602f208cc58302321602052c2bf04c101a601b87c705de0282031c42907ee0224034806315d2051a01bc0a5006d04a62c1858104ca04660548606821b04343eb4037806e11fc3eb87cb021b126c62c40ed89f613fc136820e806f16a43e58c59023e00dc3f240dd8946170c1d98b4d0566010c0db40a181ba03b405087c7014b0f940c680a481431f8c06e82ed021a1e9447283e7168e05843f2831d014209c406e410d8fc60434472411786261f22086c7e301ba02840d484770c3e1b342ce89110fc9028608680a08227040c3ee410d8fc603742d187c70b421f6408081030fba18943eb852908e61f42081c419171d03ce23e8b2c81db0a3c3e540dd8f061f8c06e859d0fc9037605087e301ba14cc3ee853d0fa214e43f080410f9603b40e986250fae00343e384cb02ee16843e487d9057a1714214859a81db168460140dd81421f8c06e859d0fca01044c485bf176e2a6c3e587d108e21f64601852b073a1f5c21485550f92312c3ee82bd0b8a1adc265863081bb19f43f140a183b21f8a02ec0a100ba0d8c19c865d07ca2fd2066c39d0aca175c39a87330d6e1a6c22685950a2502e62c6854b02e1028605087a101720374439828905ce028415782a3010a0ab446487e301da085411382210452043445f81030e1e04644ec89c30aa2056c06689b101e504365a28396820716bc1c7825d07a6270c20f841881db0b9c06e8873010a0d0c15187e3055e232415682890de20ba40ca85a9119a2d1445f8535177e08dc03285510e1e07ac083825081bb0b9c02e82af119216bc45685a9119a2aec38240b9851e20da055c6530ca217c44788562807f14ec01f40a18062017602e883680ff154400d4063811a2c1c0e88491028a0e6c3b5405d80820e5a01fc06d07ee1a6201dc017007e0a7a01ac5af001a20b418a8035001a20b41878813069e1f645348259163e248a01ac0350f7222bc006882d023e00de24d80b8806b003418b882c803f0a64086401580c2293a006c27f001a08ac1118131032d00362d7800d00fe021411c85090062005413f801f025e03e4087803700c6017401d87090b661c4c3578c53006901760318031002a007c097810f001a01fc04282390a1209fc0a381c700ba080c38487030b6624d4552405d803e051c0e380630062005401b812f021e03e400682e704fe07b405084750b5203740ff805d0f720c643ec40a1803e14dc13f812f021e) (ReplayFast.packedGroup 6 0x1f420c88f880fb020c08b4073844a018612f80610f3e029c46482fb0b6e1c7c32a807d103606343ff82b5123e227c07082cd00e600840fa88bd092a154456e40738aa601ca03ec0610f3e029c46482fb00fa232c2db871f0caa1c4c395866311ea215c3ba83e50ffe23842ee80b106220b2c01080bd159d02c617d85b70e3e19544fd80e10936227a03ec0610f3e126c44f8045106a117406183fe80c3029c464806100ae20d400687ff05de0ad41e280cf03ca232c04185b711561c4c38f88f50caa0b340f6807d063a1d4410380b10462019c09c806d011e0ea440d40b180ae20d4042893b067a030a03ec057106a071c621836100420c4437f881a80c30f1402b883503ca232c05388c9001a1ffc0e380831156018412980b106c20214156829d022a0d3403e815301870c4440d40b1814e232400687ff063a04b41888067011e206a030c0a71192015c41a800d0ffe018417781e50b6e1c7434987130e56198c47a88cb010622ac54c887108b2227c15a81c7023e059442b87750042310c18e812d0eaa1d444c0805500ce023c40d85c511c22ae42ee826d01860c040f08547080a090431f86410d0e02c41ef406180ae20d40e385370282051c03080a71192015c41a800d0ffe0bbc07c81c70b6e1c4c47a8755063a310c1b0807d032a021212fc0571069029e05385b10b3a097a053c5b106b60b44137879f014e0b0c3e0426f85a216c416b82bf04dd0b5e3e085b108ba197424a831113890b4648f8260814f1e7c1ad85b108ba2ea4053865c816b073421280b4858720d416188c905a20b6413b8aa5117a22ac4ee846505ad0b6635186af0b4222ac25285a1115626240ec838d10e10b5e54e887085a3079446542c391920734161892711790b0e0e685bf0a12074c07183ab131221c41c085a11156276c48a839d0d52127c3488c0701690afe3568655008a20d406c83190626008432e85530a4627243ff8bbb13f607b405642778ab209da137caa50b4222aa03dc07b14f508de4578041018a20b2100c4a5046d07ee118823300da09320c4c26d04de1d420c3c189030d059e29a8500829700d43f440c18856128c2e183db040216cc2b487130e2a1c74395848b11d61b4402181fb154610dc42682b3097e131c34086290056059c06085e314aa052a15ec5650a220802158c59f02310aae2e08af285531e0408087b8828b10ac57b86190a4d031e0a280c7028d053e26587130e361b8c39586bb16ea23640a7409d8aa60272153c9930f110a7e5e2844c853723fc319428f811202440eb40cb8a2212942e280ca850f1af40e140a38a2e028a13fc2b50a2e16d438f8655133a1c544a687130d5e2a9c4308c2909c2133c2284271878a09c43c0855304ef0c640104123879a0b14091427188322e4209ac25308660d6c09a810306220c643d485b70f4e1ee43c08713056a040447a82d9063a299404a42678b0e099c2c042018d3a16ca0c5c53504022e0a0aec33d02b9060639588f509520cd4581818102f6062a130c0bb113d097e46580410cf10966460804110610946022879a84970fac45742438b6216840178041105908fe1388333066a0404252856514ee0ca4359861b0d921cc4565832705a108de48c8aa4845b132c5598aaa84570384214847d087108a61008020844f1634059c42106060224059822392fa087a110c85d0b0108562538b94841f129439586af163606bc2ea85930b220aa42264205894a1cac3718565099626fc1948aab035e02dc0c285c50a4e19b419b41fb969a0acc26841b3836600820f5c2ab004100c62d8803083d31a1c26341e78bbe17820f2c60509d60d1c39d409381261f0c3de802f03ca076415b85c5023a132c4f886e5129a18345e48429027f008409f87b683cb1ec408e898908e61e0425a85a3005e2c343d3416189960e041c1840681330bec1778781001a1e9a049c7bd03ca1e9c17785b70e3e1954389872b03ce1f140f4878111ea0af428b87ad06220cbc01082a3027e1edc24c81ed03d600dc0cc87b106ce0c740b082d70132081c049834b0cfd07ae28b82ef093207c407085b70e3e195439e87ad065e1c6c35d85f303d6281409280fd0bbe17e45d741eb806e1edc4a3862483d30c4414d802083cf07943d3802d0f720cb454183ea83cb00343c082fb0b6e1c4c39585a90e0a1f142e282e70aca2c6c2d787b883a3156401041c1862631320dac5a9036a0f943e241b58b5206344e940ed8d221a6c07641af89462d420cbc1a3036a134205bc26f016d03b607689b30bfa18f202ccbad00b105de00687ee82e3145c034414f8aca0e7c34589a30b0602a42048507066a17aa09ac0210227126c08940a18142161a089c82b08ba1a52086c5a11841040e5e08a510f4103de02f88a6814309544b4409780ba2002034c1f509cd008604b80690042126c3eb80a10fa22f1c3ee840f0a3616e438a894d11d60a9a01bca630e2a23ac070899e8043025c3e880f70fae1e9407183130f9200dc3c18103032e1f7405087cd0e82053c5c787230fca121428e840d128e16d449e819d03561c6c1be86bb0041040e08687cb03a605da01bc0970fa2038c01b87c70142040c0cb815b0e45040e04b87d10142040c4eb87dc81ef1e9404b87d1021a1f2c05083130f92189407b81130f06251c0cc81768227028404b87d1006e)) (q (ReplayFast.packedGroup 6 0xff2078c2ef12861c544a688eb0a2e2c52034c13b005a024c177812100a6250c38e86930e2a253438988f50a2e045c451806910ea0e045b486a500aa04b2034c13b005a045c451809305de0ad4090805312861c7c32a899d0e2a253438986af11ea145c26a885f0efa0eb4036812d03ea2b9403482cd154e13841bd838301ae133c24080f1115d04b60e3809305de09bc18e8751025a081c0f084888277045c451809305de0ad4090805312861c7c32a899d0e2a23ac38986e30a2e135442f877d01c628d449e8afd12d210e4457837b03e205842404135818a207c18880bd17520c4c01641218e2200b418b8839018a274a08bc4330227254c1ad82bf01ff0c64089802c8167126c016409989d6031a049c09301321e8c41c804512a6228a04cc803001a1bea049c1b51005018e31288a280c30fdc0368b7100c500ce0718aa280630f14016c0ff005a1e0409d87c10242024c06287a8805b04ec3e080ff0242024c3d480310f861ef404c85b70e3e1954016832f056a06343d3402d805a047c019818b022d00b601887c302761f0407f812101261ea404c85b70e2623d43d6833f06721f143d3802d056a0184059403382761f0407f81210f7a00c43e180990b6e1c544a680330f6e2f241738134822f04ec3e080ff0242024c3d48309022e00cc18f418b82761f0407f812101261ea40c6811f0f4e04ec3e080ff02421ef401887c300661edc0c58903026b0fac09a418b891e0fc20b5c1890b06098c1328750827f06943038586827700cc3db854f012904860198a110f6d026604c80fe823b141c36340ff8f560c54019813e81e702f40c540f182d618ca069c28d16da0a4a03fc37b090100ce03f803301a60b9c3d340d38f8a00cc01887c3005a02ce1f587b880ff0fb4019c033145a00cc3d580310f860c5417c85b70e2a253405387c10e7e1f1403f834f0f4e07443de89bd00621f0c28680330f560be42db87130dc61c7c32a82b5133a1c544a688eb0f5a1cf416581f10166058421c40b38a1a158a03fc307060a123c2a6884880c71c5447587130d5e018c046403380fe1ea418881d10065026601880990f8501fe0c687a7056a00c43e180330aaa1f0428882ef0b6e1c6c35d81d1018a1e0403f859f093100ce01887c30f7a143405987c101a603140c680990f0200cc24c80ed83ea029a069c0b30f821ea418880a681671ef401887c301261ea4062818d0f021e9c17a85b70e2a253406981f50165034e01889bd0f8502ce3d4818d0f4e00c43e180c50f020bd42db87130dc601fc28684cb11b21c6c35d88f506b61cf405987c501a61d5419a82b081a700c43e182f50b6e1c6c35d835b0e7a03fc08c40b38f520cfc090407f80621f0c3c082f50b6e1c4c357855d0aca1f142d38b9d0f720aa424f89b4806301fc01887aa80ff076403f87bd00521f0404987a9016602ec01784730f6216843dc89f10dca253412240bb817a0b0a059c0b303b200bc01485a103f102ce29e807f00521f0404987a90f5a1cf42df80c5031a0474017846d03b21e0425a87a7047e1eda03fc0290f821eb439e853300fe16743e280b901661edc2d185a103b21e9c3dc839512a21e0425a823e817314cc23981d90b46249c06989f5107e004407840b38b3a01fc01485a103b230141ca407f845215b40fe82030e0608a40af807e80cf1c443e28319014d00ce15a82688053283c014857b006219e415783fb06d500a6019857b006219e405d857b006219e40ec80290b3a14e450782af0b4611b424d80b301720a3c24640338066168421980290846283a019c57b006219e42d182f106620762018c5b1044500a62d8857b05d200a4296859d006607642d185bf039a0abc05980b90b1a13ac09d8278805314e401482cf0b3a16c42bd802f008219e40198a0f039a00c40ec84eb055e021c05c8067084100c650781cd055e00cc29c8029059e00c41b4813b0dea09e41134031941e073415780330a7200a41678285044e0762014c029039a283a014c1d9023e16742d8857b05e6197417e80330062200c3fd87ef0b8a132c2878a0f08e2119413087f7070210a4252839d01e60e3448a829f00521ad416080ec85fb16c4179865d0af60c3c33c42f38b6215ec29582e98cf2088e020802e81e710a436e4087844608e201dc42901e5005e043801700760e62172c7390e8a00343a640b981720da2141c2fb05060172171c55105c3106447640d5885a035421c42d9817a0daa04ec09d11350b5e1c2816081bf0e1406f893e84a304545d1409d84a220c2010c09d0041062e0c58020802b0054010401f803e0082168c647004100e601c8020858719a401042bf8e2e0082056c0ad004109261248020854b148401042a38906008214cc455004109ee152802084df310c010426d85fa008212fca3f0041096e325802084a71ed4010424f981a00820afc25302bd091e50980208483094c13d42318f9e00820cfc19f004108963f6802083ff29a401041e1932a00820cac25313350506129894a80ef01dc01041398532008208bc247004104562a980208187096c010407980f2008205ec2a3004102c6129824e814f155c010407383fe008202bc05700e5014e02b80530f3e01ce03980c51069018618e86c5011d014e48f889f00e6015c41a818d0ffe01843e080a71192215c3ba80531196) (ReplayFast.packedGroup 6 0x1c7436884bf03461c54475871f0caa1c4c47a82b515da0114165835d08721d443aa8af703ba052430940398cd616dc38a88eb0d110026003866b00020be42db871511d61c7c32a871311ea0c5c18a8a3d056a27ec5768aef0cd6035c07282b50b6e1c74368871511d61c7c32a87130d5e23d402284bf056612f4099835d0ea21d5400481490c26065c084820d02d218b2004c2090416131c30a80be800f19ac2d481a6800b2a8c166893f0ce21322000c66b034e16a433581a705f216dc38a88eb0e2623d418b8001000a014c18a8a3d056a2bb4577866b062e00b40038495022a07444a040078b6e1c4c47a81870e361aec38e86d10e2a23ac38f865511de145c003810b02921342003c18901a5001618a80a680030ae400281db0cd60c3c2db871b0d761c743688715129a23ac38f86550e2623d418b802d06b6172418a80a700a6001c0ee81e3059a05540c38209023a1c1c078854107ba15140e880010a2e054404e803918be1bda000c001000a00242bb8581098e10343418a0c823b10ac21484b302160472078c005090e171c085850280130ae4004800501e22a9c21a838302161c1c24385d8800f0c5c0168315014e014c18781550b920ae400380090cd60c3c2db871d0da21c4c37188f5008a061c3a88a0b06ba234c1f6851109a6056427f855f0896051408487070c2a121c322415989a61b0a0aac7e7092a096c0aa413b83ca016a094c30d0cb9045e24a802c81570bbc0bb407b8156194c32885f111e201ec2724113912e04043fa406f805204a201fc4190226016c01f854f003100fe01489af022e15ec09d854f15c60074009801b06f2146c374803f00dd04ee08b857b0a1a27da096c38107060e140ac41178a9e00a408b89ae82530a0c5e041238c4a1b5208bc013064a09c4094811700df0f2c157836b02461a7c0ea806f0de904a617a823b162d045e2bd8ae3014e07d45d04113850e153c08b811305c1045e0148419135d044e17c8113014e07d41f68c29022715542a784191281003e2ce800e81ef1fa439f87f481030f3c58583d680f7165426b843a80bf12043fb400f8052014c00781d880af1064422400f8b62020432e807b00ae003c02d8311078a00b4071805f0b6201042d0882d09620f1a040c07b00b616c40208081019b0f1408b408188320924422407b80b6159402b850b0996003c2d88041016a17042e1807b019a07dc0f880f70dca1b8c475894d0dfa1a8426f89a30b060e0c20985710c920a54040829a81ef015c02d85b10082003c05a85c50cba17042e185910b4208dc28585650772132c48780cd03e207dc2528b3f070618cc47f86a30d5e0b5410240cd8aca142c2658bd511be1b5c36f86db0dc61cac3688701121e0ee459889a310ba104c20484a90bd605f425f407b8aca142c0fa8bc900f62a244328c150dae0124145829108121abc371872b16ea0ee4256857110ba17ac3428185136a0e7a05ac4cb016a1cbc39888eb129a0334214861117aa0b1c21c40cd8b4226244f18868816b159458d80b50b421d9205ac5b1008215942e784a90ba22c6c05a850b09961b5c36d86e30e022dd405b8b7d13460e7c20981e8816b159428584cb13c62f245ea86a109be07dc0f880b50dfa04a205ac50b09961b8c5ba8161073e1c1c5c48684813301b450b82a3043602640b940a1830e05ec5b3405f83a60b6202bc05708ca073423c8029014221b4453805f03b1028600789a108f210cc2d881d9001a14cc0d6883f0452024e06283e280af262402b4063894a1594552820103561a8c353819d0e561b3458d89bf15960ccc30540578052015c2d081d9124e024a02bc5b100ae249c12c40578b6200a402d81d30b4616840ec8057018a249c32e886d0ff6229c2e2832d019a127c05a8a5d138d00f641d830a801f016c2d880410052014c007882b0b4207644c4889710ce2aec0e681d30cfa249c44d89f10dca253403182d8801f00a4029805b001e07644c480670c49003e238802900a616c42d185a103b218942498989124e00f4062800f0cba03a4188811504a60d44491409381ee21b2034c02900a5019e2d88041104a2aec12140638052227c49383ab1792226a02dc05b005e2332001c19b02d6000c5d6849c80b7028404982ef056a01a43d180671196145c031849903ea016c08a85f48143230402d81d1063221e2031c06300b7019c465805b0a2e144428e88c110ea0284451844501fe08a2050c0690f46019c465805b0a2e23042888509012629fc38a88eb0e3e195417782b501c20b340f684ed06f62514125405b80d21e8c049806714fe1c6c35d871511d61c7c32a871311ea232c17782b50efa044c16682a100b607bc07f80a103e6104c0b585e680b7024c03487a300ce232c0898a7f0e3e17cc42f877d025a00b423b8115004a0e244a788a2804b0bbc53f871f0caa0ad416685f3035204ac012802301fa1c7436881f10bbe056c2fc84c30826016a096c09300d21e8c03388cb0226217c2de812d05420bbc53f871f0caa0ad4166871b0d7617cc38988f5024f0cbc01b81f102d604d425c849d024d04d60d88bad140904860d88bad0255044e03487a301c2044c45140ff862a03fa034c06914e604d441c4117863200b2034c0691182045c090802c825b2304090c5510cbd045e0348277118101a609d802d00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x77c0024017812a014c01280170002153c31b4145804a01f415389290e3e19540aa80fe812b051404a400581c200120a2c07d03ea020204ac319012a014a092c07708d5016e1c384e115da133202bc34b170500de09281210971009601b81b100ae01f408a87290926004c00d801d138a19bc1b6805b004200bc1368145004a2f8a01bc1ad00b6056402b81b1006e01f40e1879510861d840da87f5004a01fa0e1c037036a06c403e81510b62040c28685b90e2a23ac57784cb0e261b8c4878b05080224f421c81f105ae01fa0acc1b1006e06b4123815907c1016e0d8803705b2091c0e7805a81a702f406941bd899a13820ddc1170e59037e28584cb13f6194c328896f0be223c40ef8aa3154e037c54984c8831f01b41a5818f028d06761a582dd09d60a74058417d82fa06720dbc00d0fe906ce2d881450205063e0c78085016106c618c81ad806e06b4156808500b605f41b241ad86d60d8c0bd805a834f025c081849713f5025608b8094832f0c640cb41a5830e0d8a0cbc16906ca065c0694035806a017a0c3c9a5010d00de03e8037034a069c0c3815105de07d461441a78076069618a803682e7164410a4027804e137a01bc001006d047607580e70e1d00de01b807f814e014a012c0d9004900de01b82510cf500de03e8057006e01fa05fc2670c1d00de01d882105f6156c070871f0e2a1c742f988eb0da2049c01b8aa5004610fc3278bbd009b2c0c1c281f1009900de3a688210076049c3f480e10ab61c5447581df129a1c4c37182fb0a2e06940b980bf100a0adc24c803703e2047458841a5807603842ad871511d6066e1f58a4b1059049e2ad871b0d761c7c2f986550e2623d407082fb0a2e0ad44b482a1024d01fe02b807d00fe061e0a287e882e70e140fb8964811b05cc0c3808c83130e044f2407f8076145c2d9871511d61c4c37188210e9a01fc0c480e3087210fc0cd896880ff1d34410803b0a2e1e242d9871511d61c74349871b0d760bbc38f8655056a267402c882503122a94071843f00fe20b20d1c3830c55016628b838112b20e4c08481f10bb617dc02c419f87d6211a03cc0790e1d02fe05f8636833707c416b416385ae10fa098c779115a200411588a0813f04c403e405780ae070c02b819b00b5015e000805680c3027c030803482bb16b4061415583ea1c32098c51700a5015e066805681870e1c24c403b807620da05fc15503fd01f603e8001106101f603e87fb031a205c0e08311033d01f60ae81a70f3602fc0d180c3109e1db403e813082bb226c07f849302c504c605f80c30346020c45381a70f3624a438f871305f604bc38d86bb0e2a23ac32a80e1154627ec0ae8255035a213c3b6813107d502fe0d3879b0346030c427876d034a0c641898115102e25040c684930ff602fc44d41a5836206943fd818d033e0c4440b41b1913603fc39441ad822e27da0d2c1a70f361db41158149114d068e06681a2818722fc06181a70f361db41f180ff031a1fec11585a1114d030e08a894102ba0694056c0ad01861d7a0d3c0c5102e0c440628817062605720d2c313102d068e20c8163822a25020a9c169027a00b408b8162820f041c0a9808c833f06cc0be817b033e1b4a0cec17b0119066e0ea8b2e832f0ab402d415d822a045c4a0415b92fe014c45f851910e500460088b8104ea248205fc2f50c060e22058c1b709d5006624981150031016e02d815b0119027617c8a1c810314342f689bc80df005c0a8403f87d20244058815c802f005c03782af06d60d8c0c882c5010216341e080bf007d020622084431446023201fc41d0b1625b40464017807e027403785550436020400b808c81030abc20a819106d500fe04e806f0aaa0b1401f802905021624040847507d6116a04ec03f013a124c2a783eb1246020c1738be280df029c03780ed886603fa037c06f014e01ee18c811680730abc01488a10702029c18c803901a6125a01cc0a703ea01ec4fd83110071034e0b4836a80df153c39b872d0af627dc014857b0d7e1be438a88eb13ba0b9c13482ef01da256201cc57b0cba14ac037803880d70f541e7806b083d00ee01d80ff108a00ec249867a81170ca430d4067881a1594045403b8b4220b406988250e9a19cc03388310076003c3c4418b881a022a069c74d131216843c4882d045619ca033c2e3001e1e240ec867910421d342d1802f0486019c3f480d3047d062608b884482f303ac073870a80070364001416582ca075a07ac16501e900b60bc802c830f06ec016417d837a00b203bc077005905d60ba802c80f301e401640eb81d600b20bdc1cb005905ce0e2802c82d3071c01640e781ce00b20abc1570059054e0a9802c82c317241ac405b8692016a0adc34700b5056619f805a82ab0d3c02d415187da016a0a4c5a700b505162d4805a82670bbc13f411d8b2a101a085c0bd0549042628e86a480cf019c0174027804e196a024c2f9009103c622c835e81a712d45e040bf87961bd204ec02905ed025601489ae80930bbc0a54047807e014a022c873005221c201cc7a100521e7a000c315022a0c5c016849506b600e418b8095062e00b424a83c50002167435f40398032016a004c449075a01b41ab8b83010a06fc33b4001862a0002003c0470092282c3a240018012001c335800105f20c5c01c8a3d0b6e) (ReplayFast.packedGroup 6 0xf60c683e0805b001416c80af0112091c0c880bd004a021c0b0853d015a1b2a015c00505b2091c18e807d0a16132c01280bd012a05ec32e827d15061cbc4a68175049d000e0018097002a1e8445087790079000e450802500fa005c02985650316009400b80530aca00144f4803b002a1e8404b88a10ef2216c05e807d0056036c0d4850b05da0ad406f890903e2000a015c0250aca1e8402e80970ef2216c03e810301c20ad406f81f10056025432e4003805a2a1c21f82d70dda1b8c2f986610dfa000a016c50b09961a8c35686a90dc617cc35d88d9006d00ae012856500fa142c26585c511c21cbc39988eb0c1a1a6c0b14017800a029a00ac017002a07644504015802e076403e80150702005c1d6802513d200ec04b806f00a6056c206802b13ba1aa435386910d761b341db845f1892130c25e817f017d00ae2068025075a27a401d806f02b6001403e8381017a05a41b0831d0082197401585c5115a119c4c7802d0e6a01545bd4041811e0cec03b841b021500ae00280bd02d20d8418e840d004a0eb4037815b0ef2216c03e83810cba00ac02a83bf0d1a1a3c331872b11d6253455c85dd13020aac55b803903e2139a01cc393004a1714002807d09fa077c49f81f70c6500ae0b4802b023a04f40a9811100f100b60b48147023a00ae10b81e0802f00540128017114204340344017802a01f4012801700ce01a200bc07d002a0e0428784cb004a27a401d8005017a0eb404b801700a6093406980e313ba2b7c354805511e2241a00bc02513d200ec01c807c802b00b4015801503b221ca00ac005005a00ac01289e9007602f400b806d0696076400a8a1707d60a8c0588097040e22b438782b5094a0d8418e804101f2041409e80e704022a944bc81ab0d461ebc3958b62808304dc16f402d91422624433402b800a00944f4803b002e01f40158873016a0924504402b804a27a401d800d000a02f400b807d00da00ac23c892b10b61de404b8429094a018c15a822d02d217141b0865d030e023c1e481248057262401289e9007600b400280e3017a005c2bd807d10b61de404b8063005607b40fb81f103f6081c53d86e50dd61b9c47586d10e6227fc06a845f03ce27f2015c02513d200ec0028017005601f426580250aca2f5446f86d70db61b8c395870116ea0ee44878b31035e268c1cf8409082601c2016c03b000a034a015c005002e01f4284850b017a005404c804110e5005e0348053008a01740f5853b00de01b40d2400b89a2131c2ef863b04223092002c00500fa005c01681f5014603fa002c0ff000a002c03e81f50002005c2bd802d013e0204138802b02ee2092015c07d002e00b42bd809f03ea0204138800100560144006805a81030bec061405b80fa07d400b857b005a027c012805b02ba0a9a02dc34b043a10cc00b802d0af6027c0a5854907ee01b44a482390b660e6c2778b970e25014603e81f5002e05b4016402b80fa07d400b802d0af6027c34b802b04e22944061402b818a0652005c0ff00fa005c2bd802d013e07d401282ef0b6a1c544a684e1099e25a40b8802b0e2623d438d86bb02d61a8415a89cb1206038406b81330016179431e8617042223ca002c051002e00b42bd809f00fa016c00287ef03ea063400680ff10161e3c15b8092800b016c00280fe806b0fac3fb400580fa00b400b81f5010200042bd809f0b661c7c38a865511d625343508aa7006a0b9c002409385f61262002c74514a200143c2403580fa005c2bd802d013e07d401285b30e2a25340b8837b0d421c4c3578081023e0b9406085bb0d0a0e84625803480b703fc03e8017005a15ec04f80250b661c544a686a103461c7c32a871311ea0b3c0fa82ef056a259c003899d01ae030402d40518002209403e802d03ea0204000805105ce1fa2028c07d005a005c01281f5010200042bd809f05de020c0a285b5105a120438a837b129a05c2016c0cd002e0094016807d00a2103443281d880a3005c01680dd008301f428581d8805b03b4012804100760174450802d10e6005c03e81f516d21b8432a8093034d00b618c803101da00b402883ad019e037607581d8819f228408f84970ef2216c00b8025023601f40fa809700ba069c32686530ca223d439586230be223c435d8aa309c204840b585bb0b1e17fa028c02d00fa005c28581d900fa005c28587791142025c01ec22b07d622b2016c3ad005a03ac02883ad004a010401d802d01d60d2c1f581d902d201b43bc88a1115a10a425280cf007a0f8a067c025094a01f40fa80cf01ae039409e80f9136a1ac435786b3129a068c364873101ba06f2075c07d03ea009400b88650aca132c5ea8b450826102436b828b0d5e1b8c3958b75121e0ee40d785eb00e20e7c2528b1b02e615f2038c6850d1615c428385c109522aaa016c01700fa142c1f5802d00a307643d0402d80fa005c2858509004a0eb4020803b001a07640b4806d1142025c45682b5094a10a4028802d07c60b2401ec03d027a03e44da8b350d6100f60128041007605a44d380eb02820ab4083402d83ea0b341f180cf027a03e441d803d136a00b411e86b90d5e01c432186c9097a15fc12b4051894a216c020803b02d2193432986af0da2312c4da8acb073603e4107813d0aba014408e409586d60d8c0bd808e802f0c6400b400581c2)) (q (ReplayFast.packedGroup 6 0x8600f80250b6e1c74368800500421fbc6248034804311bc016818f01d2097a003c01f004a01f40028083004214342da87130e3623d435d8007014e00dc029402180fa00ac037809f0b6a1c4c47a80070066008404d4033862600aa010c00b004a007c037809f0b6a1c4c1f5871d0da21cac47a80530106001414c80ef033a00cc434400b8056005c005867b0f2a2c141898811004206343fa4021803e00ac0d4802512521c7436883b305f61c7c2f980230e361aec32a87130e56005c3b0807d056a259c07e8b2900820052005c005004a002c00c802b031a0702005c00b000a008201bcb7d029d00ce206802781422ecc00f840d004a01f44a1871b0d761c74349871311ea020c0028581006604fa005ca51000a00ac00f89290e3e029c04f81a901b217cc095871b0d761c743688715129a01f400b805311a600dc00581210996009a01bc01f029a00aa005c01f005606a4494871d0da2001438f8655014e014c04f80d90e2623d4003807d17c2002c01b40418a2e234c02040338ac200ca01ec025003e020c0cf4033975a00ca01dc18d101500e60c68812806f007c01289110069002e03e81f703e20bec012801f0a2e16cc38d86bb0e3a1b4438f85f30e2623d4002812f02d600dc005811901a2104c2ef84c10c7217345484033803e103403e83bd02120e8c1bf8272805702cc00b800500e9005e00a807d0076145c2d9871511d6005c219811f12ba00cc012803b00fa145c2d987130dc600ac0258b7505cd00ae00f803b00fa145c00b85b30e361aec38a894d11d61c7c2f982fb01c2077c09a80810ac607c40fb84db007201f4012803b003e145c2d9871511d6077c06080170e3e17cc389872b034200aa01cc07d003e001401d80250a2e16cc06080330e361aec38986e3086627a456d81190b062cc417340338066005c08f803b00fa145c2d9871511d610cc4ae4033802e00ec03e801f0a2e16cc38e86d10e2a23ac38f85f305f60384093803301aa008c2fd843f009a193a019c00500fa005c00f803b024e28f200bc025007601f400f85170b661c74368801708be1c544758aef01aa2534389872b0dc610cc4f4803301c6077c21c89ff0b2a010c01c82cf05ca2b6c31a85d1016e0b9a01cc03b00fa145c00b801f004a16cc389872b0e3a1b4438a88eb01c627fc021843f06f610e42ca81df154a2774019845f15de03544a686e311ea10cc4f4804515b618d42e880b706661e1402f87ee802f005c1678025007601f400f85170b661c5447587130d5e10cc4f4800500720a9c0a5818918a6209407c806d007a201406582e6807b08944c58179011a04f201cc017003e00ec012803905ce06342d7878701961e5a01cc00d002f009401d807d003e145c2d9871b0d761c74349871511d61c7c32a871311ea10cc4f48045002e208407b809d01060ad44ce882d00b2053c1f54017804a10cc4f4803b00fa007c28b85b30e2623d402280050e2a2534475872b0cc600f42e28ab715722b540608047009207b40f880170f0a05a4118831d15060aac2e9802d131a00e2024c025086627a401d807d003e145c2d9871311ea011401e85c515aa011c15b80050e2a2534475871f0caa1cac4b3893f059a1e141bd838102d208c4055831d15060d4c02f4047803e00ec03e8517004a03042e285b30e2a253438980d705962a9c21a812d09cd00f6012843313d200ec03e85170b661c4c47a8045000a00f40238a3d002f01f40fb803b004a145c2d9871511d62a8c0ef8ac50e361aec389872b086627a402080170726136c052404780fa00ec01285170b661c544758aa303be2b144a6843313d20014553822e807b009421989e9007601f428b85b30e2623d402282cb0079011617282ef000d00f600f803b004a01f428b85b30e2a25340c180c1154e10cc4f4800509ce0e0c117403b803e10cc001401f806200f4012862513d2007c01d8005017500f61f0801f8062001400f81150245007e023801f007a1c14002841905a100f603e803d04e2036c50d871511d610fc1c28517129a24345518ac5008a1c7c2f98a9500fa286c38a88eb177a1c6c35d87130e56145c020864e808b0bec138403d803e001403e83130492026a016c0bd00ad007e0238025005a00f4312867b00fa27a4002809d0092038c50d871511d6276c412806d00c2024400f827b00e60c4c3858805021e262a016c03d004a18944f4874d104219ec03e80e3008e145c2da87130e3e1c5438d872b0caa23ac4a686bb005a0ad44b38b29121a011447f8040808b009403e85c3085610f4383404180fa07c401285df0c6615841558aa10b0202a42f0402d804a01f428b85b50e2a23ac38f86550e261cac371862513d2208433d80050fd2052c4ed8945104a0e1403680610272086400f823903da0d2c166802d14f500f6012862513d219ec03e82a701b6011c50d871511d6066c03e86250cf600944f488210e9a0a9c2d6804714361c5438f86550a2e1c4c47580db17c207c44a685630dc60b5c588402d8b260ae415d89fd04d611ea015c9bb01f60aac3194017800a00942e085c5045d005600b80528007000c0ec800300d2005401289e90076001412382d9022a06640c8802b0376059401689e70d9e1aec5be402d8b4600b2015c02513d200ec002824705b206442b2807d0056059401e818b0059) (ReplayFast.packedGroup 5 0x269c043828914861c6c35d8582802b0094007c04b001e00460108319008202cc02380170366045c0dd80191722038428889eb0292248a007c011008a003c3d0805d0261003e020800f008a0d6c00f82cf002a129401c85111486032c15e87130e3a163c2e085c30d5e1b8c39583290da2243c63089bf030a02dc304885d186500e6007831900fd00561898038801f011400f805d0082003c02985650a22290c389871b0d5e1cac35d8c61035e005402a84a505d6316c4df8b1b065209ac0c285c1044101561888038808b16bc00fc1030052015402280210027007c00983e280ab0114020802100aa1e142ba87870026005c5c840558082008428885b50e361aec2b280ff0b3e193a026c0410a22167c4b44029801e014a001c00700da0b6c001804c801711b40058005005201aa028c3190059013e0368007115a24ac063802b001100fe00381b8802b001c05e80330466300410c816f02fa08c2009c15f007e00540098192807f01040ab815f07d2001c027803f032602140328235043e09045c6404f82ae0fa40038213020e0ab433f8241061501060ec82e70081013606380f480830104025c0cd00410106020804980420c64023c0171405011618c8020808301040a84043802e18da020c021002e28cc010801701060fac03d8922807b045c39b403781fe0082008c0ed0041000e0088002806b02e400140338452000a016c0f3000500ae5df8002804f0b4c001402582ce000a010c1d10005007e4e180028033207400140178aa2000a00ac1fd0005004e1018002801f1554001400b8716000a003c5350005001629880038006001c2d1805c8007001c00f800300420054005800f000a01a42498115003a2e44009801b009e009400f802b094a11dc080808a802b0764005c007000a09b2003c001000e20840058015001a1e2a00ac001000e2084005837506e600944948713136e0634403400b8002001c4108371004a01f43f5800b0f160bbc00a850d0b6a1c4c371836f16ea14ac42b40158002001c01e87ea801700040038025003e1fac041884706e201f40028a7f0e261b8c053885716ea0faa003c0170016001c33d81b7002e001c3b0801f004a01f404182ef003214342da871b0d7600dc00a4019803e005c003867b001601bc44f80250106225c00c8867081a0bbc03e89430e3a1b44389872b11ea027c3b080268033005c33d800508c601b401683a506962522003c019000e00340054007800e006600280190049001e00382ef004300144cc40078016007c012807d0b62001400385b7017a029c38980530dc6008453d820703f607b412f893301d20dec59580f10391))) (q (q (ReplayFast.packedGroup 3 0x1aec5be878f0fde0384026400596fa0102001c00308e6000c0178029000e008418c80410006009c0028951096a16842d18017022e007400d8a8d12462e441b6866f047d001e001802f0082000c00289510b4209740058795112e168c08984b500521294194861b0046005c0dd4003801e0034020800f000e074c1fb8625000600c2003c00f001a001c0108197001d001e020801f003200a440080151142216c3bc8007115a018c00940078082003c03680070892118c004804f005605a427581bf02220a7401f81430626061c14b80c90251007e016800e8033003c006800f02760144020816900521594288800700da) (ReplayFast.packedGroup 2 0x44002c049008200dc0148a430e261c7c38e871b0da21aec0038021000a003402085650e5606bc28886e30772000c3ab80ab0fde0c6402680d701ca045c0c087370a820024204885d098a2362004c0410a22268a003c041006e00a4521871b0d76000c010800716fa000c188803a800f01042b28a430e36)) (q (ReplayFast.packedGroup 1 0xbc00380030199001e0028003006600d2001c0210052000c18c80411576001400b81170b42248a001c00300420c6400b803c800b012c0028021032e) (ReplayFast.packedGroup 0 0x2008418c8043000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  intro h26 h30 h44 h58 h64 h84 h92 h122 h123 h125 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u46 := (R u110 Z2329 110)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4047,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z903 84),(R u101 (R u71 Z2000 71) 101),Z3372⟩,⟨⟨(R u7 Z312 7),Z4119,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1172 71),Z2274,Z3633⟩,⟨Z503,Z1473,(R Z2619 u59 59),Z3828⟩,⟨(R u7 Z716 7),Z1726,(R (R Z2880 u54 54) u64 64),Z3939⟩⟩,⟨⟨⟨Z35,Z4065,Z35,Z35⟩,(R u84 Z997 84),(R Z2058 u102 102),Z3436⟩,⟨⟨(R u7 Z340 7),Z4137,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1217,Z2383,Z3696⟩,⟨Z547,Z1558,Z2676,Z3866⟩,⟨Z765,Z1788,(R u123 (R u121 Z3028 121) 123),Z3957⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,(R Z1046 u5 5),(R u110 Z2154 110),Z3524⟩,⟨⟨(R u1 Z392 1),Z4157,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),(R (R Z2460 u44 44) u64 64),Z3753⟩,⟨(R Z595 u92 92),Z1584,Z2700,Z3901⟩,⟨Z791,Z1851,(R u57 Z3116 57),Z3976⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4102,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1129,Z2257,Z3579⟩,⟨(R u26 Z456 26),Z1384,(R (R Z2563 u54 54) u58 58),Z3783⟩,⟨(R Z647 u69 69),(R (R Z1653 u92 92) u94 94),Z2808,Z3921⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z3321,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4052,(R u1 Z17 1),(R u1 Z17 1)⟩,Z928,Z2025,Z3385⟩,⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R u37 Z2291 37),Z3647⟩,⟨Z515,(R (R Z1497 u94 94) u125 125),Z2647,Z3835⟩,⟨(R u7 Z725 7),Z1735,(R u118 Z2888 118),Z3945⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1003 84),(R u57 Z2067 57),Z3443⟩,⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2392,Z3712⟩,⟨(R Z571 u44 44),Z1563,(R u84 Z2682 84),Z3875⟩,⟨Z771,Z1814,(R u123 (R u121 Z3038 121) 123),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1060,Z2170,Z3546⟩,⟨⟨(R u65 Z418 65),Z4162,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 (R u26 Z1300 26) 30),(R Z2486 u128 128),Z3758⟩,⟨Z599,Z1589,(R Z2722 u54 54),Z3907⟩,⟨Z797,Z1861,Z3211,Z4001⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,(R u7 Z1143 7),Z2261,Z3604⟩,⟨Z470,(R (R Z1388 u89 89) u92 92),(R u118 Z2580 118),Z3789⟩,⟨(R u30 Z664 30),(R (R Z1657 u92 92) u128 128),Z2815,Z3925⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),Z3327,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z940 u20 20),Z2030,Z3401⟩,⟨⟨(R u71 Z330 71),Z4127,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1198,(R u126 (R u110 Z2358 110) 126),Z3656⟩,⟨Z523,(R u30 (R u26 Z1505 26) 30),Z2652,Z3854⟩,⟨(R u71 Z739 71),Z1758,(R u57 Z2924 57),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1017 84) u92 92),(R u57 Z2080 57),Z3467⟩,⟨⟨(R u71 Z366 71),Z4147,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1227 84),Z2406,Z3718⟩,⟨Z577,Z1569,Z2687,Z3883⟩,⟨Z776,Z1822,Z3052,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),(R (R Z2194 u44 44) u59 59),Z3568⟩,⟨(R u26 Z443 26),Z1347,(R u57 Z2499 57),Z3762⟩,⟨(R Z625 u5 5),Z1594,(R u126 (R u118 Z2784 118) 126),Z3912⟩,⟨Z802,Z1866,(R (R Z3233 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,Z1151,Z2265,Z3614⟩,⟨Z484,Z1400,Z2597,Z3801⟩,⟨(R u110 Z687 110),(R u37 (R u1 Z1672 1) 37),Z2829,Z3929⟩,⟨(R u26 Z873 26),Z1958,Z3337,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z948 84),Z2054,Z3430⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,(R u84 Z1209 84),(R u126 (R u110 Z2371 110) 126),Z3665⟩,⟨Z531,(R u30 (R u26 Z1517 26) 30),Z2659,Z3861⟩,⟨Z758,(R Z1763 u102 102),(R u57 Z2928 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1021 84) u92 92),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3500⟩,⟨⟨(R u71 Z370 71),Z4152,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2435,Z3724⟩,⟨Z587,Z1580,(R u84 Z2691 84),Z3895⟩,⟨Z782,(R Z1840 u44 44),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3972⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4096,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u118 Z1106 118),Z2253,Z3574⟩,⟨(R u26 Z452 26),(R Z1364 u59 59),Z2545,Z3776⟩,⟨Z637,Z1605,(R u126 (R u118 Z2797 118) 126),Z3916⟩,⟨Z808,Z1870,(R (R Z3261 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨Z290,Z4115,Z290,Z290⟩,(R u71 Z1165 71),Z2269,Z3618⟩,⟨Z493,(R u26 Z1407 26),Z2613,Z3824⟩,⟨(R Z699 u94 94),(R u101 (R u65 Z1698 65) 101),Z2858,Z3933⟩,⟨(R Z887 u20 20),(R u37 (R u7 Z1974 7) 37),Z3352,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4049,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z906 84),Z2011,Z3375⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4120,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),Z2275,Z3635⟩,⟨Z509,Z1487,(R u123 Z2629 123),Z3829⟩,⟨(R u7 Z720 7),Z1729,(R (R Z2881 u54 54) u64 64),Z3941⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z999 84),(R Z2059 u102 102),Z3437⟩,⟨⟨(R u7 Z341 7),Z4139,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1219 84),Z2385,Z3707⟩,⟨Z552,Z1559,(R u84 Z2677 84),Z3868⟩,⟨Z768,Z1791,(R u123 (R u121 Z3029 121) 123),Z3959⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,Z1051,(R u110 Z2156 110),Z3534⟩,⟨⟨(R u1 Z398 1),Z4158,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 (R u26 Z1293 26) 30),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3754⟩,⟨(R Z596 u92 92),Z1585,(R u37 Z2712 37),Z3902⟩,⟨Z794,Z1856,(R u57 Z3117 57),Z3977⟩⟩,⟨⟨⟨Z182,Z4103,Z182,Z182⟩,(R u7 Z1135 7),Z2258,Z3589⟩,⟨(R u26 Z459 26),(R u123 Z1385 123),(R Z2565 u58 58),Z3784⟩,⟨(R Z651 u69 69),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2810,Z3922⟩,⟨(R u1 Z827 1),(R u101 Z1896 101),Z3322,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,Z2026,Z3386⟩,⟨⟨(R u71 Z322 71),Z4124,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1186,(R Z2299 u46 46),Z3651⟩,⟨Z519,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2648,Z3837⟩,⟨Z728,Z1752,(R u118 Z2901 118),Z3946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1008 84),(R u57 Z2070 57),Z3445⟩,⟨⟨(R u71 Z361 71),Z4143,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1223,Z2394,Z3713⟩,⟨(R Z572 u44 44),Z1565,(R u84 Z2683 84),Z3880⟩,⟨Z773,Z1817,(R u123 (R u121 Z3039 121) 123),Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1064,Z2188,Z3550⟩,⟨⟨(R u65 Z424 65),Z4164,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 (R u26 Z1305 26) 30),(R u57 Z2490 57),Z3759⟩,⟨(R Z620 u5 5),Z1590,(R u118 (R u101 Z2729 101) 118),Z3908⟩,⟨Z798,Z1862,Z3226,Z4002⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4107,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1146 7),Z2262,Z3610⟩,⟨Z477,(R u26 Z1395 26),(R u118 Z2586 118),Z3791⟩,⟨(R Z674 u46 46),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2817,Z3926⟩,⟨(R (R Z859 u89 89) u113 113),(R (R u101 (R Z1904 u69 69) 101) u102 102),Z3328,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4057,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z944 84),Z2031,Z3424⟩,⟨⟨(R u71 Z331 71),Z4130,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1202,(R u126 (R u110 Z2361 110) 126),Z3658⟩,⟨Z525,(R u30 (R u26 Z1506 26) 30),Z2653,Z3858⟩,⟨(R u71 Z740 71),(R Z1759 u102 102),(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1018 84) u92 92),Z2117,Z3469⟩,⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,Z2408,Z3719⟩,⟨Z579,Z1571,(R u84 Z2688 84),Z3884⟩,⟨Z777,Z1825,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4093,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R (R Z2195 u44 44) u59 59),Z3569⟩,⟨Z444,Z1353,(R u57 Z2503 57),Z3763⟩,⟨Z628,Z1595,(R u126 (R u118 Z2788 118) 126),Z3913⟩,⟨Z803,Z1867,(R (R Z3234 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4111,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1158 71),Z2266,Z3615⟩,⟨(R Z489 u90 90),Z1401,Z2600,Z3803⟩,⟨(R u110 Z691 110),(R u37 (R u1 Z1677 1) 37),Z2839,Z3930⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1962 7) 37),Z3339,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z950 84),Z2055,Z3432⟩,⟨⟨(R u7 Z335 7),Z4134,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,(R u126 (R u110 Z2374 110) 126),Z3668⟩,⟨Z541,(R (R u30 Z1524 30) u62 62),Z2661,Z3862⟩,⟨Z759,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1022 84) u92 92),(R (R Z2141 u44 44) u58 58),Z3501⟩,⟨⟨Z386,Z4153,Z386,Z386⟩,(R u57 (R u26 Z1245 26) 57),Z2444,Z3733⟩,⟨Z590,Z1581,(R u84 Z2692 84),Z3896⟩,⟨Z785,(R Z1842 u44 44),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4097,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u118 Z1109 118),Z2254,Z3575⟩,⟨Z453,(R Z1365 u59 59),Z2551,Z3778⟩,⟨Z638,Z1606,(R u118 (R Z2802 u102 102) 118),Z3918⟩,⟨Z811,(R u37 Z1875 37),Z3317,Z4010⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z4116,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u71 Z1167 71),Z2270,Z3619⟩,⟨Z494,(R u26 Z1410 26),(R Z2615 u59 59),Z3825⟩,⟨(R u7 Z710 7),Z1712,Z2859,Z3934⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z1988 71) 101),Z3353,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4050,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z915 u90 90),Z2022,Z3382⟩,⟨⟨(R u71 Z319 71),Z4121,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),Z2276,Z3644⟩,⟨Z512,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2639,Z3830⟩,⟨(R u7 Z722 7),Z1732,(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1000 84),(R Z2060 u102 102),Z3439⟩,⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1220 84),Z2388,Z3708⟩,⟨(R Z569 u44 44),Z1560,Z2679,Z3869⟩,⟨Z769,Z1799,(R u123 (R u121 Z3036 121) 123),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,(R u110 Z2161 110),Z3540⟩,⟨⟨Z410,Z4159,Z410,Z410⟩,(R u30 (R u26 Z1294 26) 30),(R u110 Z2474 110),Z3756⟩,⟨(R Z597 u92 92),Z1586,(R u37 Z2714 37),Z3905⟩,⟨Z795,Z1858,(R u57 Z3118 57),Z3979⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4104,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1137 7),Z2259,Z3598⟩,⟨(R u26 Z460 26),(R u123 Z1386 123),(R (R Z2566 u54 54) u58 58),Z3786⟩,⟨Z652,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2811,Z3923⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),Z3323,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4054,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,Z2028,Z3388⟩,⟨⟨(R u71 Z327 71),Z4125,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1191,(R u110 (R u101 Z2304 101) 110),Z3652⟩,⟨Z520,(R (R Z1499 u89 89) u125 125),Z2649,Z3839⟩,⟨(R u71 Z733 71),Z1753,(R Z2910 u128 128),Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1009 84),(R u57 Z2074 57),Z3446⟩,⟨⟨(R u71 Z362 71),Z4144,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1225 84),Z2401,Z3715⟩,⟨Z573,Z1566,Z2684,Z3881⟩,⟨Z774,Z1818,(R u123 (R u121 Z3040 121) 123),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,(R (R Z2191 u44 44) u59 59),Z3563⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4166,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R u26 Z1312 26) u58 58),(R u57 Z2493 57),Z3760⟩,⟨(R Z621 u5 5),Z1591,(R u118 (R u101 Z2736 101) 118),Z3909⟩,⟨Z800,Z1864,Z3231,Z4003⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4108,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1148 7),Z2263,Z3612⟩,⟨Z479,(R u26 Z1397 26),(R (R Z2591 u113 113) u122 122),Z3792⟩,⟨(R u110 Z682 110),Z1659,Z2821,Z3927⟩,⟨Z864,(R u37 Z1906 37),Z3331,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z945 84),Z2033,Z3425⟩,⟨⟨(R u71 Z332 71),Z4131,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1203 u20 20),(R u126 (R u110 Z2365 110) 126),Z3661⟩,⟨Z526,(R u30 (R u26 Z1511 26) 30),Z2655,Z3859⟩,⟨(R u71 Z742 71),(R Z1760 u102 102),(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4075,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1019 84),Z2126,Z3472⟩,⟨⟨(R u71 Z368 71),Z4149,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2432,Z3721⟩,⟨Z581,Z1572,(R u84 Z2689 84),Z3885⟩,⟨Z778,Z1831,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,(R u30 Z1087 30),(R Z2218 u105 105),Z3570⟩,⟨Z447,Z1358,Z2541,Z3764⟩,⟨Z631,Z1603,(R u126 (R u118 Z2790 118) 126),Z3914⟩,⟨Z804,Z1868,(R (R Z3236 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z284,Z4113,Z284,Z284⟩,(R u71 Z1161 71),Z2267,Z3616⟩,⟨(R Z491 u90 90),Z1404,Z2604,Z3820⟩,⟨(R u110 Z693 110),(R u37 (R u1 Z1678 1) 37),Z2855,Z3931⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1971 7) 37),Z3341,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z952 84),Z2056,Z3433⟩,⟨⟨(R u7 Z338 7),Z4135,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1213 84),(R u110 (R Z2377 u102 102) 110),Z3670⟩,⟨Z545,Z1553,Z2664,Z3863⟩,⟨Z762,Z1773,(R u123 (R u121 Z3026 121) 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R (R Z2142 u46 46) u58 58),Z3505⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,(R u57 Z1248 57),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3750⟩,⟨(R Z593 u92 92),Z1582,(R u84 Z2693 84),Z3897⟩,⟨Z787,(R Z1843 u44 44),(R u123 Z3086 123),Z3974⟩⟩,⟨⟨⟨Z178,Z4098,Z178,Z178⟩,(R u118 Z1121 118),Z2255,Z3577⟩,⟨(R u26 Z454 26),(R Z1366 u59 59),Z2557,Z3780⟩,⟨Z641,(R u30 Z1609 30),Z2806,Z3919⟩,⟨(R u1 Z814 1),(R u37 Z1876 37),Z3318,Z4011⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4117,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u71 Z1169 71),Z2271,Z3620⟩,⟨Z496,Z1447,(R Z2616 u59 59),Z3826⟩,⟨(R u7 Z713 7),Z1723,Z2869,Z3937⟩,⟨(R u84 Z894 84),(R u101 (R u71 Z1997 71) 101),Z3357,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,Z2023,Z3384⟩,⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,(R u37 Z2290 37),Z3645⟩,⟨Z514,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2643 u113 113),Z3833⟩,⟨(R u7 Z723 7),Z1734,(R (R Z2885 u54 54) u64 64),Z3944⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1002 84),(R Z2061 u102 102),Z3441⟩,⟨⟨(R u7 Z343 7),Z4141,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1221 84),Z2389,Z3710⟩,⟨(R Z570 u44 44),Z1562,(R u84 Z2680 84),Z3870⟩,⟨Z770,Z1813,(R u123 (R u121 Z3037 121) 123),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,(R (R Z2167 u105 105) u122 122),Z3545⟩,⟨⟨(R u65 Z415 65),Z4161,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u26 Z1296 26),Z2479,Z3757⟩,⟨(R Z598 u92 92),Z1588,(R u37 Z2716 37),Z3906⟩,⟨Z796,Z1859,(R Z3129 u62 62),Z4000⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4105,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1139 7),Z2260,Z3601⟩,⟨Z467,(R u123 Z1387 123),(R (R Z2567 u54 54) u58 58),Z3787⟩,⟨Z653,(R (R Z1656 u94 94) u128 128),Z2813,Z3924⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),Z3325,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z938 u20 20),Z2029,Z3390⟩,⟨⟨(R u71 Z328 71),Z4126,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1197,(R u110 (R u101 Z2311 101) 110),Z3653⟩,⟨Z522,(R u30 (R u26 Z1501 26) 30),Z2650,Z3840⟩,⟨(R u71 Z736 71),Z1754,(R u57 Z2923 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1015 84),(R u57 Z2076 57),Z3458⟩,⟨⟨(R u71 Z365 71),Z4146,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1226 84),Z2404,Z3716⟩,⟨Z574,Z1568,(R u84 Z2686 84),Z3882⟩,⟨Z775,Z1819,(R u123 (R u121 Z3041 121) 123),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4091,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R (R Z2193 u44 44) u59 59),Z3564⟩,⟨Z440,Z1341,(R u57 Z2497 57),Z3761⟩,⟨(R Z623 u5 5),Z1592,(R u126 (R u118 Z2781 118) 126),Z3910⟩,⟨Z801,Z1865,(R (R Z3232 u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z189,Z4109,Z189,Z189⟩,(R u7 Z1149 7),Z2264,Z3613⟩,⟨Z481,(R u26 Z1398 26),Z2594,Z3794⟩,⟨(R u110 Z685 110),(R u37 (R u1 Z1666 1) 37),Z2824,Z3928⟩,⟨(R u26 Z869 26),(R u37 Z1912 37),Z3333,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z947 84),Z2034,Z3427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4132,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1205 u20 20),(R u126 (R u110 Z2367 110) 126),Z3663⟩,⟨Z529,(R u30 (R u26 Z1512 26) 30),Z2658,Z3860⟩,⟨(R u71 Z745 71),(R Z1761 u102 102),(R u57 Z2927 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1020 84) u92 92),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3495⟩,⟨⟨(R u71 Z369 71),Z4150,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2434,Z3722⟩,⟨Z583,Z1574,Z2690,Z3886⟩,⟨Z779,(R Z1839 u44 44),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3971⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,(R Z1099 u54 54),Z2251,Z3572⟩,⟨(R u26 Z450 26),(R Z1363 u59 59),Z2544,Z3775⟩,⟨Z635,Z1604,(R u126 (R u118 Z2794 118) 126),Z3915⟩,⟨Z806,Z1869,(R Z3237 u59 59),Z4008⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R u71 Z1163 71),Z2268,Z3617⟩,⟨(R Z492 u90 90),(R u26 Z1406 26),Z2606,Z3823⟩,⟨(R u110 Z696 110),(R u101 (R u65 Z1692 65) 101),Z2856,Z3932⟩,⟨(R u26 Z884 26),(R u37 (R u7 Z1973 7) 37),Z3351,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4064,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,Z2057,Z3434⟩,⟨⟨(R u7 Z339 7),Z4136,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1215 84),Z2382,Z3689⟩,⟨Z546,Z1557,(R Z2670 u20 20),Z3864⟩,⟨Z764,Z1787,(R u123 (R u121 Z3027 121) 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1044 u5 5),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3521⟩,⟨⟨(R u1 Z389 1),Z4155,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3752⟩,⟨Z594,Z1583,Z2694,Z3898⟩,⟨Z790,(R Z1844 u44 44),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3975⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4101,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1123 u94 94),Z2256,Z3578⟩,⟨Z455,(R Z1367 u59 59),(R (R Z2562 u54 54) u58 58),Z3782⟩,⟨Z644,(R Z1631 u64 64),Z2807,Z3920⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),Z3319,Z4012⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4118,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u71 Z1171 71),Z2272,Z3632⟩,⟨Z499,(R u30 Z1450 30),(R Z2618 u59 59),Z3827⟩,⟨(R u7 Z714 7),Z1724,Z2878,Z3938⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z1999 71) 101),Z3359,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
