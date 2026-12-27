import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 128104447402121) (lf 118761350283414) (lf 1720439936224313406)) (node (lf 14161191059) (lf 12953460881) (lf 53332690051161) (lf 3391797)) (node (lf 102815008792731) (lf 138001528610971) (lf 62129454243941) (lf 3408231)) (node (lf 8265006124671490523280) (lf 1630279) (lf 13577312605488510992464) (lf 126454307012636))) (node (node (lf 13221568645) (lf 11879669901) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 99516071190675) (lf 12282405043) (lf 9445746396616225063072) (lf 3277119)) (node (lf 990879889489084564) (lf 8389042205) (lf 7449960491) (lf 3441009)) (node (lf 55528088969251) (lf 6241755205) (lf 811059) (lf 1474612))) (node (node (lf 92919001325701) (lf 7449468971) (lf 53332555767837) (lf 3326223)) (node (lf 7822230218758660702340) (lf 99517749035156) (lf 57731139018789) (lf 3195211)) (node (lf 10671579287) (lf 106115691405471) (lf 139104396091627) (lf 3473789)) (node (lf 125905424130181) (lf 131956429430928) (lf 2097368) (lf 105565599039546))) (node (node (lf 2214731785) (lf 35737416622121) (lf 121510330736797) (lf 3211559)) (node (lf 1253401) (lf 104465886920854) (lf 1892455) (lf 3277149)) (node (lf 88521357631641) (lf 106115624206496) (lf 7584211051) (lf 1245208)) (node (lf 127005338427555) (lf 12544200349672429731908) (lf 2072701) (lf 1884262)))) (node (node (node (lf 1335429) (lf 1044931881915957384) (lf 53332287332377) (lf 141304224686273)) (node (lf 29138736029715) (lf 132504104607889) (lf 53332689952801) (lf 3522869)) (node (lf 120409073868947) (lf 1126004372998013082) (lf 1621357445551800420) (lf 3211625)) (node (lf 2886000675) (lf 876621) (lf 13577312604388730732592) (lf 100066832859176))) (node (node (lf 13221666949) (lf 15906250917) (lf 14832853147) (lf 3522821)) (node (lf 117110136283283) (lf 12550856883) (lf 6913024035) (lf 3440961)) (node (lf 1302559) (lf 4362592315) (lf 16846266603) (lf 3539313)) (node (lf 55528088969221) (lf 14832738501) (lf 2056403) (lf 126455917625396))) (node (node (lf 1207006483456303108) (lf 91277957943850287122169894) (lf 105181121517887267174711324) (lf 3326231)) (node (lf 30238247673875) (lf 34638441930791) (lf 13134550210374361710628) (lf 3178833)) (node (lf 14966579351) (lf 105015911309471) (lf 16980484331) (lf 3383707)) (node (lf 125906229436549) (lf 1745107) (lf 1024123) (lf 131953878499386))) (node (node (lf 5436219409) (lf 62126769446953) (lf 8265136760400524181660) (lf 3375401)) (node (lf 84628054252200188107210772) (lf 31339772813337) (lf 108203214782563847118569510) (lf 3408225)) (node (lf 88521223381137) (lf 1613893) (lf 7449960551) (lf 126454038577176)) (node (lf 1035927981531660455) (lf 12544200349672429617172) (lf 1153060609606910172) (lf 125358553464916)))) (node (node (node (lf 2483101701) (lf 1342104577880973346) (lf 1843417) (lf 1157563658807279808)) (node (lf 46731190542357) (lf 3959857203) (lf 12986944728738600517712) (lf 3473719)) (node (lf 88521223397525) (lf 4362559517) (lf 16175145191) (lf 3162479)) (node (lf 11208532131) (lf 1925325) (lf 1007735) (lf 116559507521576))) (node (node (lf 13745036271621) (lf 1062946280492531852) (lf 9224371956933029675162) (lf 3227913)) (node (lf 99516071190661) (lf 12550824083) (lf 15369789603) (lf 3547567)) (node (lf 2080595991) (lf 4228341815) (lf 1941613) (lf 3252619)) (node (lf 12148056227) (lf 14832738445) (lf 1728691) (lf 105565330604086))) (node (node (lf 13758603405) (lf 11745452199) (lf 139103053766813) (lf 3473689)) (node (lf 87421443301523) (lf 93694038668630720082395158) (lf 130307766132933) (lf 3342673)) (node (lf 53330676293663) (lf 1581121) (lf 16980517101) (lf 3506559)) (node (lf 56628540153895) (lf 1728659) (lf 1007723) (lf 123158187999296))) (node (node (lf 10805715081) (lf 11216124826914795094032) (lf 1826911) (lf 3522857)) (node (lf 119307280507029) (lf 35737953542185) (lf 128108608413863) (lf 3539297)) (node (lf 123705863938193) (lf 1459221259950268420) (lf 131957436268774) (lf 98966515908636)) (node (lf 57727649128487) (lf 990910679573217428) (lf 140754468831452) (lf 126458870415456)))) (node (node (node (lf 78582687194285503361908741) (lf 12550758563) (lf 14564368537) (lf 3227907)) (node (lf 46731190509573) (lf 3691405347) (lf 12986944727638820388896) (lf 3391803)) (node (lf 88521223348365) (lf 8389091357) (lf 16175145129) (lf 3309935)) (node (lf 15235113123) (lf 5436448837) (lf 1007715) (lf 138549740404776))) (node (node (lf 1188963496839159812) (lf 1433647) (lf 53332555816989) (lf 3211535)) (node (lf 117108525670533) (lf 3557072917) (lf 1053968771944571042) (lf 3211591)) (node (lf 10805829787) (lf 4228309023) (lf 62129722662989) (lf 3375485)) (node (lf 11342749829) (lf 53331750395921) (lf 7986798647) (lf 125356540198966))) (node (node (lf 1433745) (lf 16040452263) (lf 139103322218701) (lf 3277083)) (node (lf 12282175639) (lf 93696104730989123407757334) (lf 1062977070778040484) (lf 3490133)) (node (lf 53328528744465) (lf 4362477601) (lf 15906676941) (lf 98966247473176)) (node (lf 100616656707747) (lf 46734814781461) (lf 16980599003) (lf 138551351017536))) (node (node (lf 1543675923) (lf 106114751783081) (lf 15101321435) (lf 3178801)) (node (lf 972865490711134344) (lf 1531963) (lf 1071984270166999206) (lf 3457381)) (node (lf 8264866511433774596240) (lf 125358554316997) (lf 62129856913489) (lf 1277980)) (node (lf 89464347826477860678582308) (lf 14564352199) (lf 1720442135784570974) (lf 138553766936676))))) (node (node (node (node (lf 286739) (lf 792726454291169416) (lf 122060287819926) (lf 17249050865)) (node (lf 10403111059) (lf 16174817457) (lf 53332690051153) (lf 3424565)) (node (lf 102814874558611) (lf 855786745484361882) (lf 57731273498665) (lf 3424615)) (node (lf 1335331) (lf 2670663) (lf 13577312605488510992432) (lf 131951865233436))) (node (node (lf 10000375941) (lf 15906201765) (lf 14967087323) (lf 3449251)) (node (lf 117108257235091) (lf 12550840499) (lf 6913040483) (lf 3350935)) (node (lf 990879889489084556) (lf 1423205655862738972) (lf 109412288176133265261609002) (lf 3457393)) (node (lf 55528894275619) (lf 7315497029) (lf 679987) (lf 116560312827956))) (node (node (lf 92919001391241) (lf 4228243495) (lf 68725987057741) (lf 3490065)) (node (lf 7822230220957683957892) (lf 99517749035156) (lf 59930162274341) (lf 3244363)) (node (lf 12819095707) (lf 106115691372719) (lf 16175177963) (lf 3506557)) (node (lf 12148056197) (lf 1728595) (lf 1900760) (lf 1523770))) (node (node (lf 3288473609) (lf 62125695688745) (lf 139103053717661) (lf 3227943)) (node (lf 18143619751945) (lf 855784546461073558) (lf 108203214782563847118798918) (lf 3277151)) (node (lf 106113677910173) (lf 140750441922736) (lf 7584211047) (lf 116558433779736)) (node (lf 127005875298467) (lf 12544200349672429731860) (lf 1711436586065690716) (lf 1966192)))) (node (node (node (lf 1335443) (lf 1044931881915941000) (lf 15101272277) (lf 17248952545)) (node (lf 46730922074131) (lf 8855301943827497287824) (lf 53332555800657) (lf 3359031)) (node (lf 981871590655615122) (lf 1126002723126591642) (lf 1621353597059760168) (lf 3228009)) (node (lf 6644097059) (lf 876635) (lf 141303419363565) (lf 102265856147496))) (node (node (lf 13221798021) (lf 15906152589) (lf 16846151899) (lf 3547567)) (node (lf 86321931657349) (lf 12282388643) (lf 7181459491) (lf 3473729)) (node (lf 2214846487) (lf 4362592311) (lf 15906726059) (lf 3359091)) (node (lf 55528894275589) (lf 15906480325) (lf 2056371) (lf 131953475846196))) (node (node (lf 86321394720901) (lf 11879702695) (lf 123709890977949) (lf 3375385)) (node (lf 30238650343447) (lf 34638441930775) (lf 13134568224772871192612) (lf 3211601)) (node (lf 14966841503) (lf 864796144299262110) (lf 132507057823949) (lf 3408255)) (node (lf 1368103) (lf 14698586323) (lf 8389615723) (lf 138550948364346))) (node (node (lf 82209907429036952849055752) (lf 62125695639569) (lf 9298167940976811344028) (lf 3408169)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 128108608643271) (lf 3440993)) (node (lf 106113677893785) (lf 55531042086981) (lf 7449960495) (lf 131951596797976)) (node (lf 1035927981531652258) (lf 117112149942421) (lf 140754468946156) (lf 126458065109076)))) (node (node (node (lf 4630585349) (lf 1342130966160039970) (lf 15101272217) (lf 3162371)) (node (lf 29138736029701) (lf 3557187619) (lf 12986944728738600517664) (lf 3506487)) (node (lf 88521223397517) (lf 8389140539) (lf 15638257833) (lf 3211631)) (node (lf 11476967587) (lf 1925339) (lf 974947) (lf 125355600674856))) (node (node (lf 22541129293829) (lf 129754184630412) (lf 1810525) (lf 3326217)) (node (lf 117108257235077) (lf 1482805) (lf 15772475619) (lf 3178821)) (node (lf 4228112407) (lf 4228341807) (lf 62129722712165) (lf 3449251)) (node (lf 15369281699) (lf 8707854109071898083468) (lf 137454121795762) (lf 1490998))) (node (node (lf 253969) (lf 12819226795) (lf 123709890928845) (lf 3490073)) (node (lf 10268893331) (lf 93696104730989123407855654) (lf 130307766132901) (lf 3375445)) (node (lf 53328528777241) (lf 4362592313) (lf 16175177933) (lf 3539327)) (node (lf 56628540137507) (lf 14698569875) (lf 1007707) (lf 125357211287616))) (node (node (lf 11879456905) (lf 11879702697) (lf 6510338139) (lf 3195179)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 131407143526599) (lf 3375461)) (node (lf 123708011454621) (lf 125908377247941) (lf 131957436268718) (lf 100066027552796)) (node (lf 57727112224777) (lf 972894631594852500) (lf 8255299679) (lf 131956428636256)))) (node (node (node (lf 9463472261) (lf 15772115115) (lf 15101272217) (lf 3252619)) (node (lf 46732801187861) (lf 3691405331) (lf 141302345490593) (lf 3522875)) (node (lf 121506840682645) (lf 4362510365) (lf 1080992019110461608) (lf 3342703)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 1007699) (lf 100067638165556))) (node (node (lf 1188972292932182020) (lf 3288719399) (lf 68725718605909) (lf 3244303)) (node (lf 117110136348821) (lf 11363446580124630417428) (lf 1876069) (lf 3227975)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 68727060930637) (lf 3391869)) (node (lf 15369314469) (lf 62128917192721) (lf 17248887001) (lf 126456051843126))) (node (node (lf 1433759) (lf 16040583343) (lf 123709890863261) (lf 3326235)) (node (lf 12282159251) (lf 104465887019174) (lf 1044961022799544484) (lf 3539285)) (node (lf 53330676293657) (lf 11806208975238511067168) (lf 16980484301) (lf 100065759117336)) (node (lf 127004935774371) (lf 51133264076869) (lf 16980598971) (lf 1736788))) (node (node (lf 1812111379) (lf 132504104607919) (lf 15101321375) (lf 3211569)) (node (lf 972865490711117960) (lf 94905178124557991190806554) (lf 1044962122311188646) (lf 3506533)) (node (lf 8265006124671624773784) (lf 116561924366468) (lf 62129856716849) (lf 116558702215196)) (node (lf 89464347826474012186542088) (lf 14564253847) (lf 1720442135784570942) (lf 131956831289446))))) (node (node (node (node (lf 141839281831940) (lf 1044931881915957412) (lf 122059885166742) (lf 17249050849)) (node (lf 7748434236364146507923) (lf 16174686353) (lf 53332690051105) (lf 3473717)) (node (lf 120409073885339) (lf 1126004372998078634) (lf 62129454243881) (lf 3457383)) (node (lf 2617548835) (lf 1884359) (lf 13577312605488510795824) (lf 138548935098396))) (node (node (lf 13221601413) (lf 15906201741) (lf 14832853203) (lf 3482023)) (node (lf 99516339626131) (lf 12148170915) (lf 7181475939) (lf 3375425)) (node (lf 990878240020267148) (lf 1564735) (lf 16040960235) (lf 3482023)) (node (lf 29139809902597) (lf 14027432133) (lf 13651140118577370775602) (lf 123157382692916))) (node (node (lf 83572548509828) (lf 7449468967) (lf 68725987057693) (lf 3211543)) (node (lf 1237015) (lf 12148048020) (lf 13134568226422340206660) (lf 3260747)) (node (lf 14966579355) (lf 106115691372703) (lf 139104127639781) (lf 3539325)) (node (lf 15369412773) (lf 6107603027) (lf 17181769944) (lf 116560715481146))) (node (node (lf 5435957257) (lf 62126769446959) (lf 139103053652125) (lf 3309863)) (node (lf 48929945329673) (lf 35737953558581) (lf 108203214782563847118798886) (lf 3318163)) (node (lf 123705863954589) (lf 140750441922720) (lf 62129856897071) (lf 123155503644696)) (node (lf 127005875364007) (lf 12544182333624451366932) (lf 141304224768237) (lf 2064508)))) (node (node (node (lf 10872832132) (lf 1400875) (lf 1777877) (lf 17248952513)) (node (lf 46732801122323) (lf 1466419) (lf 53332555735073) (lf 3408183)) (node (lf 981886983952621714) (lf 9224227823600260169882) (lf 132506789404901) (lf 3359083)) (node (lf 6644129827) (lf 181426532859980) (lf 141303419363505) (lf 105564391079976))) (node (node (lf 7231862348606289805445) (lf 96768433094796) (lf 14967070875) (lf 3178761)) (node (lf 99516339658901) (lf 12282388627) (lf 15504023779) (lf 3506497)) (node (lf 4228128799) (lf 4362592303) (lf 16040943787) (lf 3391859)) (node (lf 11342749859) (lf 13758931085) (lf 1859795) (lf 138550545711156))) (node (node (lf 10537279629) (lf 12819243183) (lf 139103053766869) (lf 3408153)) (node (lf 1252017190694215698) (lf 30239992635415) (lf 13134568226422339960868) (lf 3244369)) (node (lf 1318945) (lf 864796144030826654) (lf 16175177957) (lf 3441023)) (node (lf 30239321546787) (lf 14295916691) (lf 8389615707) (lf 1572928))) (node (node (lf 9731940489) (lf 62126769446929) (lf 9298167940976811278492) (lf 3424553)) (node (lf 84628054252200188107194376) (lf 35737953558553) (lf 128108608643239) (lf 3490145)) (node (lf 123705863938201) (lf 55531042021381) (lf 7449927727) (lf 138548666662936)) (node (lf 1384489) (lf 121510330671253) (lf 140754468946140) (lf 131955623329876)))) (node (node (node (lf 4630683653) (lf 1342130966965370923) (lf 1777817) (lf 3187075)) (node (lf 46730922074117) (lf 3557187603) (lf 12986944728738600452128) (lf 3522871)) (node (lf 121506840682651) (lf 3959857181) (lf 16175145189) (lf 3244399)) (node (lf 15235063971) (lf 15705260236) (lf 974931) (lf 126455112319016))) (node (node (lf 22541666164741) (lf 129753781928076) (lf 53332555817045) (lf 3244301)) (node (lf 117110136316053) (lf 3557187621) (lf 15504007331) (lf 3195205)) (node (lf 6375596055) (lf 4228341791) (lf 68726792478821) (lf 3187075)) (node (lf 125906229436579) (lf 1712209) (lf 974951) (lf 116560447045686))) (node (node (lf 148437157003280) (lf 16040452267) (lf 139103322218709) (lf 3522841)) (node (lf 100615985504407) (lf 93696104730989123407855638) (lf 128108474179749) (lf 3391829)) (node (lf 53330676293661) (lf 4362592305) (lf 139104127590605) (lf 85772107743256)) (node (lf 56628540203047) (lf 1744981) (lf 1007675) (lf 126456722931776))) (node (node (lf 11879587985) (lf 12953460911) (lf 6510338079) (lf 3309867)) (node (lf 972865490711134356) (lf 31339638497305) (lf 127008828350631) (lf 3391845)) (node (lf 106113677861009) (lf 117111747289221) (lf 131957436235950) (lf 102265050841116)) (node (lf 57727649128457) (lf 990909030104334484) (lf 7986733119) (lf 126459138850916)))) (node (node (node (lf 10000343173) (lf 102816082649251) (lf 6376104027) (lf 3285391)) (node (lf 46732801122309) (lf 3959840803) (lf 123709890961569) (lf 3277117)) (node (lf 121506840682637) (lf 8389140533) (lf 1925227) (lf 3375473)) (node (lf 1351717) (lf 7315529805) (lf 1007667) (lf 102266661453876))) (node (node (lf 84122371432581) (lf 4228259887) (lf 53332555767885) (lf 3260687)) (node (lf 117110136283269) (lf 12148162724) (lf 55531981545509) (lf 3342663)) (node (lf 12819112095) (lf 106115691405495) (lf 68726792429645) (lf 3416479)) (node (lf 99517145063557) (lf 1513262256791060496) (lf 17181769944) (lf 131953610063926))) (node (node (lf 11678236816) (lf 8781505959783715651750) (lf 139103322218653) (lf 3178785)) (node (lf 12282224791) (lf 104465887019158) (lf 1062975421309026468) (lf 3359067)) (node (lf 53330676293649) (lf 141300197744817) (lf 9298240007368016167116) (lf 102264782405656)) (node (lf 100617059377319) (lf 48933972254741) (lf 16846250171) (lf 1835104))) (node (node (lf 10134659219) (lf 12953460905) (lf 123160269373598) (lf 3309873)) (node (lf 10404224882845128286226) (lf 105015911276715) (lf 1071984270166769830) (lf 3539301)) (node (lf 8265006124671624773776) (lf 125358017388676) (lf 62129722499121) (lf 123155772080156)) (node (lf 89464347826477860678582280) (lf 122060287918278) (lf 1720442135784439870) (lf 138553901154406))))) (node (node (node (node (lf 1204357) (lf 1044928033423917192) (lf 1777753) (lf 17249050817)) (node (lf 1220629) (lf 106114751733905) (lf 53332690018385) (lf 3506485)) (node (lf 102815008776339) (lf 1126004372998078618) (lf 62129454227497) (lf 3539303)) (node (lf 2885984291) (lf 745549) (lf 13577312605488242360368) (lf 98967321215016))) (node (node (lf 11074183301) (lf 11879620749) (lf 16846135515) (lf 3514795)) (node (lf 117108525670547) (lf 12148170899) (lf 6778806307) (lf 3408193)) (node (lf 990879889489035404) (lf 35738356244535) (lf 15906726115) (lf 3506545)) (node (lf 55528894308389) (lf 14832771277) (lf 2056419) (lf 125356405981236))) (node (node (lf 92368641532036) (lf 7449600047) (lf 68725718556749) (lf 3227927)) (node (lf 17044108140563) (lf 1499191) (lf 13134568226422340206628) (lf 3342667)) (node (lf 12819095703) (lf 105015911309487) (lf 15906726117) (lf 3359103)) (node (lf 15369281669) (lf 5704933395) (lf 2056315) (lf 123157785346106))) (node (node (lf 5436088337) (lf 35737416572945) (lf 9298167940976811344076) (lf 3326247)) (node (lf 48930482233353) (lf 31339772813353) (lf 108203214755541699262988326) (lf 3375457)) (node (lf 106113677910169) (lf 140750441808032) (lf 7584210991) (lf 125354526933016)) (node (lf 1035923583082487970) (lf 12544200348022960848916) (lf 139105067180253) (lf 123159530176596)))) (node (node (node (lf 1089541) (lf 58827831861283) (lf 14564368537) (lf 17248821441)) (node (lf 29139004497941) (lf 3691421747) (lf 53332287299617) (lf 3424567)) (node (lf 1286173) (lf 4362559541) (lf 15638257893) (lf 3391851)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 9445818464107209818288) (lf 1376296))) (node (node (lf 1122313) (lf 129754184630436) (lf 14698569883) (lf 3211529)) (node (lf 117108525703317) (lf 12550824099) (lf 15772459235) (lf 3522881)) (node (lf 6375612447) (lf 4362592287) (lf 9224444023324234498218) (lf 3539315)) (node (lf 99517145063587) (lf 15906611405) (lf 1859763) (lf 102266795671606))) (node (node (lf 10537246853) (lf 16040468655) (lf 121510733455517) (lf 3424537)) (node (lf 1252030385236402194) (lf 34638307581975) (lf 128108474425541) (lf 3260753)) (node (lf 35736342749209) (lf 860289795624386718) (lf 139104396091597) (lf 3473791)) (node (lf 30239724216359) (lf 1794259) (lf 8389615675) (lf 116561118134336))) (node (node (lf 10805715085) (lf 11215908654132681310224) (lf 9298167940976408625308) (lf 3457321)) (node (lf 88520954929301) (lf 31339772715033) (lf 131407277777095) (lf 3514795)) (node (lf 106113677893777) (lf 1459212463857246212) (lf 13503521126143666995246) (lf 92369446043676)) (node (lf 26940786663433) (lf 990910679573217476) (lf 139105000063196) (lf 138552693194836)))) (node (node (node (lf 4630814725) (lf 12550791339) (lf 15101272277) (lf 3195139)) (node (lf 46732801155093) (lf 3959873587) (lf 12986944728738332016672) (lf 3359035)) (node (lf 121506572230805) (lf 8389091381) (lf 15638241449) (lf 3285391)) (node (lf 11476983971) (lf 1679437) (lf 974899) (lf 131952670539816))) (node (node (lf 22541666230281) (lf 129754184581260) (lf 68725987057755) (lf 3162383)) (node (lf 99516339626117) (lf 3825639461) (lf 15772442787) (lf 3227973)) (node (lf 6375858207) (lf 4228309039) (lf 68727060930661) (lf 3219847)) (node (lf 12148088997) (lf 62128917192781) (lf 974903) (lf 123157516910646))) (node (node (lf 1302673) (lf 12819226791) (lf 123709890928797) (lf 3195163)) (node (lf 10671562903) (lf 93696104703966975552176150) (lf 1062977070778040516) (lf 3424597)) (node (lf 35736342700049) (lf 4362543153) (lf 16980484325) (lf 92369177608216)) (node (lf 10847144912193109418018) (lf 51132995624981) (lf 16980599019) (lf 131954281152576))) (node (node (lf 1204243) (lf 16174686383) (lf 1576312652513886238) (lf 3457327)) (node (lf 972861642219094152) (lf 35737953443865) (lf 1071984270166999238) (lf 3424613)) (node (lf 7084274890716363292816) (lf 125908377182341) (lf 1974385) (lf 105563585773596)) (node (lf 89462576903014139050622984) (lf 990910679573102740) (lf 7449862207) (lf 131956697071716)))) (node (node (node (lf 11074084997) (lf 1053944579064422562) (lf 6376087579) (lf 3326211)) (node (lf 86321931657363) (lf 3959840787) (lf 9445746397716005191888) (lf 3326269)) (node (lf 720662262378037388) (lf 8389140509) (lf 7449976939) (lf 3408241)) (node (lf 29139809902627) (lf 5436448781) (lf 811091) (lf 105565196386356))) (node (node (lf 92918464454789) (lf 7449485359) (lf 68725987057749) (lf 3293455)) (node (lf 7822122132367603810436) (lf 12148162708) (lf 59930430971973) (lf 3162443)) (node (lf 14966595743) (lf 106115691405487) (lf 132507057873125) (lf 3441021)) (node (lf 125906229469349) (lf 1513271052884082704) (lf 2097384) (lf 138550679928886))) (node (node (lf 1187857) (lf 1450033) (lf 139103053717709) (lf 3522851)) (node (lf 819742003801809042) (lf 100617260679318) (lf 1062977070777794724) (lf 3391835)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 1957999) (lf 105563317338136)) (node (lf 127005875314855) (lf 51132995510293) (lf 16846119099) (lf 1867876))) (node (node (lf 10403094675) (lf 11879653521) (lf 1843297) (lf 3375413)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 1908841) (lf 3359079)) (node (lf 8265006124671624741008) (lf 125358554259588) (lf 62129454063665) (lf 125354795368476)) (node (lf 89464347826477860678565896) (lf 122060287918230) (lf 1720442135247568958) (lf 138554572243056))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62002c61f0009162e292858b0ae522ae15488aa927f0aa416e41d58b720752464c549119100ce1548032912b0a9444a48af852e22ba49ec2a5093d07ae12881ea9277158c25184e486130c2402a4565800a159432248898bf6160c13185f90b0604dc135863d8c7a0cea30bc61700091a6e358869a8d2f1d2434b472b80ea2222142c7490e5509de142827700b924e610c83048d831774182438d871a15bc36087370e2524de17f822c926b037416e4933875e0ec4119493181b2100a497c2a9125b177410d8304874f0e9c1d7858e9257069c3fb49298a9a137a32ec321062e1dd20afc05502be18dc39a865c9173016402b834e89d307442b184e88c7b22e402a43098e2e18f2181c3090b560c0a493c28f118924962138429060d19be461866f0575248e06983fe88df157c2fd4425884a108c1fe4345868a0d0c02e446b88de0e3c2354921818a0ffa48fc0c508e20ffa48ec1ad043208b248dc2190335246639f85e2922f17242fe46138e6a184c00246b78e621ada48ac23b0b0518c63988630917b16a42f685eb084a22f2489c401080624461e7847c921f09f41b1490d88220ffa485c40d07fd1b1e363838c92130a8c161482b834e141c0ff46818812025c21f80ed10561a0246fc4a30a06230c46f84c6920f14c42f7488785be0b7412b8886920b0b042d883f292071bac24c4901887e0f8a47fc59b07c523f606580c90c3523ee0d386d5851e0aea340c6810daa220e15d85a307c519be441866e91f3183c47bc4110b8123d6306881091e70a0413a805c911f09bc0b8c17100a91cce0a984988df3178c32ac88f0df1193e399864e8c5718ac32a46398c720152271c4a309c523c605d82be91df014411a46258c4a19ba476c0550d921cd431b48eb8c0e16fa409c5ab001601f440982df04ae0b72474c5ab057919b6399866c91cf0714161450d8a1a136242bc857093123962d582be91c7036c16f46c38d860e32470c0590695237e37a866a91bb175c2d385bf09ee13ec301825891b7036420048d9839607e246bc40902b603a246ac4150b85234e20a85c091a3106c2e048cf8c0e17c212cc2590ae5233604b83e48d8b076416d461d871a187436248cb80a208da329c6ef0ca5203e407864e9193086c11a48c781b20b7a462c5b903a20b4a461c50303a207e2460c5150c1a16fa45fc2a9067a0c1a45ec3af0a560e5245dc429021522e631e87170d4122de03a805c88f311e41e783fc8d7f02cc1f946158c2a1afc1c648b58946131a2b2c7370c2d06062db832b0ac614142b2417b82f6015c0c0460180c601841ad442d828a10b423e45ff8c0216442ff48b38b2e16742fe424f84b2093c10448b18e7e1b5e39986d6915f16dc19882d4915700cc02e810106920c1a019c217115500c601980310f1d05862b18580806300c40b08760915b1b041c648ab868e0c12454c2a1057d229e10c830a914302bc324c46307920fc2310c649071a1884363488b867e222a44dc3070616201609e889a843b09cc02e4161801e2014062805f005e003c453810f11421e8418787c3082a03e407b81610232027c02e800d043a09cc0d6822c914f017c3d0877906361f3418a83210f861f94303827d06ce0d8c0b3833f00b9228606288a0914b10fc24c48a3867a0b72450c7cd0ef205ac20a80f8913f20a41f2489d863a1db244dc25300b922662b184e4912f12b426b489583620b0a250c1c50aae136224fc1b1057905de24f84a1027e05da449c3ab075217a2448c1b70579223e3928740911b076415582de91170d0402e4805856621044024889849a221e09e805c910b09e40ee8208910718943424805900a1e82440c27900b91bd639e86f490ff06bc15e487d854a0af243dc5510bd5195e39b865690f30a9c43bc0a1057d21d60db820290e7155c2f546738e6e19ca438c2a305791bde39986f690df1e7c30387ac90db143c2de486b90961b9a434c4dd075217c2433c8150cd1219620685c090c703a4345c68b0e92192a430c055071a18e439b86c088db0e4c236485f88ae0fc242ec5150b79216e20b845507e1216628785be90af1ab4376c6ef0dd913562dd84d507e5215620c85c290a70f2420048518e761c7a427c84b0e3920c615380a9057d1d1e41887468e071ccc381484d86ee0fd234ac62b0d29212e3a4874690930bdc1ad48478e061ccc3a6484585420b72421c5db0b652106153883f854a003241ec1410106037a41dc5630b0520e63a6868f8e661a3a41bc40d0b8520d61e585b2906714c42f548318e921a92344c62b0d1120be1e483fc905b1a04415c73d0c9920a631386868e571cac2d2482780aa00ec31b87350c59209602682368c83015431086409047013402e41eb832e07aa410c54d038a136240fc087057d1b66311873e8c4f189c36c481d846e08cc0c9821e8e771cf439d481b883217021e9c3d30b65206637986ff8e921bfa40bc6a5102b1d243454813801a079c03e82de902314642df480f8e661aa230dc00500aa185c39b86388c33001430d8618901b131c342880b8e4a1be2357c62b0d5d202639e86d48d0700141c686190e621b0a311c6230d05201e082830a8cf31cf434041718c6e1cd433c416582e2059402e456583a20bac27285a105a507560ea856509c9201615e82bf014202c4401c1af0019200617282ed0eb1) (ReplayFast.packedGroup 6 0xedc21e849087430f8c1d083e4936f231412049b58aae17ba035c15900d510861e2843508e610822b2c3c70aca033a4d9c6290c721acc30b83c707c60f941d08370825f04b409785fc80d700dc13583bb00d50cd62ea8475066925ce2c48583076e25ca199c5d5066626c62b385fa935b2664266836b0d69000600087990f1626b44a649af862a1dba4d6c6070f1a0c3c3c3831113591a2e457868b11ad26b63b789ab927a26864d082a7001a02dc4d4c1c30589268615e89a1057d269e150831112f60afc4d1876e800300043f249a585420c444bd82bf0f0a268e0e181b112d52686013896a933f0c3c3ec499d8ac616d42fc499b892e15ec2ff49998a6612942634997818a03a24cac3c5086a0f8a4c9c587091217fa4c8c5610a66160a19ac3350bf9016e02d805705152516427858280031f6c4a28000931f132437e86fb0d12189c15d85a3119926361b3836505020d124c5c5570be125164a6807b128926064c084009313190c3424987865a0cbc30f49858946140c2634615877e18543644001800225322a2c5550a8a0e524c1c5390b110c9e19387788003180c3f180010f8511de37a84c68003000423b89449303037423e83fc92ff1024048844107c511de3b084770f65237612b81e68bcb12b428784d888ef179423b47478baa25ba23bc2690fc216d42b185d5065217ec3a384768bcb17940ce897b0f4117962f282f704d2181430388dd09fe1e843ee82a102b60ca41ad86a90c9e19b40fc81cb05be031415f808711ad11de17b860506b60c440ad87a50efa0a8423b80b7057d237617b82690f421f743ef82a102b60ca428385c306b61aa433681f903960b7c16d80dd07f60d2c12d84fc8bcb0bdc134850f095a18143d087dd054223740ad84090652170c1fd83f906b60b7c2d986a703c61794472880909ae021c014836907d20034220897d814a1de24bdc2a1057925e60e282bc84b313dc12c84fa92ef14542df4975886a10f4363483b8dea1c7c41d49738ac21ad246ec50f095a180c15088dd09f613dc2d981e303ca15cc1e8800d0a4a072426c496d854225b24b8c19d057925be2da85630bf525b618882bd0362070c15f875512d70294006400180021f924b4c47308ea218241ec03702b203b2000c0011079259e01a81fa92cb0f1c1f149618be217b42a0854f12b1252e467894b0bd925662ec8394907b25144a647cb8ab61c662a483948dc716dc0e7856705a620e42fd400180f60002290c30f0f95107e20885bc80f70c3c3e1400180021f2c03d87ac848317542fd82fb0482148402a87190add01ee03d83110f090c9e052895e8003254c3e180010eb201ee20f804f016e049a000c3271282253430286030002003c0278127010e02dc3d187a50f56056c204826906b61a9435488150c9e255401b80ec8003180c3028327000216ec23b815b0dc609a41ad86a5102a11dc0ad83270dc609a41ad8297118a16dc2ea82d3039601ea371c41f0f5501ee352884b0bf6157c3d087e1127a13e400685af00f511de3d2841f927a0e1e0068213854e01ee05282be8003180c3028961064e1a343488693102a1a3c33b88090c4a194c352874d12b20c9c14b810f058e16dc2ea85fb0bfa11c4000815b081211d4239835b04ce098413487ab00aa0c2433a865900f60bec29082130306003405283d1024220f41ff407b81fe01ec06480e88003175419387f304d2159c2b0835b029e055c314805506121acc33a86e308ee0a5c1c3841d083e0bec1098001039a061c0fb81f901ce038c283837107d125663f389590fd9258619386030c0a16dc2ea88af018a25843ee815b06b609a43f149618d4a212c2fe847112c217bc2d483fe92c315242ad896092c70edc430496187fe0f3c1ca495f927a00324aec60312b714442df495982b609a41ad4957909617ea4aac3310b6e0a5c17788af12920b4a4a9c7c312a30c443bc494f86221dea4a6c5ed0be2252e2eb85d90ab60e524a4c1cf039a23f24a3c5310be1251630387cc9207193c48149438b1219b4390494185d60bb43ab492d89b613641d5837a915b180c3a4c5110b791cf62db82d28e6f013411647358b520fc210ec27f0439035619e836111e6035449f473184fa0d82360c2190d820e52397c2b1125a0e52396c5df086112be25785b28ddf0ac4377472585260a5430c4349875e0eac1fa427582020d24181410784ea0a0439140d185620f34068810701091c8e445805d02020c0a382c4290bbe1c1438bc2af06151c462d483f28e1f16c41fa470d851e0b52385c28f05a51c162ef800d02120ac4185410982120032377c2af00191b9611986df8a860e52351c21b0729162e12d858a800b1a8c002469f8d461a7a333c6a30ccd196e351865a8c671a8c31940558dca0152367c7170d9d1b76398870a8cc71cc433146478e62191a35dc7310d751ad639b88ac8c2f1cdc30b46b18e6e1ad2314c7350c511a6639a8710831f1ac40c740198d620062338c6b10ce118fe39e863e8c771cf431d46378e7a18da33bc73d0d3101ae377806a84931c94124465f8e4a1c8a321c7250e09148e3a4852288431d2421045a58e5e169231fc72d0b49148e38685228c771c3c29144218dba108231bc6df0841092633b8248831f197c0c7406b8c8601aa02ac63f00a918a631b80548c3f18ec02a40198c52)) (q (ReplayFast.packedGroup 6 0x2b8600680a50efd2b7e2ed8aa495b71dcc1098adb054a00344fa8add837a0b1256dc77304260af415f81af13e92b663f786030fd92b5e29b8ac90df61bdc313873f15352b5656a860d0c0e1ffa56ac7d70c061f62569c60b0c1e1f5a568c7fb0c1a1f52567c36104ba2a3a566c7cf0c0e1fba565c33d06c52b2629b8ac2958f16dc4e68639158b11d42fe4ac38946140426349f193e2124a400c8010eb52ad629b85c915692b062da893a957f1f5c17987aa957b1f4430687f295771f3c30687ec95730bcc3ec4ab58bc616d455c4ab395662ad43d84ab385e62aca55cc5630e721bfc55bc4a30a02139255ac79f05d21d7a559c8010f352ac6240848b109d121e3a0865f0e72212c280856302c2121c2fc4aaf8556078c16f4aad808e03e2555c0af150d2aa624d801d81ea007407c4aa789e20e12471c2f105ea1d7a2c6c58b0f1a0b943c4458b85e20b9c3d844f3840a01cc10341479452077c28984f314a6051c2c682088ae70c8418d87d8849f077c127852d855a238a127c5130b8613f451481df0a5a081c104824f0b1a077c52984fb07f60b7c15581b9001913f60ef851309fa13e41fd85af05bd14b628985c31452077c0a383fb05be0b842d782ab09f200342c5825b003e006c102858d0ae614b411a414783be144c27e84fb0b5e12d416f82db001a051c12d803f00b92a9615183069547144c2e14aa18792102c22a8734916f04e445b49d18786166c4e88430953f177c1ca4a9d84a6095c0cd487d836a21f254dc8ff0bc52a660d3829501120aea21cc43908e6124a253c4a5094d103e06c840f10a50dbe30986b306dd2a5e07d813b01ed2a5626484c707460dba549c1a30c312a460d384cc8a9f11942a785ee951f05bc0b1805c951b018c0328588951701940308496951323140e885a109c90b06160801d00892a1e1e4840d07e12a162808a689507183c0b9836690070b1415f82a710052a061c28a7494ff073c0e6861a94fb052406f4a7b818a0e042004a7982b629de204843f092521ae2fe886b092529d61e4840d1426214c526814907e229ce211847c94e3182c20f4a6f8176217a4a2c9450bf529b604580950c2d29ae14c82d694d325bc2b1894494cf1cec3354a65909625ba531c51311a9298628b85c294bf143c2e1485d8c16217245ac537034e22d2481c90301d929762cc85e294b7141c0d381f88a4708442914a598ace295e2b0886094ab212c48b4a53896615ca528c5170376081227ec51309f927c64f886e8949f02bc0b583f701f6049c010806d008d138e28085b50ac6138a49dc5011275218e23f86108e1b218c3864a4d88020ff40a4807d01bd11be425846e949715ec4b185d10bf529260db893d10ee0b141538a4781620032522c4030802244c2d8814b126928ae2f28a2b09ad290e1508876948302d44544877857a070c49e88770019285e1ad8a170b0928fe1fd84fa8b0f0cb42b382650b0e17fa51bc5d1146d28f6196826506b528ee1e483ee9473158c4b785ff0ba225a251bc5d310c128d605682be946700bc12f8202946312cc2d94a2f81660fcc01080f692c70eec4b14a2d8b3e132a4c2c1a7130928ae015837a9453144c2df4a278bb211342f649f190120f8a424c15b1091220651389f1068a058c4408362944f05bc1438366913f025c44f48f78c0a23da512c4170b81288e302841e943b113450e4a2182a603a250dc83912dd200e0de8802920b0b0448282a7054a286a50fc5b107e1287622f839494370ddc006479d863a0c4c3ce49ab862626aa50cc2bd0f45285e32f86aa934b269418787ac942b1f0418c89e313461dda509c40d105d28460d582ba92730abc49c4a0f8562040c1834a0d8c1616f4288838494170a3c19582d4941306dc4384a07836e25ea4c7c027017d228e15488a2913f0bd40d3898f0b42167c44f82ba91331bfc44c4a058c1623da4c7c1a7131d280e09d80de8e6b0fbc1f8802906f91c4638883a90e69280615582ad00190a6614c829b0c2d1ac61b786b10c5d27fe05a89088b97178c2e585cd0d8d213e2fc884f0b0127f632786ea93570c7418f879d13561dd21c3c1c303620e1a4fdc28306cd24a60e2892893f312c441049f781be16ec0a383648b0f213c2c3496b8f0202dc4b549f5938a1dca4f9c0a5058527ae204843f13d6178a452c409077605644524901887e178c39f86d70dee0a844bd82bf033a021c263859f120127c61a2836493470a844bd89a3057d27be204890093db0a5c19888c510721d1a4f5c73f0dae0fa24b5c96b0f010f961e383e493d304ac09a8492853f0a7c1e3863e93cf08fc1c644a78d86129c30c49b18d6a27344d8886093cb1b0c35d838293c70c4c18b879e93c30cc42fd456b8ad617ea4efc5610bf527761b0893511e50636142818d05f5111e223853b8a76178a4edc2a112f1068625381a092930b4c4a482d493b300d40d481fe93af07fc0c281fc93ab00dc4e9c1d703f926b64cc89ad0a721ad2261c5390a66130c3638005078e022c1f248ed91da0ef24e8c4710bf926ee2a889ba939f031416e49cd86720cdc31c41a18342131a4acc5d712b125ce2c48973077618e24e5c1b111960e524e4c1f9002207f24e3c0a5138b02dc00649c3847e17ea4e0c435092526fe1df8498937b0e6c1cc83e89377155c3fb46cd8d9a131c35b83709373) (ReplayFast.packedGroup 6 0x246a5acc21d12392d5e119822d0a620674263492b8f2e24ac3d54b558b9225bc534874b04d21bd456487d296a71eac18e87d696a31fd43d488fb0f752d3e3c98797150a1e525a6c1b30a8e08d25a5c84b169317244b74b47968e0c743d3879b0f0e237c3d44b478f321efc3fc88df0ff92d1628d85c296830abc10c83050616050c12d8009114e09dc37244dd879213722a3c54716811f463d2831d0fa1137620684dc96870f242d9425b8432002445382af00a201341ca888b096e1c5c2ee814311560d3454e825b045614ba372c2330aa61b925a0c55907292cfe3d5896f0f512cf63c3878d16770c743cc4b398f4e0c743e94711849a1c42583cb0716721fd428287f69673140c28387fa960f1e4c3cb85010f2923be1478b071189208e10c82af153a08b4388c1070699045e1f7811707e5137610c8009114e0abc38888ef036612c454e84dd06e60e542a38717046a050c41144dd896206cc1f784dd08c2151c1ca48ef8e22086400488a715e623bc1f78461022e1c5c1ca48ef84320abc004837d07560ea41d688ef046606543958123060216ca388c2190012229c49c86c10606176c388846100a2040405d83ef075608cc47987cd0e6e1f9259bc31d0f0d2cd63f185070fbd2cce18e875896630c743d54737863a1e82391c31d0f4d078629b84cc832f06440cb81e10e6e1c8a597c5eb075e17b239ec3310e792cb615182be88db0e4423648a7820a177c37788a69657025c1f1496581162592594c26b04c625a2593c6170cc2075a420c841057d2c9619f83029083070c4204b23858a0af415289f49643094c1164b1f8bfa091c2fc4b1d875e0e5254dc8090e762a6a58dc80911051c5e2ee87169633085c1164b178bbe0414183454f82de012c09345418bda17ac2a784510a820e52491c3d1124512fe25f81fe962b0cac3dc4a5594aa1a9241ac6110b810ade15483c910a6284c4c0842d0bbe20d4211830d03320ada589c60f1449152e0d2819f0c3114fe2a5853f07292c46109887f15ba0032587c1b1161b070c0064703894616dc0e8850309ce1c1c38186950e9a2c2e45988c492370abc25a81ad12352c2657b83f0905f0f244178a4d02922bcc00380de9313140c4c44b078d2a1bf2505c5b71415262625185b903a223ec4c484e68dbf154c36f4b05820a0492515c41b14551cb6082872c936316dc4d844878b6a121a27ec51309f9216e1e4885a92930bbc4a449d18b2a2742386c2e90e192a262dc8a888d170bb434542b78b5a0ada45ac50511691b0615786c095330bd454c48fb85ce23ea409c00710251436256850c942b26ac50a44218ba610824d2c31313492af65698abc960718244b040d18146034254fc5dd153d2bee0cb81e695e31a542d24aed8c0621ea575c21b06152b5e2a485ea901f203c0744a2b8a32182c2e249e588a60e52488c6a906b523d60a58910910b0cf415482da910311cc4f2480181721b16053800c8a4b014440e435d94260d74211898086bb20dc20683c9142626041f7842b099e0ddc104ca01106907761ae8208808b22140ee8279008a007c10244f784b20fec45181c084b312b427b825907221494515404580b2011444246b986d214c44f54347855207741a382da89e7176c2f742b787de0fc4014829f80fa0032143c4650be1037606e82078f1e0bd43d040dd95f611fc57687a101ba1f9410384f30fb5081e14f877911d6145c3ef85130fc2181c2e0840709fe025c2208207050d0a7e3038880850f181c4874207894616d4192833d0f8617543a3874b0e9e202437a829f0c860fa44ca84e306da0e0c35c8617034626b206ec24f01b9070618b87c281bb038423f84f30fb6025c20483850fc20adc3ef8517040e158c2da843f081217244f585e306d21ce439f884b0dae2c044b783e308e20c941e18af9080a1b1406e800d0382136c2d782db03ba0174143803f04150ade21f82b715ad13ce41b83c9081a145c289838509bf284c4c082c1871e108c39a42078a6214dc3ef851704fa06ec10584df00420114036823683b31e4c3d382e70f7106be47a88110c060b040d7880115e221fc0ec800d054e22420ecc1bd15ba076418c82bd05461f0a0ecc77305da1dda0d7c519106e1f6c40886030fca146447a81af064a1b140ec84f305ba081c49ac0db001913ce15489e30f85081e19282db126a0774575805c83b306bc19286c5108a036c00681bd12f506be2e482c11022182c47a851915da1f743e682a1081210fc0ad81af1606003406d82df03be0e143f08af90b6a11c443541af854206bc0ec84f3040d2c0e0de8ae295f30f4406d840489fb13f42e142c19022180c3b682c10eb223d418e875e9567040c09242c19022180c3b688f515f21d7a103c2c1040d200655988010ebd2bfe57f876c960317242fc4aff85d21efa57ec77f016e2b8257dc7b305d21e8257cca0913552bde2308af5889e0e52579c3f307e20ea41be4ab995721eb24f9c2a713e52bc63df82ed0fb12bbe3e682ed0f652bb63e682f30f410826102801f04112bae13f803f0372082a362c2ab0d892ba63d482f30fa92b9e2da85630a6e14045428583064a1c7416d86ff03962ada428c537087e160c42885e295cb16d4196856d0bf51616298858493e3055422089f0950b172429b8a8495c721c44d5487f854a21fa56ec0b715b9))) (q (q (ReplayFast.packedGroup 6 0x97c1928229002a0e5c0c18009114e086412d8b4d033a06c427c85f91682171c1808123023e116c04387d10aea1e7c3e987d50f620a3c337457583da17845a3831d0f521e6c3d385350b6a128c28181d1118619a437f884b09ce22042fe424b8e56097c1928229002a137400488a70432096c5a6800b049608d40ce81b109f203042fc811f020209da125c1ed0aa6016c388422983da086412d82af0aee08a40d8822d00b607a40cd85a70dbd07a612581e88453060c00488a70432096c5a682290dca0b641348b39034e1e6c1958a84845313e400488a70432096c5a681830aea08cc29885cb04d208a22e5c1ed0aee2c1c3e987d50f622b0c25181d10b722264379457589f20024453821904b62d340c1825f0b9615d43e987d50d8314dc5b045758306096c00488a704322d3427c825f04530c742e540158012229c10c825b072a1b0425b87170bba040400a82330a5e09dc12682290ae917e63fd87bd0fee219c3d545cb8f4e1ea43cd853711bd08a600a82190012229c1ca8717020203545ae401584b6086400488a7072a1c5c0808b590d820c940c18b4d0452172c00a87930f1a041c03c822d0f2a06742fc401584b6086400a81b1045a041c15782190012229c1ca84b7002a06c40cd86c104b608b412f8717020208a42e58b4d03061f4c41182af03c62b9c3ea401584b6086400488a7072a1c5c0808b590a8608a42e587a5169a1b9400a47a58012229c10c825b169a2c1c28380790fa51b960ce822d020e1f4c0d3879e802b172c11485310012229c36083250306086412d8b4d002a1e7c19f8b550fa900562e58009114e0e54298825b04321c5c0808b590d820c940c184dd169a041c03c833d111600540ec86d905ce1e8c3d48a8303a21e9421f8ab48db31eec2fccac90b9229943794015802a1e9c3dc87f5124e172450d401582de017c00a8ac30fc10056379884b002a2d243d440158dfa1a243798b4b0f762d442e480148b9708a400488a7072a150c298825b04321c5c0808b590d820c945a687f70fae1e5c0838079067a08b458387fb0f7a06740d884a30f56131c17388ee8453002445383950a8608a40c18b3104b6086400488a7072a1c5c08086c1096e06c44d1882288df0bc417587ab13461ef2114c009114e0e542a1825b04321c5c0808b590d8212dc5a6818304520b4406a833f0f0e06c441142d186a21784168841d83622cf2168c325043208b412f8b4e8453060c00488a7072a150c298825b04321c5c0808b590d820c9425b8b4d055e09a41148b0705a2066c54e81e912f60a2c1a6c2d9063a2a143d342d98fea069c3d4428b86a20a2a168c25b0432002445383950e2e04045ac8b4d0a8608a4583818306a214c43608325033a06c4145cb55063a1ea2114c009114e0e542a186c1064a04aa0f0c50703520db40f0419785b2165c168412b80f2076c25a825b04320abc0958197026b08b40cd824b051504ae00488a70432096c26e81830bf20cfc06a8079055e016402b834d12721b042e3839708de017c25a800b021e08a40cd81cb02562c8c3cd412b8a6e09a428382eb02561a3434888150d1e1cec32f86a50e9a178c2c1835b132216dc2b385fd025e1074430412b943216dc17585370a0e0b4c16c82eb04d225142b3812b14b218e4320843b0532172c53389c8825704ac09a8a5506b517e619f8009114e086412d8b4d055e127c3d3433f83060c7419f458b84b608642c5823488df065c116433f80f21f320cbc07908dd03560c18219055e12d40f1819b03622d8a03cc219020e2a0c06a4015851e0b9c2838087024e10cc116819d046614c42f18b5b0e7e1a343a586f703c22d5c00a859311c60b5403c85fd026a29fa06ac1830b92065c26e80090016086412d8107045a06c445381830bc20cfc09380c101aa076c1198531169a021c3c787dd0fbe1e843ed87b3087e23ec36c85e2867f24cc23341978012229c10c810703b6096c11681b10dca2d3426e8197030605cc0b58a8f067e097449c86c10abe171c1cb87e30fba08b40ce82330a6217e43c887870eae03745b245f9845a0674119853116ce1d9c3b18507087e21442f187390e7e212c37b899916ae2ca42c985f896cf1e8417a87db16cb025c21f84090bc61d1439f86890dae220a237c183036211ba5b1c88508dd2d7610c825b0466002445387110d811b7e38883048d0710cc37c458b8362086412d8233020e11bc0c144f98b161e7c175879a88df1e8418e87cc8307096c10c8009114e060c2bb86df16ba08d4119819d032206540d881ad04be041c13b8b41020209d42e385db06061efc3d687990fb20c9439586830b6e047c3fe80870a2223ec27c846f0cfd2d86283883b1309060e00488a703061f2c3f24b5f875e048a471c5a10b260b4a341c2f10656219a0c1c7e50432096c11981070fc61f342ed85ef0432096c11981070bb608d40d682af060a09341858143064a097c0d88195032200244538b4d0306117423283950a3a14bc2af834d118e1f7c3c787a111c61f743b0850710921a9435386a90d56212c33c866d0cbe17fc54c89d90b0611cc29c86828c5b184c31649938d521c844c9835a90cf230c433892696bb0024453821904b62d343fc87f70bb62d025adc6790e7623ec2f180870866049a48dc31d0f61096e00488a700a2096c36041db83b6) (ReplayFast.packedGroup 6 0xc2db817711ee1eda0bbc00302ee1f741ea860510da0de444982ad8bb601ea0bbc00302ee0ab4302886d0fb62a841d585f0855b1f9c1e48a870052003415584b50b66176c18787c682ef000c1a880e102ee1f9c543831b014e1df20bbc3d101b610041ff82ad000e181423d841f10da13c4275837f06fa0b8c2d9885b074a176c05388e102ed117620887dc87370e6c3f2845d08930c6c3bc441d915a1f8a1cdc7dd0007000c20487db063a0e6c18d877908c61f921cdc5b50b6e000c203831d07920fbc1f880290f661f843f2830f0f860aa42ed85b3095a0df41d585ee80070c742da87e10006069c3ef819d0bca155c3f24389937615343ff4215950e1faa0fac65901fd04c6301878280070c74001808f012e021c09887e50fb607c6231877882632a1c3ed400382b607c409882f50b6e16d42cb830f05760c743e186870d0a188c32986270dda189435480e9107a0d6c196832f0bea261c314818f0926125c32386630d9210cc1df80cf0006075c0fc8a5b09fe26cc3f285db106e26d43f441f185ea165c01a809301da20b415d413184ce09a4130815b05ea164c0988397063a0c6c18783550f862a7c0f8847503ea0e741cc8215010e025c04485530712132c37e86fb0dda11ba10ac397153e16542c9859705761a1c342862710160e84265821507131f944dd85eb15b2180c2318782842b127c3f241f582b60984134826702620bd418e830f06aa07c423a83970f862a7c2ca8597042a0aec34386850ca6189c40580ed0742187c0fa86b7073508563e182f50b6e021c04b80890aa610cc24c86f10c56187c02a86390c8e19d4067821503de03aa0f8c3970f862a7c1c482f50b6a165c0c786e70de21ba442586890dea17fc15d856f012e022438a87130d6e19cc10a81f1073710743f289bb0bd60e2e30187e2831f124c1cd84968263099c134826102b60bd42da85950b26165c18e831b061e0d543e18131057619fc34386851096194c31386ed101603a407681f5031e0e2c22488cd165610cc28e84750c3e1adc1b884c70a6213cc3f2451d8b26125c2ff83bf0a3e1b32224c51d08ea27a424b8449077e1b3c370451d861218a437086c9089226fa0c7c969092e17fc1df856f0d321b22098c7c305ea16d42c98597010e025c0448553086615c428e896909261b9c378884b0c5617fc098856f03de1c5438986190ce6063a098c5b50b2a1644075896909261b9c374884b0bfe279c2b786370e2604c432b80fc8ae315c43f78af70f0915c62ed8a1d15b221ec3f6455389aa176c2f68a8715b1135654387ee893f176c4dd85ee88df18ac2db861f061218a402a86390c8e1b843648675019e03ac0f78215077e126424b8473089108562c985970712185c0c7c215031d10762c98a9487230aa416f434d85520c1219fc6070bd50c0630285c085af004c413422982d61cc20dec1bd04510b4620a8a60851705ac1b04275810e23ea095ca1b0255096e05a841910aa241426a81b503920f34006424b8e9a264a114c0b1058907a645885e283b714e436341d988ba17c20d6c2a3146901860308151007218c430f419b838a24220cbc1d1032d04d614b873c826725ec4c788a882570b9c49340d58536032416b407988ca11441ca4015855e03040ed833f002a127c3c3401581820cfc06a8079002a162c2a981330f361eac095879e82670abc24f412b865604aa060c19b03d20302078c13301d103060c182190336096c00a827504520e442b881d9049600244538b4d16b20a2c10c8009114e096c5a6819b04ea2d6400a8229049613741c8857103b206b419289390b4e0abc005819d046a04d41d78075024e030449f80f116890a2e12f8b070bc22cf4180825f05160c7416887a686032cc414542d18f5214dc164c83b15850a2e3e987d50fae1b043cf424b8432096c00a819b04ea08a40d68325055e08b40c882da845309dc2a98232835b096c10c819b04ea2d6400a8391030600244538b4d0ae207640d681e9836225ea0d6c1e9035a14c4119825f04521f4c3ea8a850fad08a659885370e4507a60ce892b045a097c0f4834d0dc906b658385e1167a06b41458b3083b30cf411441ad8faa2d543eb419b802a0e440c184dd0012229c10c825b169a066c083891d046608b449985310aa606740d8857104520c94445816f024e021c0d687bd0db21ee20d6c1ad04961e9c0ec87f70fea0a3c15d8b4b0cfd092e12587ab0f52158c56185b90b92255c379424b85ce23ec33f8815124e1f82114c21904b6041c1168191159d06b658387930f221e543c487970f0e17242da84a30ac62b0c14786f30dfa1bdc37f884b050a1a2439f84e50bf6178c16483d70da9066e00a81830012229c10c825b169a066c114824b0e560b440d68b59046a04045af42d18452096c00488a704322d340c1801503361e341688553046a06c459b42d18496097c1928b4e8497086448e82330f1a154c16842298336060c2f08009114e086412d8b4d060604045ac878d0f120cac0f4841d045907a612f8277169d066e0c18219055e07b4114846f03d2092c49c83030b4e04040cd8277060111be11480150306086412d8233045a154c180c1b116a5092e11481ed002a0024453821904b62d3412f872b04960c0411a8531075e154c09387f70fae1fec3de80ad08de24ac46f43018e56)) (q (ReplayFast.packedGroup 6 0x1dd60d8800c8c93192450e83f08ebf03643988aaf0dbd1d2606c8aaf00191c661ea87188e7b017c45547198c921c641f8473181b203dc07a8071110d1c6650e877a8e2f11cc4e045f38e56094c027822c82fb04f40be834a8ad317ec572856912d1163e2cc85f309c909de3018aed0aa2175c2ec858f0be108de2a68277046d1c56154839111ba0b72389caed0f051b96154830505b609461288afa8dc3180c4bb418f86b6063c24b82670c2904360868143023d1b7e0508a468db3187c4c3826106b51b3e59d87868d9b054424946c18f3a14843d64047803e011a35fc5db0bd51ade2b089748d33027c055800c8a23170c2e085110c2119262eb8a30817702ec32444fb81b613ec29646839226100c0a2813f023d19d6054866f817a0032334c1030109198e2ad82368c6f00a426d4623815600f40b480f28bd30ddc35f44678752119a00dc17502ce0172001c01b00060dd61ba85c08b9716dc3de41c18b6e1efa00dc01b0006183c0e083f90b9617a227bc5b50ff9070600181c106eb10543b041c18036000c303860d06ea1dac3ff85b70f7a17e40e043758c1e181c00187e5062e1f0c1ba87650b6e17e43db43758c0e000c27b87e5062e1f0c2e1851309fe1d842fc85b706e9164607d837f87e6008457943758b221ee41bf87890a6e1be41ba45f981b2228a27bc0030c0e18342878a5f082a20dc0a584f70ed9171620a85c482fb01640be45f5807a03ea00dc01b008917a62da85b70f7511162db87b086ff10cc21f84450f6a2aac3b9414b8b6e1d6a00dc01b0006052c3af85b514c61f520a5c37f0296080620d8aa301b2170c2e0838511b6100c2d8849b118e080407c437f8296105406c8a45068f170c12cc5130709052e00183f906fe000c55183f88037006c12c814b08360d1c0ee816d002a036407a801d013e003212cc8f70037006c12c814b068e16d415482d9082a036446385c509f713c4522414b8006052a12cc01b0b82105400d80030ebe0c6c18787550eba176c2f68b2f09f617aa00dc0030bd2006c3088511000623540a5c89d0ebd006e001860304b2006c1fc84151689006e2fa841501b2170c52284f1118e0b841c885b11402162c1ff80ab029603d407b834b0e56007c00d8b20881f10642e180d90792103c51784f11402231a2fac0030ec10966301800304b217a61fc85cb882a127e06c838514890fe62da876884b3297c24f8415095a143c52f80030ebe0c3c3ae85db055209641fc85b28b8f0f241fb45b986e6225a2cbc5db05520c1c4978105072a156c23284f28a430acc29089e3063a1f02290c5210fb1162e2c5831b061e1dd22c9c7cf063a1fba2c7c4650729162e3e083150eed15d617d820d045915ce1e885b28817102c1b98a3a88630f3c2184571862a1e121dac3b50b1d14761df849086e70dcc1ca43758b260dd2155c461055507a621f81e889fb21ec3f244fb88a21c62268c3c9105e1002231c4d10bd10fee53e83fc87ef118c2f7814707de156c1be42d985b21ff21cdc91b0f7d043608f8127085204321bac1a70a6e131a1a3c7c3142a267a15bc31d0fc90aae05c837507ed07762b98785063a1dda0a3c3ef00520fc2001c003008b16dc3d940038b6a1f8415b84110006144c1a382b701c228a427e81470f860c3c0228577062e2b52022c1df0a5a18440228a5309f60e6c1fd82ab05c207740064003868e000c3cc831d06420c5c3c6876f0f160aa4442833d03ca2a3c4ee437f828e01ea1a3c2b706fe144c47581470f860c3c3e6414783be14b427e851305520d1c0a3839a883f176c43d437f80061e3a16cc31d0fa907a60f489ee856f16d43f0800303b2170a104c7e1106e0766289878e80070dfc00185b5083e0764104840d056e2b442e042b78b6e103415b87bd0c1a1d22104c5b50faa1f5c288883683b3107c10482f503da16d415985930b2215dc2b882d90fea2c1c28e853703b21a0c263457185ea000c1bf8209083e15d42b842b796260ada2bacb130b6e1ecc15bc837056e07022b8c5930b221f4c0d385070a3a14dc04384c70d062a1a20fc003083e0dfa15bc40d110a0cf427882b68aa70c543e1441f8f9a0e943f2421586be0b72104c37f000616d4104849f0fa908261bf83d50b6a107c2a98b13093e0f242068837070a284c4c0842b08460c8410a83ef0f0202e426782088aa716d42db837f093e1eea20fc41f093f143c41b441f8ffa0e96303886486ff16d43f087db06fe143c1d2841f0aee16dc12c85bf0c0e1ecc3f2831714be1f0c1fd88a286ff0dfc24f451d8b26165c0d385070a6e203415d449f883e11be47c87dc86ff025c17a859706fe0aec0d387de86ff0e94204847f012e107c2bb85950d0e1a14313880b13de2cac2198b3506fe181c2c987df034e251c263437f86fe1fe220fc0030f990e9600187cd0b6a1f843f1860d12b50e6e51f82de86ff069c17a85950b2e025c15d87e50fba1a1c31389ee85c720a415d42ad8a0e131a001c31d000505de28a8a7080071f941cd80030b6a05dc3f88605055a262c3fa42ad8b6a05dc0ec80030fe2181420f84ff05ea164c2cb81a705761a1440584c70a620ab42f441d9810e025c10a417780061f740bb800308ba28ec302841f10da13fc3ef860505ea164c2cb81a70fb6025c18d82bb0ef21a1440584c70a6207620bbc00308ba) (q (ReplayFast.packedGroup 6 0xfcc38c8a1d0adf0ac40068551804a00ac46444b5896a153204ec09d0ade180c2a886bf00f515be18d87828adb228418d87728a9b0abc421438d92c615bc1c6871b07721902297c81510960b5448f89168a1b127c4ff449581e6161a0c9c19300161fd2244c67f11f5007e00f87cc82ab11040aa886b0b361f9a20eca59146e17ea1e9c5ff0bfa174c52c403993360d6a00fc78f082a007c244803907830c7c3f24389961a0af201cc03906361e84238810f1246143201cc7db06360f041c48039083a1fea01cc31b08820bac195815501c209a41ad86a50d4e1aa4356884b101219b437685ff0bfa12542b085790b3617542e983bb076e1f0c3d082a3057e0af4043819d07ce07fc00986c70c6600e21c4c2eb065607440c083d307121eaa244c489003d14360c984fd86221f0a0c9c5db05461fd415e8195032616cc182830b079e12ce0a1810a891305f418d879b06220e2611b87c286f724f400680f7816226a2079c0f301ee1674462401f803e1de2125c9ab046f0a8c43b40cd8fd60af2023c4d909ae0ea41bd401f803e011c3f7831d04961e8a023c01f1052011c20a82b7019a08da125c1ad135503361c4847508e20bac195848909c203843d6824b035a1fe43e184a3019a0e1414b85d50d1a0ff41e1863e871315dc41a40f78ac614144b780f3108e2a22023c829003e03dc0238415071208de11b84898626123c3e1438985d60cac0e8838907a61f0c0d6809f0f5a1e9c48b87030ea60e0434a8015032e003406280ab009e1a0a1e9c5d5026a20e42fe438985d60cac270824b122e0c4c3a987c30d2a027c0cb80c5002a0034055804f070a1a0a125c7ff0a2a170a0c7c2b107a503de18e82eb06560c3c3e18015008e105404f800d01ee1fe40c782378a221ff20c7c1a705d60cac349818e81ef1ffc2a680f7038e14343fe40f78a2a12ec27089270d1e1d3448b85fd071217543e1809f002a003402781c709b208dc1c285ad01ae1002023c32b082a15dc0c0852f0c221f0c15b81ad0f5a1ea42e4843f122e1d2c39d886d0bc614dc3d3402190da1f8200fc7db105210540238471004203dc00f824a8783180c2e0424b9246092c1d9c0ad0f6e28d2125c2770f55007e3e182eb052e0cac2ea86e304d211d423984711246092c1d98691102a1a3c32f86a50e9a0d6c2fd814d02ba12242b0801f0f4e21842838982803f02b451a82c501f60a9400f800c87670bac238832b0f4a28d43d0424b836a1e8208aca5f070903de010848e81e71a3c3a686910c860744282858f12dd0086023882900f60084030c5db0bc21f8c30184fc807b2bb43fb4021882a027c41682690aee0bac195847508e62cd43ef81a701e6027c00a800d009e15dc23882eb14160184062801f004200f41ff88c907820f3c1ca84650ab60eca079c68d0d22205434786f50c4a1a943a68993135a20ac2b386010c710186055800f04d2176c23a847308e20bac19580e114161c2c3d280c5039e188c079806111361ca408a890712e5027613482eb0656249c2b185050d1e092a023c82905d60cac20a809d0f860a5c2ea85fd0ea61a5445788c5018a14bc187856d015a12cc16280f702d2011a2b6c7a9115a1eaa297c2eb065617542fe87530d2a22bc06286af04d20c3c1ad814d0f4212ce05680f4813b20a404e848f835a1e820c0c32b0ac617fc3a9874f0d2a190c0c0409d882a05f404e41518562040c5758394813b176c04f882d013a2bb43f185db15da0cac175858704d2005404f80e10fbe003459a87e1034e003c05584b3091e05343a9835b0ada1a9a04ec09f105a176c57687e30bb62bb41348015013e0bac19587df001a2cd40d380ab031e05443f089b909660534249871706b61a9c33c86f5013912ce02785db024e047c2328451085a04041ca8549043612cc119852f0e22157c18285ff10721e92416c015099200322c3c587124d13262ed84c91369161e2b1868f0e9a17fa247c50704d21abc030835b091e161a2b6c6f50cf217f445985990ada0aea030c2690d5e19c41ad8061105520a60be87b29047176c10d822300f217ba2a0c6030a81206642082c482a31b9c37886e910961abc37a85fd0bfe0d6c2e9856702ba26b40a88638836b02b416282130369132603c81c7009e232204ec1a711f6023404e83df094e1322406c1d1026919f60348055149619f413840cd8946140c0e888c5032e0a6c06280cd080619141c0829909ce2064334c1a90cd11e9614685b112420b52349c503124e128c34686790dea23ec2b6c3dd0991063e19581d10a06249c251868d0d221a4c40a868f10121bd432186ed0d4a1d344c284c909ce13940c7851f06d6220227dc0650931027e04f84fa831f17f42ff859b0ba2174c2b68563031e05443d247f585461b7c15f47eb838602843ba47e9832600323f3c5d513e21f0c0e4c087165906d60da81c88fa300941be47c7857e0a8c4d544fb8562034c27d47b7858a0a9458647a582ba190451b897509220e641f0437b838e0dea3c8c4d30bd51e2e15188428e93070c161466986da1322233c04f024e047c016842908cd17ce40a884b161507260e4800c89f70f44334449f95e600ac1f942e18b521774584417d882a127c2e1841501b213ec3c58749154e0074170839102fa04f4055834b01ee007c2f9478b81b229123bec0150019) (ReplayFast.packedGroup 6 0x197c376899511ae03b441e8499006210cc21e84f30a62285c2c485630ac21b0c36e87250a160aec0d184c107021862002c15b08120bcc0f9815b0812025c17986791012143415a800500721c3406480cb002e1a9435488150c9e0b4c07681850022185c317803a802f102404b899502b60bcc51e8467002d00e60028409012e26542ed815b05e600e435486ab0d5a193c37688d701da05a60c38433087a26d427987b90a9205a20c3c0110812025c2978205030e06141328567049100e60028409012e26542ed815b05e628f400b8433087a26d4279841d0f72152401c401782b60bcc51e8409012e0a4c1f183e90de2166c00b862b0bfa03b423a8826800b09a40d280051092205c4a440c7892a056c18787c30bb612dc204809705e60b1c39e80c70ea61d2c3a886af0c5620243768a3d06b6235c076825f04d20314017809f033a0ad41028433087a26d42f684f30a9209fc226820a84ff102404b89950f2605a61ca810502d108160ad840909120a52063c15b08120bcc06381f38d4e1ba438b854d033f10f41db8498818f19e44048409012e056c18787c305520b1c00a85db05e614340ce82b5000a031c455804d04fe209446485310aae067c25c85b307862cac1d085650fc1067e28981df0409031e2048097132a176c25b815b05e6031c219843d136a13cc3c985310a920f4c01cc39508ea041401c8168818f0f8c1f483c30b3616cc4b785fb0bfa1e542b38561095a25a41b58792800b102404b899502b60bcc13481a5033e212435486ab0d5a193c32f86ed11ae03b429781f3086610f4279853107a6160c063800487a7296420e855107a515962b18a390bfe15461328483142d153651e835b083a11d44cd409f82b6102404b82f30cf220241bc82bb0a1a10f43a9862b11ae027c076452f891215941f1450d932a0aec441859d116610f42fd84dd88ea2962002c0050d6d12f651b886114b2129431d44b788ca156c2f74495803e1d820c1c5db0bc2060c4da84c908ca11440a8800c88cf10f420e444d84b216ec24a43798cf22c6a1b8c19f13650a560088b2b09321594032819f104d0a4e04b899502b60bcc59584890b360a4a01cc64b0c9e212c35486eb007105a60d58409012e056c17980ed052a1a9442589d102d10a560ad840905e6025c07688d70356068c51e88270076031c316429387ca17ea139c0ed14660d6a04fc09f04e50a160c288fc84e7168c1498295119a004c30986b306e105a6466803b097a18bc14285d10d69027e2d18293052a23341b686170c5e191401d8053019d007e00f8168805b20dc04f8864803f00b400f8419037b0d1c1e48a1310a629840a4847d071e113439a4169803e10542e085c3013f1464308402d805a1f3203dc87f037900b6016801f00f612dc4d58a090f4100b618d831d00f6007c20a8a610f0a148404f81830d320034020804f0372119c54b802d02d201741bc82730756232a1f0c6f70dae28b41f044b794921eb2170c879001901ee3e6801f149201ec18d87a080f710543d0807b003e1de418685e1030600340dc82e0892b176c20084030b6210b447a8306891311d436643e586b6126411f867c82bb05741ad8069093106f60de800c870302341f2430d87a2034c2e1825908010b8653080410156013c54b80fb005a05a402e82730cc60de20ccc2731631065e3b982131645060605a8895058a20c458640a385d60cac051401f803e1f72079cb0d0589028e0798180803f10540518511003d027629b85070bc61954548401f813a028c00f8415032e13743cf41978146007c20a83c901a202bc0ee40d1950e0e145098401029229ca051c01f013a1e340be87b1082a0f242b6879f032e0c9419887c10bb6034404380a301660034157854d096a12c40cc87d50fa60c344c4842d0702284a068c3c9150e0fcc226845f072a12542a8800d01a211f44914197813a1e340be8415003e15b427c879f11421ec41708087014602cc006858b0792153425a84b10faa1f4c0cb848885c302743c68415003e15b43cf88a10b162a1c226845f072a05f42b684f90f3e0f243d882e1092b12dc2a642e18bae0fcc57687d7092a1f542b78648813b0b8404e87990a1a0c7c3b7450d85c2027400f84150b1e1b3a170c09d003e10540be82e109f2137605a858f07922a1c1f9851108da0ea41c283950846284a170c09d003e105417084dd0a1a0c7c3b880b50f8d14361e487ad0f0a170405a831104b614343e144dd82fa105400f809d05c216b42c787ad015e2a1c2278461072a10cc2e480af07920fcc195879d013e13742ee821b001a013c01582350a62149c2f185b30e720a3429745ad8f36163e05783c910ca096c2a1c49f05890b8604e82e103b90aae26e85b10b520f2c1e6800d060a0aac35142e1813a05f4170832b07350b8600f80af150e113c2308415013a05f41cd8521015e0f241f98369013e137400685e9009e0e5401582e1043608d411685310a86149c02d8b350b6611f43d2868d0dea0c7454887f88b0f13841c2409d813a007c20a88a10ada1dbc18d878689670c14259830a8af32bb43de409d803e105404e856d879202d41f982c510620afc015883e813b02743d04197902a17cc48f8196813b05f420a801f0ada228404e831b0b1622841e48781096a15e405180b3001915e61e484b5150e))))) (q (q (q (ReplayFast.packedGroup 6 0xd437386f10dd22054425862b101217ec07680e907d208fc009861f0c62191c03b81710062255412481a38bb2175c3e5824282e3004c134803a80ef0b1c4b280ce806b00643e18311006a00f6401877915ba0c9a01ac40902b6126400c81890f86018c1ad85d510d611d42f0807702e200d43c48031047e08ec2fd8839026900d60ad806306220d6c20485d510d611d423982610612196401e85d90bae1f2c12182970d16032407f80350812056c2ea820510d500f623a815b06b609841848659062211cc2048271052e1a2c06480ff007a00d601a80ed0c96205434b884b136d05c6188815b06b610242ea886b08e609a40cf878903461a2c3a9874b019218ac404820f01da004c1f4407782b6018c1ad84090baa21ac23a8473058e269c13486d90c8e01dc06788d70c9619344258809137a05c203bc8a912f6009c03b89a3017d06263e1815b00c60c441ad84090baa21ac23a8473010e025404588a91006083437388150d2e212c2fd823f051a0c2413486590f12186c07f8297026a062417d420d8812056c04388a9011602543e1806306b6097c18885d510d611d42f0820f007a17642eb87cb04860834018876f072a08e4292420d81160254204815b0baa21ac23a847304c20c2432c80ff040b0a5c23a85d512aa1a3434786770e9a09042b48397072900f6102815b06b609c412f831108ea11cc13086d9061218e432c80ff0d760a5c23a85d5042229fc30c868d0d221a3c33b86430e9a090417d84a9041a0e0c2738503007a26ec0e2822e841f12641ad85d510d611d4239826504d2067c2bd857d0c82186c0d186c709561d2c107863a80c710242ea886b08ea1a94356881510961bb42fd81a5010e024404a806310060a3645481c90bb2175c3e5824312aa1dbc3cb83950c060a1a121c7730f7a01e430185f0839315e409a8245042218e2031c5d510d611cc0cf80168033056c2048243039205a400c806900c6240a142c9fd01d905a623a848910d61ba440488fe8033090c0e485db02d228240ad840904e2006437386f10dd22054425862b101203b41f488ff050900660ad84090e2e126400c8aed0f2e099433e87530e9618ac40480ed05ae0fa2142c0130bf608fc30f86390c62076c01d40198812098413486410c721b441df89bd07320e7c36986db00322054108416984860a8c44888a912f6009c0e4815b081205a437386f10dd2212c315880901da0fa447f801310d617ec2388285047e209a0b4c8a912f6009c0e485db02b6102438b8493093211c40d2828515da07143cb8793033e05a2142c2f90bc20984184869d0646043c05f800b00fa02041c887150f1609fe27a8af8834b102424c87170d4a1a9c4258809034909c63c4824984d215e2121c2a302b610241ad86a50d4e1aa4356884b1012193c37684890932090c032881f01d907fe045809503fe07dc0e881cd059a29b430c87090d8614242e884a50bf6169428f83d90995090e20484990e2e0a8c40f81a5881223fc4de81a4842315e40ed820595da1e5a0f9c8230ee5076e14c8948834b005c0b84187830e270c01841a389120f942fd81878baa17442e983230d3e1b1a0c2c399073a0f820b8c3bf0d961b2435a86290ba215aa0b4c57f06b628f40b4826d10c21d2c37a899882d30d6c136854c828300143d04131927a271a085c52d017d031e013800c813f028c3b44083812e102421f83790dd2056427d868080c319044b486d10a39006601a8018807f090c272403980f2162a002c0050f99005e2fd84dd0bf9001615b87db000a1f72007c433088204c42f64005800a0cac192830f0f86176c18d800f0e26176c2cb85410f79003e002835506360cac192849502b60c3c3e18409012e0bcc00b864d0dd21c7c46b80ed018a003c49f8772801f0c942ed8a0f0812056c01f8717065a0cbc00a8597001a003c2648039162900fe1dd8a8b007e126201cc641007225cc4c881da8073141c4134017800a0d5418d832d065e0cac192849502b60c3c3e185db0812025c17980610ee60aa4183842d002e0eec01c86510c9e197c3758499092e00fe21985f70b0a17ba01cc9cf11ad005e18787c30bb60aa4183803312722024204809705e600e40ce80170ede093c16e81410106017410e800d1176042c1c2803f041617b421785bb07f9018624a830f0f86001419285db141e007c204809705e6018402f8015096e0034007804f013e06744648079072a041418381230b6205fc09f872c813f20244ca86790bb60de415d8433087a0a342ce85a10e4a17bc18286c30a6208342b0863a80c30c3c3e183250bb6283c204809710122654196832f05e6005401c8597001a003c2648b1503462024196832f0812261c31c86730986084430c84bd087a259201cc809132a19e42ed8379057610cc21e828d0b3a16842f78a59060a14c4106863b10c1005e2048097034e06941b8400586361de40028016806305c41384017861e01843e1401186d60fa2002c49502b60c3c3e185db096e102404b82f3018e00143a9874b0ea21d3c35786890c561a5440486ed147a0d6c46b80ed04d2018c00b82b5002200c414282d28063056c20482f3012e03b44ca88d70bb605a200bc09705e61b5404f4005892a025c204815b018e0c3c3e185db096e0bcc002826d07760d6c35386a90d561ab433c88090c9e) (ReplayFast.packedGroup 6 0x252056ca5f0ff9025604a800f0542106c180875f0ff9025604a82a1001e106c52f8731015a0c7c3c040958542003c20d88d10b86182c3af851a81170a8420980d90e62223436f40778a0214dc2e4835714d101d6024800f0402003c024841b06021f94024800f11a2182c20d85c309c2146c032c1c515c5014e1ab8ae68093003c0298759063a0122031c4111545014e007805b009323dc3b6403d8f1621c45968081018d003e3ee803d001e067415e82c5054e0a944e28953001e0a8c4b8403d86a20f540a04017833a2b8a007c35107aa003c3f2835107aa00143d0801f00b6005c1a883d5000a1e8417b8035863e1f1c10289aa802f0d441ea806306a20f5400b83290f860cbc1958325087e00143d0815b0812012424c803500d2019401e82a3057a0afc01381c50362021c02980ed0c9a19444048a9b0c4a12fc1f4403586521f0c1958325006a00f61518a09057a0afc3c48027036224d416e403586aa0ca43e182a3057e0af401381c50362014c01a803c80a70c940298b14807b0ca43e182a3057a06c415f8027064a00f4029c29f05b9012620482a3087e172437886e90c56202439d89650bc60c7c3e382bd010e009c0e2899511ae0fa403a80cf074614d4310403d86521f0c195840902b60a8c197832d064a01243de8b150a2a27e447388211252169c014800d00fe2a9200bc35107aa018c18f843f0b920d441ea80050f42056c204886b062611d43e182a30f8e0af40438027038a01d450481ff007a005c424826104d2014a03ac77f002a2b82035c015138e066a031c01f001e1db4002805f8f42016e18f8755135607e43e34053887e172420486390cae012437386e910121cec4b285e301fa14f429a842110c1012632086d1087e172424c83bf0a7a061448c4035887e172429b85070bc621443a185f70dda29e2007c00f0fb9006615085db15be0064182403192660ec41d38255103900be407835a801f12542048141003e003c57788a912f6009c017810f017e01f4422832502aa11c427e88a900fa0a8416f808100161e2c504827f0e2900be17682f7005e1e244d1876e805f281c56d4019915201fc00c40178d5a1bb40ad840902d20692007c141003e003c192832b06521f0c1518adf002e043c596807f017e070c15e40178546176c1828adf002e01fc00c893913e900664bd80270fd1005e15188a903e60b0a007c49508120504002801f003210cc220801700be00bc0188035010e00f403b887f001e16ac448400f938e003a01ec15b107a099c3278910806b0be42f08803000205fc472813f02720462018c5d500a611040ad840904da0d6c35286a91096193c2fd856100621a5c21a843d0882025404583d712ea1b0c30c865b053a03fc0c6402f88661f0c2ed82a30bde00d4220815b081209b41ad86a90d5a193c336802f006320f401e878e805f10cc2ed85ef054610f42208087012a022c45488030586018c075803700d607dc02481cd0c3218d200bc01f000a12540a08019086a10f42208433081217840c4815d0baa005c017805b03da281c56d82970d16032c06480310d4a205434b884b026a17ec2fe82450ad20c240fa82408063056c1ad81870ea61a5409a823b0061016e2ea82f90bc2007c000817b0222029405b81c90d4a212c0c5807502fe016c30189608393007c0bd80770baa056c1ad825f134605c40c587530c561a5407681ef0269062e2fe8471023217642eb87cb1396003208cc5ef08621f2a017c01f092a050400280190866110421e84350312057400b88e5071617b200bc5d50316005c352884b066a17ec1998a56802f17540ad84090bc20d6c51e825f04d2072408c8adb002e1d4c315869501da04d401781cb10e904662ea82f900021e243b78119052e1a2c06580c9014a02dc00b8309001a1d4c32c81b10d3603fc2ba41c9940e269a0c5c80303161a94425833503470ccc20e418b82b60d6c134878e82bb10cc3e185db054617bc0ae8035801e00d400a82c313e627120aec4330f86176c2f785310882056c20481c902ba0d6c35286a91096193c074818b086a10f4220815b034607e43b9418b82b605741ad86a5109620540c5415d8f8611040ae8269040b28240ffc76f03f300544e341c9854622a44bd8a07004e07140e4826906b61aa4327866d01d2031416f81cb032207e42838ae083931dbc052877c8313007c00284950282006421a843d02b6021c04a88a9100606241ad86a5102a212c0c585d5066a17ec00b88e50391062e4548435087a1104219815b0f86176c15185ef058614c401a806303160b540d1c0cb07a5062e2ce801680c7018c3b94189810e200c45483d70116025421a843d088210cc0ae818902e201dc47282970baa17bc4dd8955094e2bc20c4c5d504ca09a43c48297002e1d4c3a586950c7e22bc169818b11f90576401844108661f0c2ed82a30bde0b0c01a826901d71dbc031c0150456070c559800c806b176c0078223100e1f2a00cc15b081200643e185d510d611cc01a806301d61804142815c81d71aa4356864f0dda13ec07640638812056c0318087012222a44018077006e099c1ad86a50d4e1aa435686af10961bd4327866d0dda03ac24c83b903fe05c60d1857880ef1dbc13b879680c709b41dd885706b500d600c87c302b6018c188835b0812175443584750312)) (q (ReplayFast.packedGroup 6 0xf2449e86750a85011602d876d0296138404f860310c9005e02282b300be0d4400b8a410fde022c0be40458566017c00b87630eda0a8420683c901761d54188875d10e22cb4421803d832a19d200cc00f00061e8401e8019001e16d4022824f0f1d011650387948033006401ec045001d00be31b892c8033032c13480fd001e16542da80190f860ca447b87dd10921a9c404897f13461de200cc2a105ee09a40f68871165a067404380ff11ee0064192802f095a21f401e402f85ee09a42bb8b350fba056c2048849005e1aa4062866d11b20b7a07fc5db0dca23dc19287f102b6102401780c50e2a064416f40fd801e03f400187a081fb003c2db87b301fa26943e140fd87820442065c00f0006017e3d080cb00be003c2db80fd01fe1f0c1888773070e065a065c05f001e16dc2da800306a204643d6879b0f52036420a8aaf019616c450085110b822aa41ff411980be003c2db80fd0f7e0c7c09a89aa81fb290c02fc00f0b6e1d6c001875900be03f41fc40ff835a064a07ec59501fa25b43e140fd965a04c4596808710e2009c1ea8755017e002c06d852d010200f427a84ed15f210045118471080e27c43b240cb81961cc202fc00f0006017c3b640a38b6a028a066c3370dc5031e20681bc8187000c38540c18bb60cfa03dc411141901d61d687d080a7167c1f34041838a014a00bc2a100b60334454400f802e0104061800e80cb151c26c4063837e2b8a020c0ff00ca0102024ca7b09c5010603d804116621ffa020c07b06a21b0403d80410e461fe2020c7e50082005c0078049063a018c3d440498a6e172400b804909c21404251831d00ea2a1459f83590ea61d2c3a786af0c561bd439d8643159213142f1893b033a0f7c1ed81cb04e501d618e832b06aa1e6c1548ae68083005c007835100ea1db43d6841b154601040ee4075802e003c060831d0eb201d43d440c189c20c7418f87590ee2106c020c0c102da1a6407d81510082031c006407b802e282400b87c3062226ac03d40eb8bb61e44438409f8ed6027c3ad4017801e23dc00b40e380d61dca064c2a301fa1e0200bc01700cb2814007405593ae274a00bc7e5002e2cc40078313063e1f0c08c8782802f005c367800f063e1dbc18987c3054607fc0298065161d014e0ff8908802f0c7409c801709c2003c02983130f8601dc13485c9009203243d3853700a9032618f800f01c614dc06440e385461dfc00a8afd01d503262e482690092015628389450ac2159c02a84470bc610ec064835b029e055c43040c984d2141c355865f0b121a9c37a81a10d5219b42e489450ace01542f1843b088e1584024800f08fe1b1c35a86c30cce1b2c06489d50779015628382690092003c23f87450e7e1d0435786710dae1bdc32f835b034216240a7815701c607f402a86650282075a064c5070d4a1a9c40a86f503c2068430c80c905360b520a0c7390e8a2054357867106b627640a7815703b618e2088c97b1152039e013877904261df2029c31f002e003c192832906561f0c073879b0ee60a8c58b801500a6070c00680a5018e1cbc0288ab281cf0ca43e182a9064a1e8442287c712f60b6c03e802703c60032071c0e701c626f40884139801e04e418e8313063e1f0c247814082a300540938121009e040c0064141846e1dc209cc31d06260c7c3ac87550f8604661518015023104d60d687728233271c0754111806e23b207ec0c112d603ae48481c3001a019608180c715660484028804d1136177c03240c78896116c032c1510bba0e52029c77313e627d44844017818e005c3cc87ff0ffa028c3df401781d6031c00b8b3106a2014c1a880a307361e6a00bc017063e1e0c4d58213054603041c44017802e0c7c3c089ab0f8e03044b5401784d2028c282801700ca1ee207ac2a312f1005e29b80170591031e063879901d700d436740c786a2031c3fe831f00a6033e4bd88a9036225aa063c0c70ffe2cc418f89a30f05031e4d287c30fca0aa41348ae7063e1cdc04ac9db0efe030457e88a880a70b643d440498092003c1a8809500a623dc55c4053812a012417b82f30f0e003c031809500920d44577805305521e72029c3510092025457482f301c20bdc3c381af157e2bbc00780530f4e030e2088a60812b003c47b804905ee00d43f2407b96221e1203bc41114bd0126007804900ee01ec20d8aa3001e01dc024807b08360c040638351019e02540e181b1001a02843e3409586a22b8c067407b80c6030a03bc0eb012a01240078a2b00f603d403b87a905ca1eea07ac7ab05ca1ef203bc35300920254075807b001e106c53080fd00ee03d407fc8f7001d03f63d382e50f7103d63d682e50f7d01ee007841b061a01ea075c09506a6003c3b48411035e1dac1808a610eda01dc3b3409580920d440618095019f163427c8786812b003c20d8301012a031c18f81b50ee60bac3b740c78f320bac3df40c392821d6a021c04301f501d620d8aa2809301d40248201001d01d603a80490186003c20d83010d9e003c20d8301018e0bc406c8aaf01961cc407a85b1121a126c2e040cb8d320c7c3b840c78f5a0bc43cc40c380ea003c024841b0b820e141a883d501b224c446d849b08f616c41e880f5003a231c16e800d0186095c00a834a812b170c2e0860b0a35022e30288d080eb012403a800f0116) (ReplayFast.packedGroup 6 0x144c3f0415189c207aa0a7c4e103cd052e27587e0828f13b43f04141895a1f8209cc8590fc104d60498a10825b0cf41a64125877609ac2c440338e861bec01941198c4e23fa08ac16f11e6222c1b141118372066201ec61f10c200f44cc410d86ce0d94140888a81ff176c30385ec817b03fc0b78a8f111602f207fc36506ce0a2444540fd8b9a10dc2f1402f858a0af42d7802e81e319bc16240ef90f20dea05ec27b06c5027e41880bd058a0afc2d882a5013e10341f940bd906202f44af40e388821cca04ac095024501ee303807a81a7148400a869902a1007e0018479003d03461e880d30801032e1b3836302ea222a05ac0cb016a1834469401d803a2ab205ac7ed074a21943ff841901a2297c1e480e30f0603bc05a80e681df038c3c1849f058a039e19087aa81c702bc0b5859081a30d445698419106e0f2428d80d104b602bc3d580cf86421e0a065c351019610644328ad305a220dc1e4825910a60ff406b82c108f9032e1a88abb0fda14642e240c981de01f450140c7818e19742b840c78f5a0c643b840bb882a231c2d888da816709ac0fe40ad8baa2782054c13d0219028605080a9003e111420a82a10e61028605080b1001a0a94054801f0b6a11143ea81e3118d02a647b87d910f208dc3e0831907661dda051c25b10350256547821716490016302800480f7181400f40458b4e175c2ec8373072a117c2aa804509ae16ec2f840778b420ab2035c40d1475016e2ee84b28083113c582403d83562a4a01aca5d098d00ce2f18599055900b61c28404802310f40084019825a03c200bc5dd15d5003e007802d002e038400c8033007a010401a805b0f8501062068040807b10343028a2308aa28ec02284628067003c0168019002e038447b803314ea0e1428784ad094100ce206811501510066007802d0dc20062007c02d0066180c432803d005a00cc3018865006600b403187c30c06003c4b08aed084e175c1ca8465129d003e2bb800f062216d42db817112ba033a031c5db15d900f63d087db0006003a019c017005a018c01987c3007a016e18787a0807b006420680bb12a100ce01e8019081a00cc02d403d81c2006420683c90f1601ac01e849e80d70f24151897b058629d433a84b50709018e47b802c80331f6c00c87e2808b16a42eb85d90089016e22487a08083297c5404035879210342ed82a9108612b41c2807708aa0102019c5db0b8d00b60198035005a005c070835100b61f0c4d2806280b703841a8805b00c7070400787ef081a025202dc3510552016c28784ad00c61fbc20683c90b7a16cc30885dd0bbe14fc2dc4063801e000c07a87ac80b713dc00787ef081a01da01ac033005a00d43f7805b0a2e20da02dc033006a1fbc20b802d0f32016c3df81770ffe028c056405b806600d43f78417005a26943e182a900b60e14256806280b70f2423c805b08a60e5454f84ae80b7016c0204035803228143ff4033806600d4016801700d601ec4d540a987920d7203dc0e106a201ec04ac0e714e901ee1a8851100ef0f24154838501a2214c509898100fa108c2ef81470b6612c4006406b881a00d2019c31d0065018e1e4806b0b6501061e48479095e102a019c035005a00cc4d58063063e02a43b84033935600d420b802d00660c7c02086cf0f36217452f87ab01461ea2020c11100ee032403d804080ef105c28784ad00ed01ee20b80a3079205dc07e4077854607140cd84db07d60fb402d85b2806700d420b802d063e276c03587710066115c0b2801510020542035c5dd0bbe279402d403586a200d4035800580060012035c02d135601ac00785b700ee1e6c18f80e280ef276c3d04035805a26ac18e803502ee01ac00c85cb001d01ae07a87a2806b0c7c25d841110ba00d400c87a300ee025201ac7ab00d61e0a016c7e5063a1f943ef80b306a20c4c18f87c300f600d43c38771005a02a600a841708ae03fc1e682ab001a02e40dc804f02a20494395893680f70c4c3e1831f0166005c0708351018e10341e480cb070a01ec3b88511002a03fa03dc0e101960e1420683510a22038406583c9081a0bdc2e4807b02222cd407e832b0b6e14dc13489450ace05042f18433150e28ec0a380a900ea0df400683ab0362086411a4111854623c43b940c786261f0c18f80b306a210341e481110ee2005407f80c682231f1c4bd8831017a1dd207fc45710be051c36240fd8f5629bc3c140c7818e039e28883848197103426840c7881a0f2426f40b386a202cc001800f0b2502ce3d087e5063e26ac57180e70f8d027e015800c80bf0fbc26785b280b716a42ee85df008b0dcc1f74017813e005c022805b00be000c1a8801f082a0c040018351003e02cc1ea80af08ae1352059c31b0f09027e00b804500b60c7402f408b816617d202fc3510116007c02f87ad06a2022c04f801e811716d42db87a9081e1e6a02fc79d063e1dc40b680af08ae054202dc04500b6000c0078351003e0c7447b87ee80b7005c02f87a2808b005c3ac8b330eda016c00b8b330eda01143ac8003001e1d8c1e4830f06361d743aa85db07ed016e187831b0eba060c3aa40458eb2000c007840d0ec5005e02281810566017c022801706a21ed42db801f0496022c3f74045802e0acc02f8763008a1d5c02d876d018e027e3028864808b01143b4840d14be))) (q (q (ReplayFast.packedGroup 6 0x70c15e88190052070c0ca80e10b5e136c2dd858701ed021604f8819014a02fc05b877b038602141a88871159a067e18c87c2814b027c3ed80a5054e25e43ef40a5801e02940cec7cd0c0e1f92052c4bb037a10240078819014a0a9c043843f026215dc29b8a9b0ef21ba43a582bd02a6229453b819f033a06dc23a84730b921e3c4d885e3166a19544cc41318f9a18343f140bf81c2206404f8131017d07ae129824d0459079e2eb8ad683cb27b43e141e3819227da0dec46f01bd06b62e889de805700ac006419790e2030407f81c30ab6088c38281a48063156c304828300622c0a0bac34506c5050e00787d281e70c941b140eb8fb610fc3f240b5801e1f343a886ed14ee05341b3836501d602d43e140eb8bc20c5c3d08213015224f44798143001901163bc8517008a1f0c07a80b186421e82022c5bb0ef2003c3e6878f01621e8402283190fc902c601c83170fc900e601c8872808b14543f181570c0e00e40de80eb0bd621f43d987c309a60af416282a7001a02c4022876081e3096441b40a9927a02a408480f310622c3c41880f081e724f44d08196815302a443280f3032e05d42e040f3927a084c08d80f2815321941b28367021a02a40cb81ac815323cc49e8213138e02a411382c483bf110c29d41db887e178a085c5b70672273453f8a6a81670b3c059810b11f906be0a4816783360e3c21181ae8293015c0b381490039076629886be82f7172436986d710961cfc37585fb0bc612642af85310769050e0a1817a83af11740c841558bda2b5c50e406b8c0e01aa01fc247007d039e0aa80e682bf12c415785b280d3160c0348580827704ec02e406980d2223a09ac5370269019e23985d30e2e2c7c033812f02bd073628284e8839305240cd41c1907a27f445241bf863201f445187c2826b2a6428386f5055a13340d0836f0b4204d20c1c157030506f601c879112f506d618b8361067a1f0a0d4c01b06be09720c8c6070b81063608485c0831700a450040438086222a03fc78300fe1f220bdc1210046048a033c49300ce124203cc01f00f10596306818a828b05944424099854e15ca029c09906da014c3344071821a176c13e806b121e222c0378071045a080c10588bd05fa05440a385b2825b102421f809716ca167417188fe82330bd4204843f012e069c29b803302322d92085c1a912cd02ce01b80b281ef16c4153818c81b703dc1704027868625ec4548a8f004e053c0854085801e1f3a03cc0d70335011e15085b280771ac401d40398072145c0734039837a071401c404585de27b201cc00f008a00e43d181b50f9d00e600780470f3e011400281bf0be2175c2ed8038808f176c3e181bf0bb2175c30387a1008e0e5414389ae808f06fc46780450b4e011c3d085db0f8606fc4678607037a071c0d9819d0bae055c04288d300f20c543aa40858b0e176c3e182910bb2175c2d485ab012e0bd415d867f102a203400687b3072a04b40bd80db15f202140a2819a80431174010414f8322053a0dec1bd037f15544ac41bd808a06fc00285d90bae169c0de40058c0e00120dfc00f0bb2175c2d385e111d221bc2a281bd90d20e520dac5d90bae176c1ca87c50aaa181c14383150ef506c62838900835f0f2439a41ad88ba17020d5c607027100ce29b8032815b16dc05640c785f2031a0bcc47f02f1069623f8468833711fc23e419788fe11aa0bac49d0fb905ce24d87dc82db116c3ee412d88b21f7208bc4570fb904560b687dc8213183c3ee410782e61f72080c6050fb9039e47580df801e1f32067c7210b01032e2b186f30dee212c39088888033006456240b5821a058c08a404382ea010a04ac41502fd01fe08388f30442040404a406b8bb62b2c19e88bf06ca09e445b405b866e159c48a80c28097222c1834041881a20dc12c885280570c5c01587c8804b0434065816711e5001e3e48041000d002e0058219002a12ca003c7d7000e1ffc377804b0f560094006802b864200543c140258dde012c3d5802500160f3401587ff00b60e542ef830b044a01ac22780ce80d70254067405b875e0eac035404b857a20c43ba40418f921f5c0038025035500ae006810900fe065a012c6ef00b5001e3eb80e700820e4c294812d004a0c2c18185b10682001c1ea87d7016a038406f802b0fe62af4512402b88fe11f448540258fae039c02083930f961ffc0d787ab009600ac012822d020e033a025c7ff035e1eac0cd80070096016c2d8840d022d016e29385291685012e1c9805b0b621c3c1f9841708d9010607387d7035601040d787ab00961ffc0cdc0b9019d012e18181a5009616c4387834908520e52025c3050b52066a020c1af0f56222c0d687830172012c2a78041163906be00482a30cea1d220d6c3210ffd02d605a876a81cf1f5c29580e70357287407f40e78a56039c0d583af15e906ae05c852b034a0f241fa41a586ee0eac2ae40e78f061ffc111887101cd066e1a483950aba2494426419786920e520cac14102ae136a0c9c7af002a1dca097c475025e124a047c08f144106361fd84008317256c3f0402d89c200b20c4c1d90fc1061e2708250830b2a8c3f04183912e1f820bfca5f0fc105f62f287e082f71384409417783ca1f820b8c4f10fc105a60f187e082cb077c3f0415d89c2146a0adc4ef0fc1055e28787e082ab) (ReplayFast.packedGroup 6 0x5e2054c11f0ef1029e0918778814b04843bc40a382c61de2026c04d0ef1028608e8778809f013c3bc409f81721de204cc16f0ef10256053877880a301443bc408d88c21de2045c4650ef1021608287788103044c3bc407f82061de203ec2cb016500b608c802c80cb06cc032403b8b6a0732009c013007501ee141807e80f3102407140738bbe063a005c2af001501be0078acc80cf2c5c3bc4041824e1de201fc029166900c62288778803b113c3bc401b85b60b740bb813a801308740dc822c800b00a43f1801b07aa003c00488d3000a181c05087a0802b08f42c140098012006c00780010f42000c00a87e50b9214dc0ed87390e7e1d0437f884b0dee197c00e84a30a02158c45a899d12de05842c18475003f00fc1dd888e803b005400487e5003600043d088d50a6e17240ed87430dda1cfc37b87450d121ce4425843f0006003c07081890f9a069c04e81e1055a0c841b580270f8617e43d988fb011a0f7403384a6802b020406f4009882a003c0188009157a234a004c009002a02540a1401580620632004c0410062003c00480810fa500262c3800f031a02843cf8a61002a17040048173126100563c687b10b1a0052004ca6101421e7c2c3801f01b202ec2a380f9003a061c02c806d00e6002200ac32113da1de43e08015022a007c0688547001a02ac0e3804f046a049c0b686a2806301042f080290062218c2e04031806202543ef40318082161c02187df05a21e3c01880d701b21ecc01387c300de03d43d0406f8b9204ac19083250ef223cc145404380521f8a020c7e503221f9400d83d5001e02843cf80050b81006e03c806f00f2010c04284bb00f6010400d881a8083003c3ec841902d602bc07d83c906fd006e03d82b30036031c3e1401b8052010c03d8079083201040f6800f0fb201f404284bb035e0f2441b83ff1426035c2fc815d018a056c0b887bf051e0b9c25d800311e6006c1b0832511160b54045868d15e619e413a407b80f201ec40d408580f2106406f819100f21064020804301be01f401487ff0ff205fc2c383c91426214c06888db01ae17a40cd842b001a1efc0af82e703c901ee001807a80f3010c00780788083010c007804100f32b34469406384fa0d9a020c043001e106403780850fb21e341a38099008201e403140998202206a042c043010a10640c840858f32234c20c810905a2010403180d702cd010e20a85e1001e010c04280a10f9e1e7c04c8117022a034a04cc00f01421e7c2f081dc80d304dc03440858086020608488d280fb042440d404391a6010c3ed406f83021e8202bc8f30369010e2f0802910c620dc1e4804300de06bc0ae83ff1426035c0b8815b03021e8418b88f30f86006c1b0888b01162bcc19080568037006c10b81a880df010c0bf80a30b0e1e8450981490336109452783210ef1010e00080430f41018e0788a1280870c8418b87790f8608a4057804280af02bc3bc404782b22a340764045820e1de2018c40108060f3c0a4819a805b0bd40d38134805300a400787cd0c1a00b43bc80bd004e1f0a016c321004500a600787cd0fca18340318aed03ce17640188394804f0c5c011c0010f4100260a78230800300a40de809f00021f6c20480df127a20640438009097616fc27f80270fc601144e38779032e11043e185d50046054c1b2898d06ce0c943d9825f04fa23cc2db829702ba1e3c094886b05de11cc06680570a6614e40374023837a009c04f80df008a206449e89c7032e1f0c2ea80010fb61de422081e70fc616fc27f80e10b8210240a680470266078c00687b30386008c2db829706620af443585ab0b6211c423a8473106600b40c482ef019a015c12f8363045a07ac10f4057881225144b98561071a1c9c37680e2808f053400484bb037a009c04f80df008a206449e89c7032e1f0c2ea80010fb61de4220894b0fc616fc27f8409010e0a9c03e8081112205743c7804700ae04a409f813d110e10141b187b30296097c2db829706620bbc04c886b019a176423981a5072e01bc2b08533128901be204886112c620f44fe80e2808f002425d80270002037c2df8045054e22440ae8819010206f404f893d138e065c070894b03ce23cc0bc836300b201bc45c881d0a5a179c0a38046808b06f401387e30002037c2df84ff0012027c3ed84091032021c3f280eb0b9214dc0f48a9b13d624042ca83c50dd21c7c3a5836b0f6604bc45289b1132206b412f80f2804f06f4070809f0002037c3ed8819010e20440b2828313f60d8c0a68325004e032404287e501d60112042c1e7083e2c0c5768031023617640d240458b6a10242e4817b10d627bc23883c3005900263ef81bd01c2027c00080df0b8216fc3ed8819038a23044bc803901ea04e44bd85b1054e1f943f187c303c6173c0168471133a02d40224001801e1f3404f87db00121ecc303809f0c1a1f8c49e80a9005203bc40c81bd054225ec503897903860214006807d1146085400040858812021429b878f0b9206c2042c00d037e2bf2004c009005324f406d87608013029405f81c3001e21c43e18131001206f404284091032021c05b843f0b9e14dc01489eb153616541e2836b0dd21d2c19888a5025e068a05bc00f033900a62e7853703d1002616380a5017e00a400781c30012206457e87d30c0e21c40cf87f88053)) (q (ReplayFast.packedGroup 6 0x181c2ed815480130c84003c0df000e00c400487cb0c0e289a004c007006207c446740078fca00243ef85c90026002c01b8001000e1e8418b80110a6e1be445a40118f860d4401b8019067a0aa400e89dc800f1f7c009800b0a0616d42e48009058e0d4400087a1000e14dc45a83170195001e00480010f4210cc1a883170f8601ec19e8029000e00741b0400b801e1f6c00a8013037a17243ef8009058e02ac1a880010f42000c17a81a7062e002c29b8507006601dc2f180350dda0224049873f0cd61c7c3a586f7111206842b38617164e00440fd80e5025d002e3e1835100160066014800680170cf4497801d110a002c0b480ba802b06f4221801301561f7c00087a1008600543a9874b0d1200b200ac7df008614dc00980010f42069c0018015037a00642b0899916021bdc24180ce8033002400087a1037a010c18b87c3067a0aa40018443086e172416383510c3a1a8400c8917163e0cec094801b00ad00660de80090fbe004c05582f5062e1f0c19e82a90a6e005424188850396006412f83610037026400d40199286296a00ac03f002706f42e487df06a2005400087a10086000c29b80130bc61ce43a087430dfe212c32f86ed0412128c2808563090e25bc0b08583025e007a009c7df0012010c29b81bd00021e8400185c90156008c28085631562010c2b187df0a02128c0de84430002037429b87a1000617240078019133a213c3a9874b0776123431586f50026131a00cc1bd0002010c06e87df0a6e1e8424184850b02006439480270049008e0118008804b1f0c31589971145008e01387c3028a1e3a004c0ab01c21f7c01b802300021e8401287bf018a1e6457f802b00121f0c20683c90091002613e804b018e247405d8009014602641af805d042e04440598302801309f448e836101520d0403f82ff00120032015c0d10f3100963d980ab004600043d08351004a010c2b187df0a0214dc25182e9037a172400780690bc6016c38e87290e3e1bfc425862b0dea2b044b7899d15920b3c2408485057203a2012c0370412008e3f28023006e0d440148025062e1f0c003801d0082027c04a802a80830104005401d81460264479888b00ba085c04882328017002c046801c8083086c20683c907e6127c0384025815617243ef83170082064c05d8024808306f43ef85370a0e014c09281a705ea172414780cd009a10dc221804111f6021c01240418b920152005c0a5008201fc0278075001a002c1fa4055837a1f7c33f86851096202c56389990d69013617785c9051e03343ef8507034e14dc2db80770bc600d404480930e7e1a3433586f71292042c0d0807c806f003c3ed40318bc2003c037894d03ce0132012c40d07922a1c1f9843306d20272008c6610c7200dc1358054801f00a43f180010f4200c418a80a1001e1f3430387df037a0094204806100b2141c00087a1113e0dac0188153034e110404d82f506f21ba421c864d107a023c4f48a5900f21d2c38f80030f86076400885830d12098c52588fb0c79009600087a10062154c00787cd0106181c0128760806306f403080590fbe141c00087a1034e000c0458409012e0bd444f836b014200c414882bb0cfe1a1c342884b0ca6189c4058333066a20f44ca899910c100c600787cd0c0e1f0c4a680c100621f2a050c0610fc9022e00787cd0106181c1ba408380c200143b64061801e06f43ef85c9087e022c3e680010f42000c0d380ab062e102408c809705ea020c09687c306f2028429a868d0dd21d2c0308b1f08e61ad430a8499029a02b405f82a9067a2772056c9cd039e030a055c0050ec102860de85c90fbe14f41b589ea81170f5400a81bc80ef17243ef85370bc61d1439f86890dee01dc15d404b80a2012a005c5a90796002a038c0750469012e54f804a80d7287c0c58a3a808f109401ec0af07f9006629b85810e3e0ae423b40158086000400280590f421f6c00187df0a6e00042e4876103b6102406e80970e721d1439f8741025a27ac0f4884b0c561bdc32f84c106d60f141e38019008e296401e80150bf50186204843f0b92020c1bc864d0dd21d2c00c806080b31e3c0648043000a01643f2404d8116013202cc00f0f9a181c4878063027a000405080ab00b21e84035855280b3181c0318059121e04f41a780c1015a01c43e540a18c0e018c48783250fbe1404251827d018e02643e188050e8e1d2c37a8b57014201444ac85ec81a7017410b830281a310340c240c981ce1f92063c36706c60264445409181020c0a029c5370a0e069c394871f0d1200d4221802c803b00741ca40358e761bd401a40118122102428386db0dfa014c4b28011094e0ab2062c0290ffd02d605180b4817f00a43de40bd8812070205dc095013e003205cc04502190216157808480e301c411181b90e0902360468051008102de4c680a3013223cc0ba40b581320172026c0310729012e026804f111624e400682b100fe012a059c07f001902b607f87cc80b714dc2f181df01fa0c5c28084a30b020eec245848d00b6192c3798ac90027131415c801301d9016e28085830946000c40a86ff00b62adc13781d30cf619cc29186b480d3158c39c87410dfe212c32f81d5133a01a44b740858432002c042830a8093158c05687530e9e1a543218049115d02be0e48400802f01fc00b40ab821e) (q (ReplayFast.packedGroup 4 0xc8418b87c305520cf401789dd001a002c00e4003800e03743ed87b30f420a3c04b84090006003c3f280eb0b920c8418b87c300121e3c0e880bd019a04ac19c86410c3e1af41c1803b0e0e1c0434a837901aa152a008c0070b0e004c50983c9081a20dc01e8047085601ac0084013800e161c009400f8c0e00aa004c007001209f4018800f005a0d841058151006a222a009c3c9081a011c52683f0801b1f0c0068394801f00c405a803901020662006c33d125d001e06f80230002001c05887e4800f001c00a8033127a006c0138b0c800f037c002800702120082003c01f0ec21f9406f87a1012e172418b87c3001a001c00986b90031003600a8017001e002c028800d004a007403f83a9014d007e01987da802f1bbc00f8029002e00da014c015003e00fc2ef8029001900fe042800c805f0aa419e8066804f0a9c4be802e801f00cc00f8027001d00e604c80a31116034a01bc073072900d6036822c8067005441b4007838e001a018c1bb000d00be4738006805b2944003402b8072001a014c065000d009e0d98006804b060c00340218042001a011c1ab000d007e0a08006803700bc003401982fa001a00ac157000d004e0ca80068023017c003400f925a001a005c559000d002628b8007801e1f6c00087a1000e00243f2855301be) (ReplayFast.packedGroup 1 0xdf0002001400187a103ae1f94190800700061d840218109008a02dc03187b3040e1e3c4f680b90f85000e00880430ec2000c3d0800f0fca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h22 h30 h36 h43 h58 h60 h63 h64 h92 h100 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u86 := (R (R (R Z4005 u22 22) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u107 := (R (R (R Z4106 u36 36) u43 43) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1006,(R (R u107 Z2220 107) u123 123),(R (R u63 Z3236 63) u64 64)⟩,⟨(R u65 Z422 65),(R u86 Z1222 86),Z2436,Z3564⟩,⟨Z628,Z1489,Z2648,Z3786⟩,⟨Z810,Z1765,(R Z2880 u64 64),Z3975⟩⟩,⟨⟨(R u65 Z65 65),(R u86 Z1105 86),Z2299,Z3328⟩,⟨Z469,(R u121 Z1265 121),Z2487,Z3610⟩,⟨(R Z701 u94 94),(R u30 Z1519 30),(R u37 Z2716 37),Z3828⟩,⟨Z868,(R u37 Z1910 37),(R u57 Z2927 57),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨Z181,(R u7 Z1145 7),Z2342,Z3390⟩,⟨Z490,(R (R Z1338 u92 92) u122 122),Z2557,Z3663⟩,⟨(R u71 Z742 71),Z1582,Z2781,Z3877⟩,⟨Z906,(R (R Z2062 u100 100) u103 103),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4050⟩⟩,⟨⟨(R u7 Z339 7),Z1187,Z2373,Z3500⟩,⟨Z546,(R (R Z1392 u92 92) u123 123),Z2594,Z3746⟩,⟨Z785,(R (R Z1653 u92 92) u94 94),(R u63 Z2808 63),(R (R Z3948 u36 36) u100 100)⟩,⟨Z956,(R Z2138 u58 58),Z3158,(R (R Z4109 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1021 u92 92),Z2236,Z3305⟩,⟨Z443,Z1228,Z2444,Z3570⟩,⟨Z644,(R Z1497 u94 94),(R (R Z2668 u36 36) u60 60),Z3794⟩,⟨(R u1 Z823 1),(R u37 Z1876 37),(R Z2885 u64 64),Z3982⟩⟩,⟨⟨(R u65 Z70 65),(R u86 Z1115 86),(R u101 Z2311 101),Z3338⟩,⟨Z476,(R u121 Z1274 121),(R u57 Z2503 57),Z3616⟩,⟨Z705,(R u63 Z1557 63),(R u101 Z2734 101),Z3832⟩,⟨Z880,(R u101 Z1936 101),(R u121 Z2940 121),Z4029⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z1151,Z2354,Z3430⟩,⟨Z496,Z1346,(R Z2565 u58 58),Z3689⟩,⟨(R u71 Z749 71),Z1591,(R u86 Z2788 86),Z3881⟩,⟨Z910,(R u121 (R u107 Z2093 107) 121),(R u63 (R u57 Z3106 57) 63),Z4061⟩⟩,⟨⟨(R u7 Z344 7),Z1200,Z2377,Z3508⟩,⟨Z569,Z1397,Z2619,Z3759⟩,⟨Z795,Z1712,(R u63 Z2817 63),Z3955⟩,⟨(R Z968 u67 67),(R Z2143 u58 58),(R Z3205 u122 122),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1044 u5 5) u22 22),(R u124 (R u107 Z2255 107) 124),(R Z3314 u127 127)⟩,⟨Z453,(R u57 Z1242 57),(R Z2456 u64 64),Z3577⟩,⟨Z679,(R u30 Z1503 30),(R u124 Z2678 124),Z3818⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u57 Z2919 57),Z3990⟩⟩,⟨⟨Z152,(R u86 Z1125 86),Z2325,Z3353⟩,⟨Z480,(R u121 Z1280 121),(R u121 Z2523 121),Z3620⟩,⟨(R u7 Z716 7),(R u63 Z1566 63),Z2753,Z3854⟩,⟨(R u86 Z895 86),(R u101 Z1940 101),(R u121 Z2944 121),Z4035⟩⟩,⟨⟨(R u86 Z293 86),(R u71 Z1167 71),Z2365,Z3436⟩,⟨Z520,Z1362,Z2579,Z3696⟩,⟨Z768,Z1606,(R u86 Z2794 86),Z3885⟩,⟨Z926,(R u121 (R u107 Z2106 107) 121),(R u63 (R u57 Z3116 57) 63),Z4072⟩⟩,⟨⟨(R u71 Z365 71),(R Z1205 u22 22),Z2382,Z3515⟩,⟨Z576,Z1405,Z2630,Z3764⟩,⟨Z799,(R (R Z1735 u33 33) u36 36),(R (R Z2853 u103 103) u127 127),Z3962⟩,⟨Z977,(R Z2166 u122 122),(R (R Z3210 u94 94) u122 122),Z4148⟩⟩⟩,⟨⟨⟨Z61,(R u86 Z1054 86),(R u124 Z2265 124),Z3321⟩,⟨Z458,(R u57 Z1250 57),(R Z2461 u64 64),Z3591⟩,⟨Z689,(R u30 Z1510 30),(R u124 Z2691 124),Z3824⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),(R u57 Z2923 57),Z3997⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1129,Z2333,Z3384⟩,⟨Z484,(R u30 Z1305 30),(R Z2537 u97 97),Z3644⟩,⟨(R u71 Z733 71),(R u63 Z1572 63),Z2765,Z3873⟩,⟨(R u86 Z902 86),Z2026,(R u57 Z3014 57),Z4044⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),Z2369,Z3446⟩,⟨(R u107 Z529 107),Z1366,(R Z2589 u122 122),Z3713⟩,⟨Z776,(R u30 Z1620 30),(R u86 Z2798 86),Z3942⟩,⟨Z945,Z2126,(R u121 Z3137 121),Z4077⟩⟩,⟨⟨(R u1 Z389 1),Z1213,(R u107 Z2409 107),Z3545⟩,⟨(R Z597 u92 92),Z1447,(R Z2642 u123 123),Z3780⟩,⟨Z806,(R (R Z1759 u97 97) u100 100),Z2865,(R (R Z3968 u36 36) u100 100)⟩,⟨Z992,(R u107 Z2198 107),(R (R u63 Z3232 63) u64 64),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1017 u92 92),(R (R u107 Z2221 107) u123 123),(R u124 Z3301 124)⟩,⟨(R u65 Z424 65),(R u86 Z1223 86),Z2437,Z3566⟩,⟨Z631,(R Z1494 u94 94),Z2651,Z3787⟩,⟨Z811,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R Z2881 u64 64),Z3976⟩⟩,⟨⟨(R u65 Z66 65),(R u86 Z1109 86),(R u101 Z2304 101),Z3333⟩,⟨Z470,(R u121 Z1268 121),(R u57 Z2490 57),Z3613⟩,⟨(R Z702 u94 94),(R u30 (R Z1525 u22 22) 30),Z2722,Z3829⟩,⟨Z873,(R u37 Z1911 37),(R u57 Z2928 57),Z4025⟩⟩,⟨⟨Z184,(R u7 Z1146 7),Z2343,Z3397⟩,⟨Z491,(R (R Z1339 u94 94) u122 122),Z2560,Z3665⟩,⟨(R u71 Z745 71),Z1584,(R u86 Z2783 86),Z3878⟩,⟨(R u86 Z907 86),Z2064,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u7 Z340 7),Z1189,Z2374,Z3501⟩,⟨Z557,(R Z1393 u123 123),Z2615,Z3754⟩,⟨Z787,(R (R Z1654 u92 92) u94 94),(R u63 Z2811 63),Z3951⟩,⟨Z958,(R Z2140 u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z4110 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1022 u92 92),(R u107 Z2250 107),(R u124 Z3307 124)⟩,⟨Z444,Z1233,Z2446,Z3572⟩,⟨(R Z647 u69 69),(R Z1498 u94 94),(R (R Z2671 u36 36) u60 60),Z3795⟩,⟨(R u1 Z827 1),(R u37 Z1885 37),Z2887,Z3983⟩⟩,⟨⟨(R u65 Z71 65),(R u86 Z1121 86),(R u101 Z2316 101),Z3339⟩,⟨Z477,(R u121 Z1276 121),(R u57 Z2506 57),Z3617⟩,⟨(R u7 Z710 7),(R u63 Z1560 63),(R u101 Z2736 101),Z3833⟩,⟨Z884,(R u101 Z1937 101),(R u121 Z2941 121),Z4030⟩⟩,⟨⟨Z284,(R u71 Z1161 71),Z2359,Z3432⟩,⟨Z499,Z1347,(R Z2566 u58 58),Z3690⟩,⟨(R u71 Z751 71),(R Z1603 u127 127),Z2791,Z3882⟩,⟨Z917,(R u121 Z2096 121),(R u57 Z3110 57),Z4063⟩⟩,⟨⟨Z360,Z1201,Z2378,Z3509⟩,⟨Z571,Z1399,Z2623,Z3760⟩,⟨Z796,Z1729,(R u63 Z2821 63),Z3956⟩,⟨(R Z969 u67 67),Z2152,(R (R Z3206 u94 94) u122 122),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1046 u5 5) u22 22),(R u107 Z2256 107),Z3317⟩,⟨Z454,(R u57 Z1244 57),(R Z2458 u64 64),Z3578⟩,⟨Z680,(R u30 Z1504 30),(R u124 Z2682 124),Z3820⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u57 Z2920 57),Z3993⟩⟩,⟨⟨Z153,(R (R u86 Z1126 86) u94 94),Z2329,Z3359⟩,⟨Z481,Z1288,(R u121 Z2525 121),Z3632⟩,⟨(R u7 Z722 7),(R u63 Z1568 63),Z2754,Z3861⟩,⟨(R u86 Z897 86),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1169 71),Z2366,Z3437⟩,⟨(R u107 Z523 107),Z1363,Z2580,Z3707⟩,⟨Z771,(R u30 Z1607 30),(R u86 Z2795 86),Z3886⟩,⟨Z932,(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63),Z4073⟩⟩,⟨⟨(R u71 Z366 71),(R u86 Z1209 86),(R u63 Z2385 63),Z3519⟩,⟨Z594,Z1406,Z2632,Z3775⟩,⟨Z800,Z1755,(R (R Z2856 u103 103) u127 127),Z3963⟩,⟨Z986,(R Z2167 u122 122),(R u63 Z3225 63),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u86 Z1058 86),(R u124 Z2268 124),Z3322⟩,⟨Z459,(R u57 Z1251 57),Z2471,Z3596⟩,⟨Z691,(R u30 Z1512 30),(R Z2696 u100 100),Z3825⟩,⟨Z859,(R u37 Z1907 37),(R u57 Z2924 57),Z4017⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u7 Z1135 7),Z2335,Z3385⟩,⟨Z485,(R Z1312 u58 58),Z2541,Z3645⟩,⟨(R u71 Z736 71),Z1574,Z2767,Z3874⟩,⟨(R u86 Z903 86),Z2031,(R u124 Z3095 124),Z4045⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1175 71),Z2370,Z3449⟩,⟨(R u107 Z535 107),(R (R Z1389 u92 92) u123 123),(R Z2591 u122 122),Z3715⟩,⟨Z777,(R Z1631 u64 64),(R u86 Z2799 86),Z3943⟩,⟨Z947,Z2128,(R u121 Z3138 121),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z392 1),Z1217,(R u107 Z2415 107),Z3546⟩,⟨(R Z598 u92 92),Z1473,(R Z2644 u123 123),Z3782⟩,⟨Z807,(R (R Z1760 u97 97) u100 100),Z2869,Z3971⟩,⟨Z994,(R u107 Z2205 107),(R (R u63 Z3233 63) u64 64),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1018 u92 92),(R (R u107 Z2222 107) u123 123),(R u124 Z3302 124)⟩,⟨Z436,(R u86 Z1224 86),Z2439,Z3568⟩,⟨Z635,(R Z1495 u94 94),Z2654,Z3789⟩,⟨(R u1 Z814 1),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2883 u64 64),Z3978⟩⟩,⟨⟨(R u65 Z68 65),(R u86 Z1112 86),(R u101 Z2307 101),Z3335⟩,⟨Z472,(R u121 Z1270 121),(R u57 Z2493 57),Z3614⟩,⟨(R Z703 u94 94),Z1553,(R u101 Z2729 101),Z3830⟩,⟨Z878,(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58),Z4027⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u7 Z1148 7),Z2345,Z3424⟩,⟨Z493,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2562 u58 58),Z3666⟩,⟨(R u71 Z746 71),Z1585,Z2784,Z3879⟩,⟨(R u86 Z908 86),(R u57 Z2070 57),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4056⟩⟩,⟨⟨(R u7 Z341 7),Z1191,Z2375,Z3505⟩,⟨Z561,Z1395,Z2616,Z3756⟩,⟨Z788,(R (R Z1655 u92 92) u94 94),Z2813,Z3953⟩,⟨Z961,(R Z2141 u58 58),Z3186,(R (R Z4112 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1023,(R u124 (R u107 Z2252 107) 124),(R u124 Z3308 124)⟩,⟨Z450,Z1235,Z2450,Z3574⟩,⟨(R Z651 u69 69),Z1499,Z2674,Z3801⟩,⟨(R u1 Z830 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2894,Z3984⟩⟩,⟨⟨Z87,(R (R u86 Z1123 86) u94 94),(R u101 Z2317 101),Z3351⟩,⟨Z478,(R u121 Z1277 121),(R u121 Z2516 121),Z3618⟩,⟨(R u7 Z713 7),(R u63 Z1562 63),(R u101 Z2742 101),Z3835⟩,⟨(R u86 Z891 86),(R u101 Z1938 101),(R u121 Z2942 121),Z4032⟩⟩,⟨⟨(R u86 Z287 86),(R u71 Z1163 71),Z2361,Z3433⟩,⟨(R (R Z515 u3 3) u43 43),Z1355,(R Z2567 u58 58),Z3691⟩,⟨Z758,(R Z1604 u127 127),(R u86 Z2792 86),Z3883⟩,⟨Z919,(R u121 Z2100 121),(R u57 Z3111 57),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R u71 Z361 71),Z1202,Z2379,Z3510⟩,⟨Z572,Z1400,Z2624,Z3762⟩,⟨Z797,Z1732,(R u63 Z2824 63),Z3958⟩,⟨Z970,Z2161,(R (R Z3207 u94 94) u122 122),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1047 u5 5) u22 22),(R u124 (R u107 Z2259 107) 124),Z3318⟩,⟨Z455,(R u57 Z1245 57),(R Z2459 u64 64),Z3579⟩,⟨Z682,(R u30 Z1506 30),(R u124 Z2684 124),Z3821⟩,⟨(R u65 Z847 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2921 57),Z3994⟩⟩,⟨⟨Z155,(R (R u86 Z1127 86) u94 94),Z2330,Z3375⟩,⟨Z482,(R u30 Z1293 30),(R u121 Z2529 121),Z3633⟩,⟨(R u7 Z723 7),(R u63 Z1569 63),Z2758,Z3866⟩,⟨Z899,Z2011,(R u63 (R u57 Z3010 57) 63),Z4041⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1171 71),Z2367,Z3439⟩,⟨Z525,Z1364,Z2583,Z3708⟩,⟨Z774,(R u30 Z1608 30),Z2796,Z3939⟩,⟨Z935,Z2117,(R u63 (R u57 Z3118 57) 63),Z4074⟩⟩,⟨⟨(R u71 Z368 71),(R u86 Z1210 86),(R u63 Z2392 63),Z3524⟩,⟨(R Z595 u92 92),Z1408,Z2636,Z3776⟩,⟨Z801,Z1756,(R (R Z2857 u103 103) u127 127),Z3964⟩,⟨Z989,(R Z2168 u122 122),(R u63 Z3230 63),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1060,(R u37 Z2278 37),Z3324⟩,⟨Z460,(R u57 Z1253 57),Z2474,Z3602⟩,⟨Z693,(R u30 Z1513 30),Z2700,Z3826⟩,⟨Z864,(R u37 Z1908 37),(R u57 Z2925 57),Z4018⟩⟩,⟨⟨Z178,(R u7 Z1137 7),Z2340,Z3386⟩,⟨Z486,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2551,Z3651⟩,⟨(R u71 Z739 71),Z1580,Z2770,Z3875⟩,⟨Z904,(R (R Z2033 u36 36) u39 39),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4046⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1177,Z2371,Z3469⟩,⟨(R u107 Z538 107),(R (R Z1390 u92 92) u123 123),(R Z2592 u122 122),Z3733⟩,⟨Z778,Z1641,Z2800,Z3944⟩,⟨Z948,Z2132,(R u121 Z3149 121),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z415 65),(R u86 Z1219 86),(R (R Z2432 u103 103) u127 127),Z3550⟩,⟨(R Z620 u5 5),Z1484,(R Z2645 u123 123),Z3783⟩,⟨Z808,(R (R Z1761 u97 97) u100 100),Z2875,Z3973⟩,⟨Z995,(R (R u107 Z2217 107) u123 123),(R (R u63 Z3234 63) u64 64),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1020 u92 92),Z2223,(R u124 Z3303 124)⟩,⟨Z440,Z1225,Z2440,Z3569⟩,⟨Z637,(R Z1496 u94 94),Z2660,Z3792⟩,⟨(R u1 Z817 1),(R u37 Z1875 37),(R Z2884 u64 64),Z3981⟩⟩,⟨⟨(R u65 Z69 65),(R u86 Z1114 86),(R u101 Z2310 101),Z3337⟩,⟨Z473,(R u121 Z1271 121),(R u57 Z2497 57),Z3615⟩,⟨(R Z704 u94 94),Z1554,(R u101 Z2732 101),Z3831⟩,⟨Z879,(R u101 Z1933 101),(R u121 Z2939 121),Z4028⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u7 Z1149 7),Z2346,Z3425⟩,⟨Z494,Z1341,(R Z2563 u58 58),Z3670⟩,⟨(R u71 Z748 71),Z1590,(R u86 Z2786 86),Z3880⟩,⟨(R u86 Z909 86),(R u57 Z2074 57),Z3105,Z4058⟩⟩,⟨⟨(R u7 Z343 7),Z1199,Z2376,Z3506⟩,⟨Z564,Z1396,Z2618,Z3758⟩,⟨Z790,(R (R Z1658 u92 92) u94 94),(R u63 Z2815 63),Z3954⟩,⟨(R Z966 u67 67),(R Z2142 u58 58),Z3192,Z4133⟩⟩⟩,⟨⟨⟨Z35,Z1041,(R u107 Z2253 107),(R u124 Z3309 124)⟩,⟨Z452,(R u57 Z1239 57),Z2453,Z3575⟩,⟨Z652,(R u30 Z1501 30),(R u124 Z2675 124),Z3803⟩,⟨Z833,(R u101 Z1891 101),Z2909,(R (R Z3987 u36 36) u100 100)⟩⟩,⟨⟨Z141,(R (R u86 Z1124 86) u94 94),(R u101 Z2320 101),Z3352⟩,⟨Z479,(R u121 Z1279 121),(R u121 Z2519 121),Z3619⟩,⟨(R u7 Z714 7),(R u63 Z1563 63),Z2748,Z3841⟩,⟨Z892,(R u101 Z1939 101),(R u121 Z2943 121),Z4034⟩⟩,⟨⟨(R u86 Z290 86),(R u71 Z1165 71),Z2362,Z3434⟩,⟨(R (R Z519 u3 3) u43 43),Z1358,Z2570,Z3692⟩,⟨Z764,(R Z1605 u127 127),Z2793,Z3884⟩,⟨Z922,(R u121 (R u107 Z2102 107) 121),(R u57 Z3112 57),Z4070⟩⟩,⟨⟨(R u71 Z362 71),(R Z1203 u22 22),Z2381,Z3512⟩,⟨Z573,Z1402,Z2626,Z3763⟩,⟨Z798,(R (R Z1734 u33 33) u36 36),(R Z2829 u39 39),Z3960⟩,⟨Z976,(R Z2164 u122 122),(R (R Z3209 u94 94) u122 122),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u86 Z1051 86),(R u124 Z2261 124),Z3319⟩,⟨Z456,(R u57 Z1248 57),(R Z2460 u64 64),Z3589⟩,⟨Z685,(R u30 Z1507 30),(R u124 Z2688 124),Z3823⟩,⟨(R u65 Z849 65),Z1905,(R u57 Z2922 57),Z3995⟩⟩,⟨⟨Z158,(R (R u86 Z1128 86) u94 94),Z2332,Z3382⟩,⟨Z483,(R u30 Z1299 30),(R u121 Z2532 121),Z3635⟩,⟨(R u7 Z725 7),(R u63 Z1571 63),Z2764,Z3868⟩,⟨(R u86 Z901 86),Z2025,(R u63 (R u57 Z3012 57) 63),Z4043⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),Z2368,Z3443⟩,⟨(R u107 Z526 107),Z1365,(R Z2588 u122 122),Z3710⟩,⟨Z775,(R u30 Z1617 30),(R u86 Z2797 86),Z3940⟩,⟨(R Z943 u3 3),Z2124,(R u121 Z3136 121),Z4075⟩⟩,⟨⟨Z387,(R u86 Z1212 86),(R (R Z2404 u39 39) u43 43),Z3540⟩,⟨(R Z596 u92 92),Z1411,(R Z2641 u123 123),Z3778⟩,⟨Z805,Z1758,Z2859,Z3965⟩,⟨Z991,(R Z2169 u122 122),(R u63 Z3231 63),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1075 u69 69),(R u37 Z2291 37),Z3327⟩,⟨Z467,(R u57 Z1254 57),Z2482,Z3604⟩,⟨(R Z699 u94 94),(R u30 Z1516 30),(R u37 Z2703 37),Z3827⟩,⟨Z866,(R u37 Z1909 37),(R u57 Z2926 57),Z4019⟩⟩,⟨⟨Z179,(R u7 Z1139 7),Z2341,Z3388⟩,⟨Z488,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2553,Z3661⟩,⟨(R u71 Z740 71),Z1581,Z2780,Z3876⟩,⟨Z905,(R (R Z2034 u36 36) u39 39),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4048⟩⟩,⟨⟨Z334,Z1182,Z2372,Z3486⟩,⟨(R Z540 u67 67),(R (R Z1391 u92 92) u123 123),(R Z2593 u122 122),Z3735⟩,⟨Z779,Z1642,Z2806,Z3945⟩,⟨Z952,Z2135,(R u121 Z3150 121),(R (R Z4108 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z418 65),(R u86 Z1220 86),Z2435,Z3563⟩,⟨(R Z621 u5 5),Z1487,Z2647,Z3784⟩,⟨Z809,(R (R Z1762 u97 97) u100 100),Z2878,Z3974⟩,⟨Z996,(R (R u107 Z2219 107) u123 123),(R (R u63 Z3235 63) u64 64),Z4163⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
