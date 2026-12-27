import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2447149 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304358772929) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (lf 55530505183301) (lf 9445746397716005126304)) (node (node (lf 5436219409) (lf 3375413) (lf 5436219409) (lf 5436219409)) (lf 1417261) (lf 7315628109) (lf 66528037642313)) (node (node (lf 100615582834835) (lf 3195229) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 990879889489084564) (lf 3506559) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126002723126591642) (lf 53332555767885) (lf 8523800663))) (node (node (node (lf 13221568645) (lf 3326211) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 123159664394326) (lf 15369281699) (lf 15369281699)) (lf 125907840311429) (lf 1876069)) (node (node (lf 5570224147) (lf 3326269) (lf 5570224147) (lf 5570224147)) (lf 1062946280693907620) (lf 62128917192777) (lf 15638241481)) (node (node (lf 18143619751945) (lf 3391845) (lf 18143619751945) (lf 18143619751945)) (lf 3825508373) (lf 9076798002144061571222) (lf 62129856913457)) (node (node (lf 10805829783) (lf 123155772080156) (lf 10805829783) (lf 10805829783)) (lf 69823350956087) (lf 69825498701915) (lf 2039929))) (node (node (node (lf 110511187370117) (lf 3326223) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282355879) (lf 131956831289446) (lf 12282355879) (lf 12282355879)) (lf 40136939708425) (lf 1044961022799544484)) (node (node (lf 5704425491) (lf 3342663) (lf 5704425491) (lf 5704425491)) (lf 11745452199) (lf 1080987069898653840) (lf 16040943787)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 123709622493337) (lf 9445818464107210014896)) (node (node (lf 18143888220177) (lf 139649520484396) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 140202699612319) (lf 8523833435))) (node (node (node (lf 918828891648401540) (lf 3326235) (lf 918828891648401540) (lf 918828891648401540)) (lf 127555161342116) (lf 8560262138234951729288) (lf 9076870068535266394310)) (node (node (lf 117108525670533) (lf 3277139) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783085) (lf 46734814781461) (lf 130307900350637)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 8255168603) (lf 2023651)) (node (node (lf 106113677893785) (lf 123157785346106) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 123710025212065) (lf 14093884494345342271550)))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 131954818023496) (lf 15235113123) (lf 15235113123)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 14026940557) (lf 3506485) (lf 14026940557) (lf 14026940557)) (lf 3288703013) (lf 14832738501) (lf 15638257893)) (node (node (lf 118209782161559) (lf 3211615) (lf 118209782161559) (lf 118209782161559)) (lf 417811) (lf 12618104422856248672326) (lf 140203907735783)) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (lf 483357) (lf 12839366271999406604316) (lf 7986667575))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (lf 1026932878649892996) (lf 59930162274341)) (node (node (lf 12013707411) (lf 3408193) (lf 12013707411) (lf 12013707411)) (lf 1062946280693858444) (lf 12396644407632368042000) (lf 16712016073)) (node (node (lf 10330428900450345598996) (lf 3539301) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638307680295) (lf 123709622509781) (lf 13577312605488510992464)) (node (node (lf 12819095707) (lf 1277980) (lf 12819095707) (lf 12819095707)) (lf 34638576148511) (lf 69825364451415) (lf 1693419988264484920))) (node (node (node (lf 13490069641) (lf 3227927) (lf 13490069641) (lf 13490069641)) (node (lf 127005875364007) (lf 136355548954736) (lf 127005875364007) (lf 127005875364007)) (lf 12101532526851584983048) (lf 61029942616135)) (node (node (lf 46730922074117) (lf 3457353) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 5704933395) (lf 62129722712165)) (node (node (lf 972865490711117960) (lf 3408241) (lf 972865490711117960) (lf 972865490711117960)) (lf 855784546461073558) (lf 136904298930377) (lf 1007735)) (node (node (lf 53328528744465) (lf 116560447045686) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117023) (lf 1144036915530088606) (lf 17114816699))) (node (node (node (lf 385055) (lf 3391779) (lf 385055) (lf 385055)) (lf 127555161325704) (lf 876635) (lf 9076870068535266164902)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 1531270608053633044) (lf 130307497500845)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 16846135515) (lf 2056403)) (node (node (lf 123708011454621) (lf 1523770) (lf 123708011454621) (lf 123708011454621)) (lf 4362477601) (lf 141302345490593) (lf 141304358756543)))) (node (node (node (node (lf 2483101701) (lf 3162371) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 117661971955796) (lf 55528357404707) (lf 55528357404707)) (lf 117111747322053) (lf 6913024035)) (node (node (lf 11879587985) (lf 3424567) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 14832738445) (lf 136904835915977)) (node (node (lf 819742003801809042) (lf 3342687) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959840803) (lf 122610110882003) (lf 140203773452463)) (node (node (lf 6375612447) (lf 1245208) (lf 6375612447) (lf 6375612447)) (lf 4362444829) (lf 121510733455517) (lf 16712130743))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 126458870415456) (lf 30239724199971) (lf 30239724199971)) (lf 179226167279687) (lf 13134568226422339960868)) (node (node (lf 14161207443) (lf 3522881) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 132505178579089) (lf 7315742819)) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (lf 93694038668630720082395158) (lf 123709622509769) (lf 13577312604388730732592)) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 123710025195735) (lf 141303956185305))) (node (node (node (lf 95117487743109) (lf 3408153) (lf 95117487743109) (lf 95117487743109)) (node (lf 15637733541) (lf 139654620758136) (lf 15637733541) (lf 15637733541)) (lf 128107132035269) (lf 108203214782563847118798886)) (node (node (lf 5704491029) (lf 3195211) (lf 5704491029) (lf 5704491029)) (lf 62125695688749) (lf 14430150867) (lf 62129722662957)) (node (node (lf 10404369013426501156891) (lf 3506545) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1107989974220062870) (lf 9150593986187843240136) (lf 1007715)) (node (node (lf 87046201075363972919820304) (lf 126456051843126) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866543) (lf 53332689952801) (lf 69827243663455))) (node (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 1925339) (lf 66527500755045)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 117112149942421) (lf 1957999)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 14967070875) (lf 1728691)) (node (node (lf 123708011454609) (lf 117660629778496) (lf 123708011454609) (lf 123708011454609)) (lf 106115624206496) (lf 141302345474209) (lf 9445881521099197104318)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 131955623329876) (lf 55528357404677) (lf 55528357404677)) (lf 117111478853765) (lf 15772475619)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (lf 130303739125925) (lf 53331750395977) (lf 132506789388489)) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 119311441649815) (lf 1144045712696983726)) (node (node (lf 6375596055) (lf 105563585773596) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 121510330736797) (lf 16577781975))) (node (node (node (lf 1188989885118226436) (lf 3211535) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1324114368627269666) (lf 131956697071716) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14362935495) (lf 130307497435301)) (node (node (lf 1677893651) (lf 3293509) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 132506252353681) (lf 15906726115)) (node (node (lf 119307817394327) (lf 3178861) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730989123407757334) (lf 119311441666201) (lf 141303419363505)) (node (node (lf 53328528793629) (lf 126455380754476) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405495) (lf 123710025162911) (lf 136905708339416))) (node (node (node (lf 95118293049477) (lf 3522841) (lf 95118293049477) (lf 95118293049477)) (lf 11879620745) (lf 128107668971721) (lf 131407277777095)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446929) (lf 14430134419) (lf 13429734148749316948012)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 8120639543) (lf 1794139) (lf 811059)) (node (node (lf 106113677910169) (lf 105565599039546) (lf 106113677910169) (lf 106113677910169)) (lf 7084410014100092207262) (lf 1585320401457348640) (lf 14093884496544902529118))) (node (node (node (lf 3288473609) (lf 3178801) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 6241787981) (lf 66527500755017)) (node (node (lf 10256632915856673923090) (lf 3490135) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16174817457) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 121506840682651) (lf 3383707) (lf 121506840682651) (lf 121506840682651)) (lf 855786745484361882) (lf 1810525) (lf 8121147495)) (node (node (lf 6644080675) (lf 131954281152576) (lf 6644080675) (lf 6644080675)) (lf 1153027620231053472) (lf 141302345375905) (lf 141304358969569))))) (node (node (node (node (node (lf 286739) (lf 141303956250849) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 117661166649416) (lf 12013838499) (lf 12013838499)) (lf 55531042054213) (lf 9445746397715736690848)) (node (node (lf 82209907429036952849055752) (lf 3391797) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288703019) (lf 14027432133) (lf 132506789404901)) (node (node (lf 118207768879251) (lf 3244381) (lf 118207768879251) (lf 118207768879251)) (lf 450611) (lf 1761367) (lf 13503521126143666995246)) (node (node (lf 990879889489084556) (lf 3539327) (lf 990879889489084556) (lf 990879889489084556)) (lf 9224227823600260169882) (lf 53332555767837) (lf 8523800631))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (lf 125908377182341) (lf 57731139264581)) (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707655931444491223180) (lf 53331750363153) (lf 136905372803273)) (node (node (lf 31337759285257) (lf 3424613) (lf 31337759285257) (lf 31337759285257)) (lf 303125) (lf 9076770979996205891734) (lf 62129856716849)) (node (node (lf 12819112095) (lf 126454307012636) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 69825498701911) (lf 206716307161192))) (node (node (node (lf 13490004101) (lf 3440913) (lf 13490004101) (lf 13490004101)) (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (lf 57729259986953) (lf 1062975421309026468)) (node (node (lf 1946361877) (lf 3375433) (lf 1946361877) (lf 1946361877)) (lf 12819226795) (lf 1728595) (lf 15772442795)) (node (node (lf 972865490711134356) (lf 3309935) (lf 972865490711134356) (lf 972865490711134356)) (lf 135802505322663) (lf 136903762026697) (lf 8892402629997261095088)) (node (node (lf 53328528777241) (lf 102266795671606) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 140202699579551) (lf 8523833403))) (node (node (node (lf 918828892453707908) (lf 3522847) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881714614408) (lf 8560262142083443769480) (lf 9076870068535266394278)) (node (node (lf 702645114753925252) (lf 3342675) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849709) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120705081) (lf 104576584825608357357961242) (lf 2023635)) (node (node (lf 123705863938201) (lf 125356808634426) (lf 123705863938201) (lf 123705863938201)) (lf 4362592313) (lf 123710025179345) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335443) (lf 1157564758855909600) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 136352864600136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042021381) (lf 7181475939)) (node (node (lf 10805715081) (lf 3522869) (lf 10805715081) (lf 10805715081)) (lf 7315267629) (lf 15906480325) (lf 136905372803303)) (node (node (lf 100615985488019) (lf 3244383) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 12618104422856248672278) (lf 132507192058031)) (node (node (lf 2214846491) (lf 117657945423896) (lf 2214846491) (lf 2214846491)) (lf 3959791645) (lf 12839352759550854397980) (lf 17114800375))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 1753174) (lf 125905692565637) (lf 125905692565637)) (lf 1026937276964839556) (lf 13134568226422340206660)) (node (node (lf 14161191059) (lf 3440961) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 12396716465226405969936) (lf 9150666052579048063176)) (node (node (lf 10330428896601853558792) (lf 3359079) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638307680279) (lf 119311441764553) (lf 13577312605488510992432)) (node (node (lf 14966579355) (lf 139648446742556) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 69825364418591) (lf 206716307046456))) (node (node (node (lf 13490135177) (lf 3277079) (lf 13490135177) (lf 13490135177)) (node (lf 1035927981531652258) (lf 1966192) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12101532530700077023240) (lf 61029808365639)) (node (node (lf 5704458261) (lf 3490121) (lf 5704458261) (lf 5704458261)) (lf 16040583343) (lf 6107619411) (lf 62129722712109)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (lf 1107989974220161190) (lf 123709622395033) (lf 974947)) (node (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 1843297) (lf 16846250171))) (node (node (node (lf 148437157003280) (lf 3457315) (lf 148437157003280) (lf 148437157003280)) (lf 1400875) (lf 181426532859980) (lf 9076870067985174806694)) (node (node (lf 30238247673875) (lf 3473749) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 12544200348022960848916) (lf 1080994218402152652)) (node (node (lf 18143888236565) (lf 3473785) (lf 18143888236565) (lf 18143888236565)) (lf 4228341803) (lf 14832853147) (lf 2056371)) (node (node (lf 106113677861009) (lf 139650460008506) (lf 106113677861009) (lf 106113677861009)) (lf 11806208975238511067168) (lf 123709890961617) (lf 9445881521099734106334)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 6778298403) (lf 123159530176596) (lf 6778298403) (lf 6778298403)) (lf 125907840344261) (lf 15504023779)) (node (node (lf 14027071633) (lf 3473719) (lf 14027071633) (lf 14027071633)) (lf 97318390292621) (lf 15906480269) (lf 16712016103)) (node (node (lf 963857191877664914) (lf 3375457) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959840787) (lf 119311441748167) (lf 1144046262788374758)) (node (node (lf 2080595991) (lf 139648178307096) (lf 2080595991) (lf 2080595991)) (lf 368669) (lf 123709890928845) (lf 17114783975))) (node (node (node (lf 40133852209157) (lf 3293449) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (lf 179227241021511) (lf 128108474425541)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 132506252353737) (lf 7449960547)) (node (node (lf 84122774184073) (lf 3506535) (lf 84122774184073) (lf 84122774184073)) (lf 93696104730989123407855654) (lf 136904298930391) (lf 141303419363565)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 140202833862875) (lf 1153058410315186392))) (node (node (node (lf 95118293082253) (lf 3424537) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637129) (lf 2080894) (lf 11879637129) (lf 11879637129)) (lf 114912455598217) (lf 108203214755541699262988326)) (node (node (lf 5704425477) (lf 3244363) (lf 5704425477) (lf 5704425477)) (lf 62126769446959) (lf 14698586323) (lf 62129722466349)) (node (node (lf 87421711769747) (lf 3539313) (lf 87421711769747) (lf 87421711769747)) (lf 9076653868811560468630) (lf 8265118743802991411352) (lf 1007699)) (node (node (lf 88521357631641) (lf 136351656640566) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 53332555735073) (lf 69827243663423))) (node (node (node (lf 11678236816) (lf 3227943) (lf 11678236816) (lf 11678236816)) (lf 102815948431523) (lf 15705260236) (lf 57731273498697)) (node (node (lf 47832447000599) (lf 3408215) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 121510599237829) (lf 62129856929895)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 14698569883) (lf 1126035161941164210)) (node (node (lf 8264866511433774596240) (lf 123158187999296) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140750441922736) (lf 141302345441489) (lf 9445881518900173848766)))) (node (node (node (node (lf 9463472261) (lf 3260675) (lf 9463472261) (lf 9463472261)) (node (lf 6778298373) (lf 136353669906516) (lf 6778298373) (lf 6778298373)) (lf 125907571875973) (lf 15504007331)) (node (node (lf 1543675923) (lf 3195197) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 62127843418185) (lf 16175145189)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 122609976533143) (lf 1974385)) (node (node (lf 6375858207) (lf 109961632350236) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 1008927827197329612) (lf 16577781943))) (node (node (node (lf 84122371432581) (lf 3244303) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419427) (lf 136354743648356) (lf 11745419427) (lf 11745419427)) (lf 15436677319) (lf 1062977070778040516)) (node (node (lf 46730922074131) (lf 3211591) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 1080987069898653896) (lf 16846266603)) (node (node (lf 119307280507017) (lf 3309933) (lf 119307280507017) (lf 119307280507017)) (lf 105015642841255) (lf 136903762043033) (lf 141303419347177)) (node (node (lf 35736342749209) (lf 131952938975276) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 140202833862815) (lf 140754200363224))) (node (node (node (lf 112710479093893) (lf 3195163) (lf 112710479093893) (lf 112710479093893)) (lf 15637815461) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 86321931657349) (lf 3178833) (lf 86321931657349) (lf 86321931657349)) (lf 11215908654132681342992) (lf 14698569875) (lf 13429720636300764741676)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 6376104027) (lf 679987)) (node (node (lf 123705863954585) (lf 109963645616186) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751483038) (lf 1585320401457250336) (lf 14093884496544902529086))) (node (node (node (lf 5435957257) (lf 3244337) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 7315529805) (lf 66528037642341)) (node (node (lf 10256777031044749778962) (lf 3539287) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16174686353) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 121506572230805) (lf 3408255) (lf 121506572230805) (lf 121506572230805)) (lf 1126004372998078634) (lf 53332555817045) (lf 8121147479)) (node (node (lf 6644097059) (lf 136352327729216) (lf 6644097059) (lf 6644097059)) (lf 140750441808032) (lf 9445746397716005191888) (lf 141304358969537))))) (node (node (node (node (node (lf 141839281831940) (lf 141303956250817) (lf 141839281831940) (lf 141839281831940)) (node (lf 15235063971) (lf 123158724870216) (lf 15235063971) (lf 15235063971)) (lf 46734143692805) (lf 9445746396616225063072)) (node (node (lf 9731940489) (lf 3424565) (lf 9731940489) (lf 9731940489)) (lf 3020251173) (lf 14832771277) (lf 136904835916005)) (node (node (lf 100615985504407) (lf 3277149) (lf 100615985504407) (lf 100615985504407)) (lf 483379) (lf 47834326425623) (lf 13503584177088541573166)) (node (node (lf 990878240020267148) (lf 100065759117336) (lf 990878240020267148) (lf 990878240020267148)) (lf 532539) (lf 53332555702301) (lf 7986798679))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 126458199326806) (lf 11611185285) (lf 11611185285)) (lf 1026937276964864197) (lf 55531981545509)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907596) (lf 62127843385361) (lf 16712081641)) (node (node (lf 84626873552489231146975240) (lf 3457381) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1387139474911428628) (lf 9076798002144061472918) (lf 62129722499121)) (node (node (lf 14966595743) (lf 131951865233436) (lf 14966595743) (lf 14966595743)) (lf 69823350956063) (lf 53332690001951) (lf 1693419988264484920))) (node (node (node (lf 10268844169) (lf 3358995) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 1884262) (lf 15503646887) (lf 15503646887)) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 46731190542357) (lf 3408201) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 5839167571) (lf 9224444023324234498218)) (node (node (lf 972861642219094152) (lf 3342703) (lf 972861642219094152) (lf 972861642219094152)) (lf 135802505322647) (lf 119311307448473) (lf 9445818464106941382832)) (node (node (lf 53328528777233) (lf 105565330604086) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117047) (lf 1008928926708973726) (lf 17114816747))) (node (node (node (lf 253969) (lf 3178785) (lf 253969) (lf 253969)) (lf 127554490237064) (lf 8560262142083443753096) (lf 8781695141208057757862)) (node (node (lf 954846693886673028) (lf 3375445) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953460911) (lf 1531274456545771588) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 14967087323) (lf 2023603)) (node (node (lf 106113677893777) (lf 126456320278586) (lf 106113677893777) (lf 106113677893777)) (lf 4362592305) (lf 123710025179297) (lf 141304358887647)))) (node (node (node (node (lf 10872832132) (lf 1157564758318907584) (lf 10872832132) (lf 10872832132)) (node (lf 1351717) (lf 1638472) (lf 1351717) (lf 1351717)) (lf 11953868503918762827780) (lf 6778806307)) (node (node (lf 11879456905) (lf 3359031) (lf 11879456905) (lf 11879456905)) (lf 3020201997) (lf 13758931085) (lf 132506789404873)) (node (node (lf 118209782145171) (lf 3277151) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 12618104419007622332438) (lf 140203907735727)) (node (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (lf 532525) (lf 123709890978005) (lf 16712130791))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 139652339056726) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3473729) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 132506252353741) (lf 1925227)) (node (node (lf 10330428900450345598984) (lf 3408231) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638307581975) (lf 136903762043093) (lf 13577312605488510795824)) (node (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 12913153249393756520478) (lf 141303956300009))) (node (node (node (lf 900803498022609028) (lf 3326231) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879637157) (lf 139654083887216) (lf 11879637157) (lf 11879637157)) (lf 12101532530700077006856) (lf 61029808136231)) (node (node (lf 1946329093) (lf 3539273) (lf 1946329093) (lf 1946329093)) (lf 8781505959783715651750) (lf 5839151123) (lf 59930565189677)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1107989974220161174) (lf 136904298930329) (lf 974931)) (node (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309471) (lf 53332690051153) (lf 16846119099))) (node (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 1794253) (lf 1908841)) (node (node (lf 47830433718291) (lf 3490133) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 1531274456545656852) (lf 1080994218401956012)) (node (node (lf 6241361947) (lf 3506553) (lf 6241361947) (lf 6241361947)) (lf 8254873627) (lf 14967070931) (lf 1859795)) (node (node (lf 123705863905425) (lf 109964048269376) (lf 123705863905425) (lf 123705863905425)) (lf 141300197744817) (lf 141302345474265) (lf 9445881521099734106302)))) (node (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 3020201989) (lf 125358553464916) (lf 3020201989) (lf 3020201989)) (lf 112713432342661) (lf 15772459235)) (node (node (lf 14027202705) (lf 3506487) (lf 14027202705) (lf 14027202705)) (lf 130304007577771) (lf 8707854109071898083468) (lf 15638257865)) (node (node (lf 963870386419859607) (lf 3408225) (lf 963870386419859607) (lf 963870386419859607)) (lf 12550856883) (lf 122610110881991) (lf 1080995317913796782)) (node (node (lf 6375596059) (lf 94568469331996) (lf 6375596059) (lf 6375596059)) (lf 1423172670513840156) (lf 123709890928797) (lf 17114783959))) (node (node (node (lf 40133852274697) (lf 3326217) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 1835104) (lf 56628540203047) (lf 56628540203047)) (lf 179227241136199) (lf 130307497681093)) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 123709085524113) (lf 109412288176133265261609002)) (node (node (lf 119307280507029) (lf 3539303) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407855638) (lf 123709622509721) (lf 132507192107217)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 123710025195679) (lf 140754200477928))) (node (node (node (lf 112710479126669) (lf 3473689) (lf 112710479126669) (lf 112710479126669)) (lf 15637815463) (lf 128107668906181) (lf 108203214782563847118569510)) (node (node (lf 86321931657363) (lf 3260747) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 14295916691) (lf 59930162339885)) (node (node (lf 102815008792731) (lf 3359091) (lf 102815008792731) (lf 102815008792731)) (lf 4362543159) (lf 9150593986187843141784) (lf 1007667)) (node (node (lf 106113677910173) (lf 1490998) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 1585320401457348688) (lf 69827243532351))) (node (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (lf 129204227498147) (lf 1679437) (lf 66528037642343)) (node (node (lf 47832446984211) (lf 3424599) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833297) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 88521223397525) (lf 3416479) (lf 88521223397525) (lf 88521223397525)) (lf 138001528610971) (lf 16846119067) (lf 2023543)) (node (node (lf 1335331) (lf 125357211287616) (lf 1335331) (lf 1335331)) (lf 140750441922720) (lf 123709622460577) (lf 9408965512754617893054)))) (node (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 1736788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 1812111379) (lf 3244349) (lf 1812111379) (lf 1812111379)) (lf 130303739076749) (lf 62128917192781) (lf 136904835899593)) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (lf 12550824083) (lf 9076798002144061571270) (lf 62129856946257)) (node (node (lf 86441664369572614550798358) (lf 116558702215196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 1826911) (lf 16577650871))) (node (node (node (lf 9731907717) (lf 3260687) (lf 9731907717) (lf 9731907717)) (node (lf 12282290339) (lf 1867876) (lf 12282290339) (lf 12282290339)) (lf 15436792007) (lf 1062977070778040484)) (node (node (lf 1946329107) (lf 3227975) (lf 1946329107) (lf 1946329107)) (lf 12819243183) (lf 1008921229187940496) (lf 15906726059)) (node (node (lf 119307817394313) (lf 3211631) (lf 119307817394313) (lf 119307817394313)) (lf 105015642841239) (lf 123709622493385) (lf 141303419314385)) (node (node (lf 53328528793625) (lf 136350985551916) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 140202699612375) (lf 2056315))) (node (node (node (lf 112711552966797) (lf 3244315) (lf 112711552966797) (lf 112711552966797)) (lf 15637717129) (lf 7969930299079227113608) (lf 131407143526599)) (node (node (lf 117108525703317) (lf 3342673) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914795126800) (lf 1744981) (lf 132507057873125)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 6241869907) (lf 13651140118577370775602)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588483047582) (lf 1585320401323032608) (lf 14093884496544902398014))) (node (node (node (lf 3288604689) (lf 3309873) (lf 3288604689) (lf 3288604689)) (lf 1053937981860438178) (lf 6241755205) (lf 62129454227529)) (node (node (lf 10256777044239291965458) (lf 3359067) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607889) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 720662262378037388) (lf 3441023) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998078618) (lf 53332555816989) (lf 8121147447)) (node (node (lf 87650737709102135901454371) (lf 1572928) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1613893) (lf 8302034753247350751392) (lf 141304358904033))))) (node (node (node (node (node (lf 1204357) (lf 141303956119745) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 125357748158536) (lf 11476983971) (lf 11476983971)) (lf 55530236715013) (lf 1859683)) (node (node (lf 10805715085) (lf 3473717) (lf 10805715085) (lf 10805715085)) (lf 7315234859) (lf 15906513101) (lf 128108608659657)) (node (node (lf 118208171548823) (lf 3162463) (lf 118208171548823) (lf 118208171548823)) (lf 417827) (lf 52232641372183) (lf 132507192090855)) (node (node (lf 990879889489035404) (lf 105563317338136) (lf 990879889489035404) (lf 990879889489035404)) (lf 483373) (lf 51132995575837) (lf 7986798647))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 131955757547606) (lf 15369347237) (lf 15369347237)) (lf 954875284611965060) (lf 57731139018789)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (lf 1062944631225090188) (lf 62128917192721) (lf 16175145161)) (node (node (lf 10330320810210796666888) (lf 3506533) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 9076798001593970114710) (lf 62129454063665)) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (lf 34638576148527) (lf 69825498701855) (lf 206716307161144))) (node (node (node (lf 110511187435657) (lf 3211543) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (lf 12101532530700077023300) (lf 1892455)) (node (node (lf 1677893637) (lf 3424585) (lf 1677893637) (lf 1677893637)) (lf 12819226791) (lf 6107603027) (lf 1941613)) (node (node (lf 972865490711134344) (lf 3375473) (lf 972865490711134344) (lf 972865490711134344)) (lf 135801968320663) (lf 136903762026649) (lf 9445818463007429755056)) (node (node (lf 35736342700049) (lf 109963377180726) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117039) (lf 1144037465621479582) (lf 17114816731))) (node (node (node (lf 385041) (lf 3359011) (lf 385041) (lf 385041)) (lf 127555161342088) (lf 745549) (lf 9076843046387410583718)) (node (node (lf 954848892909928580) (lf 3391829) (lf 954848892909928580) (lf 954848892909928580)) (lf 16174686383) (lf 1531274456545771540) (lf 132507057627309)) (node (node (lf 981886983952621714) (lf 3424633) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524816023577) (lf 14832853203) (lf 2056419)) (node (node (lf 123705863938193) (lf 131953878499386) (lf 123705863938193) (lf 123705863938193)) (lf 4362592289) (lf 141302345490641) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 1157561459784024256) (lf 1089541) (lf 1089541)) (node (lf 3020202019) (lf 139651399532616) (lf 3020202019) (lf 3020202019)) (lf 11953940561512800755716) (lf 7181492323)) (node (node (lf 14026940553) (lf 3408183) (lf 14026940553) (lf 14026940553)) (lf 7315234853) (lf 15906611405) (lf 16175145191)) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 12618104422856248573974) (lf 140203773485287)) (node (node (lf 4228128799) (lf 136349643374616) (lf 4228128799) (lf 4228128799)) (lf 532509) (lf 123709890977949) (lf 16712130775))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 56630687899719) (lf 13134550210374361710628)) (node (node (lf 12013723795) (lf 3506497) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 123709085556881) (lf 7449976939)) (node (node (lf 10330428900450345582600) (lf 3424615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 65425170161703) (lf 119311441764505) (lf 13577312605488242360368)) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 12913288357382577635358) (lf 141303956299993))) (node (node (node (lf 86321394720901) (lf 3375385) (lf 86321394720901) (lf 86321394720901)) (node (lf 11208532105) (lf 2031736) (lf 11208532105) (lf 11208532105)) (lf 119310502125705) (lf 108203214782563847118798918)) (node (node (lf 46731190509573) (lf 3162443) (lf 46731190509573) (lf 46731190509573)) (lf 1450033) (lf 12470404365078758055954) (lf 62129722662989)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107986125593821334) (lf 136903761928345) (lf 974899)) (node (node (lf 87045020344130017658339344) (lf 125356540198966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 53332690051105) (lf 2089087))) (node (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 1925325) (lf 62129454243941)) (node (node (lf 30238650343447) (lf 3539285) (lf 30238650343447) (lf 30238650343447)) (lf 16174686381) (lf 119311307530437) (lf 1067481769849749676)) (node (node (lf 2214830101) (lf 3539321) (lf 2214830101) (lf 2214830101)) (lf 94905178124557991190806554) (lf 16846151899) (lf 1859763)) (node (node (lf 123708011454617) (lf 116561118134336) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744801) (lf 141302345474257) (lf 9445881521099733975230)))) (node (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 6778363941) (lf 126458065109076) (lf 6778363941) (lf 6778363941)) (lf 125908377215173) (lf 15369789603)) (node (node (lf 7674638256168252833928) (lf 3522871) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95119232770189) (lf 1712209) (lf 136905372803301)) (node (node (lf 963870386419851410) (lf 3440993) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388643) (lf 122610110881943) (lf 1144046262788374702)) (node (node (lf 4228112407) (lf 102265050841116) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 123709890863261) (lf 17114783927))) (node (node (node (lf 1188963496839159812) (lf 3162383) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1324087980348203042) (lf 126459138850916) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 127008023060679) (lf 130307766132933)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 132505178546321) (lf 16040960235)) (node (node (lf 88520954929289) (lf 3359083) (lf 88520954929289) (lf 88520954929289)) (lf 93696104703966975552176150) (lf 136903762043081) (lf 141303419363561)) (node (node (lf 18144022470681) (lf 123156845821996) (lf 18144022470681) (lf 18144022470681)) (lf 96114251527134608856825886) (lf 140202833862871) (lf 140754200477912))) (node (node (node (lf 112711552868493) (lf 3490073) (lf 112711552868493) (lf 112711552868493)) (lf 15637733513) (lf 119310502109321) (lf 108203214782563297027211302)) (node (node (lf 117108257235091) (lf 3293515) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672337) (lf 14698602707) (lf 110016382146554406048989228)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 3825655833) (lf 9150593986187708924056) (lf 811091)) (node (node (lf 123705863954589) (lf 139650191573046) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 12986944728738600452128) (lf 69826438225983))) (node (node (node (lf 2214731785) (lf 3326247) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 5436448837) (lf 62129454243913)) (node (node (lf 47832447049751) (lf 3473751) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 88521223397517) (lf 3359103) (lf 88521223397517) (lf 88521223397517)) (lf 102816351084699) (lf 9224371956933029675162) (lf 8523817079)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (lf 1153027620231053472) (lf 141302345441441) (lf 141304358969585)))) (node (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 139652204838996) (lf 11611185315) (lf 11611185315)) (lf 117111747289221) (lf 1053968771944571042)) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (lf 792728653582860428) (lf 53331750395921) (lf 16712016101)) (node (node (lf 18143619768329) (lf 3375461) (lf 18143619768329) (lf 18143619768329)) (lf 417829) (lf 8191327264458147414166) (lf 62129856913489)) (node (node (lf 10805829787) (lf 117658213859356) (lf 10805829787) (lf 10805829787)) (lf 35738356211743) (lf 53332690034775) (lf 9372063017957162926262))) (node (node (node (lf 10268778629) (lf 3293455) (lf 10268778629) (lf 10268778629)) (node (lf 15503515811) (lf 139653278580836) (lf 15503515811) (lf 15503515811)) (lf 1646665) (lf 8707908163813707907236)) (node (node (lf 46731190509587) (lf 3293511) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 1080978823225868432) (lf 16846282987)) (node (node (lf 720660063086346376) (lf 3244399) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 53330676293663) (lf 1409068) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 122610245099679) (lf 8523833451))) (node (node (node (lf 918820095555379332) (lf 3277083) (lf 918820095555379332) (lf 918820095555379332)) (lf 96768164659336) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 117108257235077) (lf 3227987) (lf 117108257235077) (lf 117108257235077)) (lf 11879702701) (lf 51132995625029) (lf 132507057873069)) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 6376087635) (lf 2056439)) (node (node (lf 88521223381137) (lf 117660227125306) (lf 88521223381137) (lf 88521223381137)) (lf 9371806279240076607646) (lf 123710025212113) (lf 14093884496544365527102))) (node (node (node (lf 5436088337) (lf 3326257) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 7315497029) (lf 66527500738633)) (node (node (lf 87421443301523) (lf 3178845) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 990909030104334484) (lf 69826438324271)) (node (node (lf 8117288054694580748428) (lf 3473791) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1126004372998013082) (lf 51133398294557) (lf 8523800679)) (node (node (lf 11208532131) (lf 139650862661696) (lf 11208532131) (lf 11208532131)) (lf 46734412161093) (lf 9445746397716005191840) (lf 141304358904001))))))
set_option maxRecDepth 524288 in
private def p2447149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee261dc0d1187530fe2018b19963218ba61ec403164530ee2c18c39880613b261bc53b0f6d30d6113863c98671a743d94c3181d20d32617c7670d4218f2616c0cb09d130ae3bc8c298cf21ea2613c1090699309609b825e984708f41a548d5883a190a40ec46b103a2352610c05d0551307e0d38166983b1eac094896d10af246c42b4c1b883619025fac6130d122fd260ccbfb0452099431e8641091600842134aa983b62aa260bc109069d30563098799086e1a1c3334bcf8f1a1a445e74c138efa0d643d44c118d120982607c37b06f21f340d38164981b1a5c40287b491e325e44784c0b862a0ee41be4c09814e15ac0b24c0783d60bdc1fc48a3907a25044514c058d3e300e114826498030694048807297ff107427c4bfd8c26105c343864097f708a4211864097f31ddc3d34bf7820a01ca5fac2210c792fce35f877285cf0b9c0394bf18dba2fbe30a863a97db037c27e4beb8c3608fc3334be9808210642304be78ece1fb25f2c3c50fd92f8e353874697c3104427c4bdf85fa0ba40394bdd8eee1e92467c091057e01ca409c813119e11aa5edc6f70b461f7a5ecc6090c592f5e4b9881497ab129c3984bd3887a1a5421c4bd18d6e1c5c16582c506f52f3e21b8b5d0eda199a5e6c07900ee0faa5e5c6af0d6618aa5e4c1ab0ae2171a5e3c4c50a152f16224807b088d1f863ad84e88fbf1f843a487de97871d3c3aa87dc97831eac3d3867f0eee28fa5dfc75f0f712ef616482bf04cd23a64b488e897430bac5d04bbb8f060eac19a4b9d8a962e725dccbab00e62ede0aa83cd06f92eae1378baa976b0b1c1334bb3882e18ea5d8c6f70e512ebe21b852695f7055c57d4bad91a211aa5d5c3cb06f52ea641288e709d12e9e3cb834c974b0f441e98072974716dc3ca87ee9743087c12f4b9f84e60e025cec1e302812e6e3e48a5297330c540aa83cd16ad2d1e1dd8b46972f168c3ee4b6986fa0e040d18b68972b0b7c0394b9384f20dea5c8c3cf06992e3e12083cb06912e363548b6a9717087c5c4c39313792e1e3b684fa970b1dec3d34b838efa1e9a5c0c38d070a26b25bfc3c7079201ca5bec26703fe09a25bdc3b906992de63548b7296ef09040394b75955a13a25b9c7910f712dc6173826696df0e344df4b6d85de089c1344b6b8a9e1eea5b4c2c300e52d9e110826496cb184c31d4b638c2619025b0c2ef04d1209e41389670f452d7e122826496bb10dc3cc8522960b2c145a54b5b8f1a1e3c21e4b598ec218f25abc34d16ab1d7c1be4b53882e19025a8c23d062e0d3a5a7c77d06060d6454aca9506492d36181835906492d2e30486710c5d2d261e287970fd9124e14f82a10926017a5a3c3bd00e52496492894f11d52d161208b37966e0f045a1c76506a12d0611e831706912cfe30487790c5e2cf6490882512ca1e8a59dc2bd1673068c0394b3787820d2259ac2e50482099a537ca6f12412cce172807296632524597c97512412c5658a8b0a965b0e2c4f44b2b89a613ea594c46308c2120c2154b278bba209c48b4b258eda185c57e84fc964713142744b05924220944b28b0496431e542904b1f8cf61e9258ec4370ccd2c6e423885b92e6216a58cc75709d12c5e2ee8acd959a239a58acb070f512c4e58982eb05de27e2589c9af05f226ea54fca9f12412c4634e87b8961f089c3508262961b151406b81449617160c2764b0989d22c1e53b8964960b19c43d24b038966118a580c54f0a8a286a57fc6750f492bf606b800c95f7135405a492392d2248a57cc78f0f712bde17c874095eb153c29c8a2895e70be43a24af18f221eda577c69f0f752bb634f87b495d71f64574c97712252b9e3c7852d0f6d2b961d587dc95c704a4570c88d12f2213a56fc6f90de62b76035846b107225cc4684adb86960d3c0d6811295b3134456bc3fd09f92b563b684ef0c812b4e2ca84fa95a31e3434287b49233246c48c4acf8a8e1ee2566c97512292b2e2688522959325dc4a3492f92d224ba44bc82b112d2b1e34f863c92ef25e44bb4ac592d2259a561c6130d12198a560c92b12c52afe0d380ad02212af62d185d8957713442904ab992fa22464b48890956f142c55ac97d11eb25a447a4ab38dca0bd415480890e8d222e415888a9563134428e4aaf92ea2142556c82911112aae06b84d509f52aa60f6807292ab25543ae4aa7806204b2552c06b007220dc4b8882e954705541be4aa180a60aa2420c8c1104701ac4118840953f209454ec9650f492a6e103824a95330bcc1fb4a9783ba07c40394a9591161ea4415896e95270ff42744a7994f2139a476c2fb008a099a414c82911d92a462a387b6951f2a1c4b14a8d845e08341304a8b89b61dca544c91f125725e44954a8792f22232542c69b05f609a4047874695071a943da4a81800a01ac40a89731071206600288179032205a53fc94f124929f63c587b4916320ac4584a7b81d20cd253cc8a914ef25d44734a75800a11ac40b896111a529ce0f583fa910b209c4424a7189720bec3a24821800a208c4104a6f92ea2592536c96514d725d44414a6985de1d02533c06b05ba299641b897110f1298e0f381d700e52986347824504cd297e11a86f90ca1297607b85a5073e296e285875b0669296624e85850bb9295e2be859f0bb1295620b84f89483290451b86751471290633d86711481) (ReplayFast.packedGroup 6 0x25d628f85210f3210ea4b9c6150ee5240618e890092e30c1c184881892d3123c24584fe92c31f34483837c92bf1f241bd495d807a025a170c2e105e225324adc76516a925662d085a311b22074421882112af18344aa494f863a135407f815d016925365a3807302aa0de24a0c31b070124de3b484fc92631dc427f491b86060cd2487c3030665199633287610cd1241e0b0800c92030c6c00648fd84ee11ca452c7891a811cce165873291432294450487f914a21fa43bc8a510ed21864528860909b22944264835914a20d2235c90f08d501ae487806a800b243c00248b9921e22e2419c90f106522fe48788be9037250440d44cf92c2133a439c96110e521b64b0886c9093258442448bd92c222f247cc973175920564b9881491c725cc48048b792e622da44dc973113520de4b8883690df25c443748b392e2241a0cec8b30339219e4b48866918f25a4463486392ea218a41dc9751075238648d88f89197246c465483f929e20fa46fc94f1299235e4a789309193253c46446b592f21ad22b1c9790ac507f64bc81fc814725e4051475d92b61d72435c95d0eb921a64af875c90cf25643ae486392ae1d7235ac9370d69158e47e8562899f237c267484591c6133a421c8e1099d11ae46b846a83fb219c0fe483f90d607f241dc86903f90676431819c8147211405140839086020a035c83f00d520de41b806a903f20ec0354005903e001240dc81b00091cce3f386b70e661c5a5dcc315177129763c48a5c964f1a045934b57862a2d5a666c77915fd297e3c38a5e998b1a9c662463f8d1218fa5e7c537179d2fa62a28be897b319c45ec4bab862a2eaa5c7c315171d2eee1858bba96db1a6c5b648a3879e228a63fc80318fd2a6e1608a9a98130b14666417b82f630226a5c3c50ffe0fe26a4c6f71a8f18243284d45878a20041fc4d438f3210dc3304d41898a03cc2854c83886e320a41ec83d00d52f5e0028bd7108d228e3cb87c90fe90ed645183b49a7f184c31e4d3d84860b3240ac815000934ee01e825e9a7301145d0427584ea0a8269bc59d0fe934d64b58a7f0c6122664bc88989677024459d4b9585da2e52699c10d069925564bc895485c70bd417180729a6303a411783369a5f09cc1bd4d2d8f960dea49ec3fd09c921761768072902f053c002881710b92346235870311a225cc49e4d2b8a421db43314d2992ee258a693c373053d349601f81469a4701143f981490922008c0314d218f3a043c1a64d1f8ed61fba68ec76b0695346e18a8c9f8f9609dc1bd48838196220c4ba89650f4e1d3c3a68c9f064933c63bc8cf09a331b943224d178cfe1ea268ac045027d344e34087a29a2316ac2d48adc9a1f1384272486590ca01aa0e7c06b039e219641b897110c934363cc8ac28b731b9411386448a4b041c2dc851f8a3e1d8c2924be78f3210dc29243b7876e228e451806a907b250441e437f8e122f9c655437986fe1dac1bc4d0b8ef61df44e549eb93c227ac2d189de9a13014c0be4d0786b20d944c24d05844a09a2681c049012d34062628cad0f4d13863ab84e10c5d32fe1178cbe96c7089c5b1463f844e184c31f4cff898a139a67ec34d069604145bb4ca9995202d267dc241069533e63a2874719ef123c35b847299eb00a40734cf38ace159428e4cf18cea1e8a677c489090a116a676c04b029133ae1e183c100e533a617b8b3299cf1e5c3f887ef0ed61afc1a582450e2933961ea83d700e5338e084814699c323c44b147f3808a025a3f8c7f30ebe1fc266fc0d118a5337634d8cdb8dba336630a863c99af0bdc0394cd5898a1432669c02104bd300e0218c0299a303a42904ccf81d216742904ccd8d8209f2665c2290c79332610f8273053d331e139820a998b0bec024826699870d041334cc180a6077c0c3481192e220440024cbf872e0cca65ec2ad066532ee156872a99730d644e24cb78ef632d633d87a29967012c1334cb181d21432657c0eb025532b658384e499571e4c3848660995306040be85670922166a653c5230a4a135c2e34ca5948e1e1c4eb4ca3945a1e244eb4ca185d60fca64fcaad09cd236646c846a993b0c0c19b4c9b8a861ee264cc54318d9325e3b184f8992b128c2254b39869e0d341638b3899271484227852699231f2c6054b2789421eac4b3cb2712cd323e1b280cb025d3236018820d04bd322e3af834a9913131420184e9190f24943154c858a9e1aa4641c04b08c13206307861114e931fe35185490f7531f63a984e698f703bc0758a8098f30c0c1924c77845e0d3a626c4031899239e250844c9107220c4738c75864a1d6c2734c738b3a149a638c5330f6d31be29b8c6d8d521ee2635c805150531a607987890669319e34f864098cb10bc3294c63847a2b6a532c2f105c201ca16dc2db14ca01aa630c1c30bb9214e429896918bf245c4904c5d92d2214a42cc6930f6520ae4158858907320e40354c5b885e3166304864e82cf06ac0b3488d8d221eca416c88d105a315e4b187a698ab09141a54c538ef613143d48b0709cd31461cb83f4924312842ee4825924220944b287a90e961d34317892509d1313e086834e91a7234c235492191ce248458c4b17962e30e2557caaf11cd3136304862a989704242914c498a9e1ee2623c5cf02513116201867d0c61310e0e58128983f02b460f4c418a76)) (q (ReplayFast.packedGroup 6 0x36443ef8ec78f7e3622762c4a10c121b3c2008bb1166218aa761c7c115b93b06074851e9d7f25ec4c0897f165e232c46f862f089a1cbc1068ebd80620b3c12f4ebb8eae193a75cc7c10fb13ade20c8bec9af7129c6bd4eb5859e1cba759c92b0c9d3ac634b863b09061d1c39f82bf0e313abe2858753172d3ab6216850e96371e3458d4eab805a109a754c6a90f693a9e3c68ea58d261ed2751c64f126624bc470897d0a122cce3a98e44962f128406281c30b062c5a1d4cea1075233ac0ea8b3307e53a860f28e9f85ee0fea6c1c78f1b052b8619b8ae102553a762c184c509ce142474dca7711e53a663158e97924a139274ac50b1b6e04a2749ca5f18f53a460e181289d1f12243224e8d91c224ca42cc78d10b13a2e30986669d1303a42ce89749d0f1dc427d4e858a8a13f2456c8df11593a0e3c7852d15613a063fc8c709cff205445d8430840f0b041034e7d818e39b4097885114d629dc1928019185939ee10d83249cdb00440098e6c9cf339dc0068d2f863634ba73bc31d02ae0df217dcc691c7a2292103c20704f90b9e17d82e69ce3200c3d9868b0d4610ea6eec66d018a37743528a4b0d521a4c34f8a0d148a28f47388c8918e228aa73ac7c313d139ce18183a10669322620186090f0a10bc6448b2311ca23ac49588c90c9e1c7638e84469ce337744038e6f871e27f25bdc31516f539b65ba83249cd703cc0944e698862399e45e88d29ccb215c48c8129199e1762731c69f147937760628a350386160c35286a90d3e292c5068ddd147939860d081109cbf165406e84fa9127235c4494e5d89f2396e27d8e59805610a272bc0af022d24de49b84891abd39563aa87da9ca733ac1a5834d04922fda728c27b0415393e18b8e4d86320032186c30d061e2052725c4170c821db427e4e498fb22b243944e4798ba245a722c7810b461f62721c2f307f539063c785330f6538fe315875709c938f647088949ad336b46b4864095d72bac2ea4e3b8196139a6ebc78f1bad38e608684d916b938de46488ea95bf1cc439584a7093a2b7a55cc3ab061636bc55c8c6894fb1fec53e4e35878a1fec1fa43a999d60fd21d3c3a9074e207a719c4c909d138c669487dc9c5f06340cc85d89c5b0c44306886286270c4c26488629c57182c3154e13861603bc7094e2991a6389e30688189bd723e47038deb15b9388e1858e229c4b0eac3ed4e2387560dba36bc6d7127711ac49d4e218dfe1f6a70fc6f50fb52e9e1e28ba691b701fc39844a991b612a270ec4d70ee5386e01a812e975f1e645d746f38de6193a6efc3fb1bbe0fd270cc6170019385e30b86429c2b01640064e1387520cd26f4cdcf1bd21b3c47c4e118d9e1b2431488d91042132405d84e89c1f23fc2c44e0d8b3a1f72705c0e918ed38263bd8bc69c0f0ecc1d888389c0b07142ee4d9b8e62366c25388389c0737c42738df99bf637e2700c57b0bb137fe23c847709d937f624e85810ba937ee273847d09d137e640e89050b1137de6f88837107a23fc48685ad098a2c8c273847d0b1137d640a88709be737c42d641bb837606640944df1898e156c2734def8b4603f22b1c4c70af616842b14865898a13245eb80fc875f1f0c0cc83ae8323063c0c887dc83a321940e84ded8f86169c1d74d9b8e621cac24e8d9a875b1f0c1d68deb8df61f6a6f4cdcf0c62102447c4c718f1e31c26f3c6f10cc5219e433897c9bcb1b3c4694de387361f726f0c39b1b55377e1e18bde9b3b070c2c184a11b3937762508b169b2715246c94ddb918210d26ecc00901c9375e34e85370f71375637b877f0fb1374e05380e49ba3176c39187de9b9f1b24305862c9b9b131c2bd84e68ba31cbc2e887de9b971bd4364872a875f0ebc3ee4dc995921caa6e3c3fb07ea0f0c5324dc58f221ed26d9cdb30a45370e2d380fc9b830e8c1d2881e9b7f1f0c1cd8b969b7b03a40954dbb8d6e1c526dcc34b069e06b405281129b6f23c44274db596621caa6d9c10f0b8e14726cecd9d0e5d254648c89509b6303142c184e69b5f1f0c5cb4dad8c261a1431e4dab8f8636426d4c6610cce0b2438b4da787fa18ba6d2c7d9156a14226d1c2bf0e293686201862e9b3f15ec2c088d89b3b254448c85dc9b371bd447c4d998c26232446f87310e5e1b1c378863b0cc2365e1fe8d95885a111a5cbc781172d364e34887b89b231dfc37b87da9b1f207c45e84329b1703cc2628881111223c442b88291b15363630486529b17229462384e6986714dc6194bad975a0c926c4c5a10b4e2b72051c4c901d6028a6c3c4c909cd36163688c449afb147c29187e51af9360e29b87b29b0301ac4a187029aff232442a4d7d8eda19826bdc49d15b935e62ce842d0a3d22363c6888c96371a2c3da414f813e053c58d80fa9aef10dc3308d758eda14726b9c59d0fdd35c620284ec9adf2254470850c9083210421a4d6d8d0a184c6b5c6410c7a35a62458426979f03a41178bce9acf1e0c1994d658f261c3c3304d63834e02b408b4d6180a60a7a6afc76909f5357641189109ab70c54139821f047a082c3b0834f069604141e58073008a0bb412f4d5981ae04044a7813f171e355e02280729aab0ee46a9c2eb07e13546211802d0dd60aa26a7c2731a5a11ca6a6c31d193e11ca6a0c3bf077a171a5d6ca6b111d2d563e6857692f31f340b085b10aed) (ReplayFast.packedGroup 6 0xe1c51e8fef844e26fa7f6c6f70efe191c3c886a9062e0c6418a87b918de00344f48ee5145600b40218229044a1f0c22f85a3147a26fc24b866f0da239227f5c6f70efe1e44106834b069a08bc0ff8feb001a08a41128a3d137e3efc368892d165e3f627f5c0e9021a02b451585a3178e23d44be8e450f7a1f0c60589e89fd327f44028a4a9e433c840934fe7886e11827f2cfc113213f8e161827c939b0d5c4e64fe18d5237127e1c8f1178d3aa64c88fc31d513f7e1e3870d0fd93f763c18e0710723f6e2d387dc9fb31824337862c9faf099c5be824a9fab1dfc6a44fd393de201450c4fd186c227e27e7c36113f93f362a487b89f770d5c7dd89d49f930c646758fc89f7708f41208ceb001a01cc18c8fba9f7b0d847de4fcb821600327e4cfbb00e53f1e3a3874505921adc38c4fbd9f7a27127e2c1f307f13f0e3c88fc186ae2752599c5a30dee3efc499892f11c225f4599850a9f7f182433786509f7b0d5c4c34fbb82160d327dcc6a91f6f012c1344fb58d523ece02482688e4735ec39186b49f631e5c3ce8a510b4628a27d7c1a702251ce60638033025d091e18b8247069d08b6010842a811b098404682648037091400d822d0e720d2c18a8f0593d20e244d44bf381a2030c4c447398d261ee45f98ea7048a0b2c32e866708723e8c2a7826504ce2b6c39c8f048cbb3a9c12286930cba3eb47d2873904cd2fce12286930cd2198c21c876f0a9e2b6a116c01b0d261ee4122800700160c641a7834b035a2fcc33486631f46184c1328267045a0af442e4bf3848a3a9c05888050fcf39bc4d440b186320d2c16587e7069e02c47d68bf30e2d006e122801b189f0c64627401b8d261ee47d58ea7048a006c1328267177a1ce41228fad0cce14641a783491e0b0c5c18a83ed001a3c14112806d05fd3eb63b7861906961f9c38b4fab848a1a4c33486630a321dbc1a74fa984521cce110800c80371a4c3dc8ea7048a3e9428c834f06921dbc18b8663001a1ccc3f382cb003e00f400d826119d61ce438b82ff0d820a9a7d3ca3f141e30ec50f4fa5848a1a4c33486670ede186c1a7834b001a06b4165803d00e53e8e22784389dab3b542ea4b438f1a3b7a1a4cb4306913e86497897d126623843c085091d471d4c3ec4da5885e1e042d18ea30ea21d5c6d24f9f8eee0d745fc83a11c61383626187531c1a15da7cec7cd08e53e6e16182c7041538763e387951c393e661e283f29f2f13a43ab862a9f2b18a470884c709d13e0e3a787591f061ea27c9c57d0b421762421c8d310861efc4aa4f91845e097a7c7c4a10ba938a63058e2886a30bdc1728ceb00e604141a84b0d82022c327c6c1090f3a14bc5654f8b82de05cc2ee4f898afa16842ea4e538f36394a7c3c40310493e1640888b508193e0e537862c9f031b444d64f7f820a051a7bec149034205127bdc24504ce05240a281a105cd3de620184e89eef25bc3d34f75842620627b4c1e51ed13dce38386191a853dc638386190cc53dbe1778c209edb0be41f940ff81fe04fa7b5c31906953da60ea8072986b184c3728c349a3f01e403d873097cb1e5c5f283c50f2e0fd41f98d1f119d3d9e0da8c1c9ecb1c243c987eb03621fb27b1c07b00ee176a7b0c6a70e893d7e54f8bd89ebb012422f4f5b8a5a1ee27acc4d10a5a13ea7abc78b0ff21eca7aac78f0f69300617b82e505f21e2c3fd8b7f07ea30043f787f10f8a3a9c38a4f538f1e099c130801f18de01327a8c01f00993d3e40381e907f53d36037804c9e97201c3dd4f49885e143a7a3c1af02213d1617986e50c7618f43a3822b0906109a7a1c3fd006211827a0c0e9085a148a79fc78701e610bc79f850d0eb61d5c19b88930ca53cfe3c388fb11ee225c46b83370eb2194a6bec4371af92ba63ee8ae90bb13cf62b285c69e771e1c0798f39885e3352720c8031c8137266e487da9e6f1e3c6374f358f161fdc5414f338d4a20143dd4f319ac60602797c6f713cd3cb63b184fc9e570e5c0da83f09e531e3434287b895231e2c3fd8a909e4f06bc08b4f258f161fec3db4f2391ae23aa790c0e9069d3c7e3c88a909a3f06840d28d1e9e3b1e445764f1b8d2e1ed278cc79115053c5e4b889549e2b1fbc28b834c9e271a943dd44cb899616a43c086f7085e3692788c6fb0dea2b72787c01d00520992786c021005a0992785c03104cd3c2634f822704c13c1e2508677176119a634986689e0b1f9c16583da9e0708bc32a4e379c6e1132780c7910a9a3b7a77fc09b01f13bf633b842f08953bee0848c4b0a3e1dc43f4834c9df319bc3bf86f718b135263378d4898b71e0437b8c5a9def1a7c3dc4ef586ba1e9268fcd1f06993bce12b81469de33a342874ae395c6246a777c5230a3a06bc05281109ddb225c48e4eeb891210aa774cd910ea2193a773c7231af61efc3ed4d9b9156245c4a5897d07d61f7c5cb81bf039a1bec37a87c115ba366c6bd84810ba93abe44a889111c225f47574ca78a3e148c653877103623482566cacd0bb12ade1a5834f072e03a455b87de9dcb10f429b843a9dc736b4755863a9dc3085c6224edf8d261ee276ec4a10bb53b6e1f588ad0e593b6628c86669daf16041ff8dfd1dab2b342724c77860231da761c7bf1d853b4e26285089da32f0c1994ecf87460b4c1f54ecd917a37963648de49d97134427c4ec98dee))) (q (q (ReplayFast.packedGroup 6 0x19dc37b833f06c2128421f8fc10f221a7c8188f5b189e3e544f780cb1f4a0b3c3978f21072e308c1a5800d0ede30627d2c2611ffa1cca790c6770dee1dfc3c8894712a625244958977105629dc3ed87df1b561d443a989e90c9e139c27483150882173c7904933a0420cfc7e08791126640c46278f951f8240844998f1d0b961c6c3e7880c9f2b3c7434f87911f4a3e543b7800d0696401e1f68ffc9f2b10fc7ca4fbb925e25f46d54933926628f27cac69f1832003219fc361067e27f2549c6070eae2a4c320433f9f823e543e785cb204210fc8188e59143a091421d833e9f2b28f40918fc1204208bc499c67d094210fc2e587cf0efe1bdc8198fbf125a24cc4958a77165e232c4a38bb11632396450e4b198cfa032c201844d163200cc75ac2131f290cfe08c8fc1204210fc34f8c9120621e4409186f70efe40b475a822f067e1d443a987c30ca227a4496900b14ee36c44d4433f9f82408421f903102321a7c6488eb5047a08bc3c881230dee1dfc81684a10b961f3c19f8fbb001a01b418c900d09b216742e387d90ade25fc3b988d70c0e194219fc229203a409c3b78771067e18f429386c70b3a392275ac7910d3e3c746278fa5001a3ad46024fa5984608841f682609d6b306401e8d698ede409a648cb3504820b94815801f04c1048e5229031205a0d84810843f1f821e4438d87cf0c8e1a4c1228ea71f5635a43dc80b10246199c7d28bbd1f59048e37887910a320d3c1a48317062a0b2c0068123192200f467541239eb6140c2508119200e27bc1ed812300da252c75a8f52a063408421f8fc10e36046481a8439206140d681a9020a06f1b4480f8b31176140d652290339b4a28aa818c7910d260914753902f8cce19943b780b115b540b6810867d205a28f2771c6130cc236a423786b71dc540b681086770cda10fc7e087910e3635a481682450c2610e4333502da04219dc522502b80de013459a4d699ad240a61228a44a04f33ac69080729ad335a45225025811a01341324d699eb61e443098fab1e3a30640588fa91ad1408e18a824107960d2a810c119139a283280fc2170da23f6280ec2f7007a09a272cc7911eb61344296869f0d2610ec7418db308da15947ac8e5909f140261ab836513a53afe304897f1d7e235c804501b87e60fd41728f689b4b19dc37b8da49d9b002400e8f0f005609a432082bb0c26092a091c403094219f446388e9124611342238123086a3e5c6e68ecca03316745754fcf8c3608fc3314d698c2635a27adc78f1eb536363398d8c98c7002c63142c793220b1c7e7500d89b204342934da18ce618246d04fab8f223eac3dc4fd78946176a7e8c15703093196339860918c93f1e251844c9f8b10042038a749ea3168c5cb87530a111cd61a781ad06950b1e35285e5139a201417c87bb1d4e3c6416387350e821d1424384bd00de3f1239ac7350e8e3f1c03782c91ea13f1e38c846f097a3f160478fd68e6b1adc39a87191f8e01bc7a8cbbd1ea20982673c7410e8a121c04984bc858f0be4163826104ce007c026806f14e212e438c86b70e8d0b1e17c8fc70bea12e41fc82c7049600240268b7c8bcb339c4c885e51e6a3f422f2cf35201a1792435c8e110d53e661fd83f3078e3da271bc403094238dc61c4ce799ce3f3c4c84d4591c2249a673d00d0e3617964c885e51f8131c63c3842f01e63bc432745e5878a1e2c3db8c7119ce1ed42f28f991ed240641fc4c71878a01c45a2900f0ed60c643f78517022517963c587b718e217940388b45201e335e18c81128bcb0f1467385e50b76335c6a24f99878a3e64037807105ca3f127ccc3c50f161ed46738f9920330bdc12a8073035e0d2280ac67d080623a449190151f2d405e027817ca02b0c84622500da01a2642809c5990b2211ca808c4fd09f61224214435b93aa0d6c4fe500f84820f541a5500d8ff63f3a7fec261003e099a7f6c6650cce02c4388865c98c70c5c6314ea985da00f46824c23862e308a4e6c9cd14a626441b08ea91fd71fec4fe4f578a923d5a7f0cffd14693ef653b8c2c939b26444e68fc088bf010c20d845e939b26447e78fe1132227347e688051fda20143548fbd1fd609827f6c6a9008609a47f5cfed14953f361758fb5870e26fa648c33b07da099a4e6c9e9062a1e441dc8fe1100a32644e68c911a42287418a879107720d2c1208245149629140398feb05ee3ed2648cfe10f220c541dc834d1f5e0d2c11e824113220de4648827d05d60fc40d08113000e3ef6402879114963eec7f68fb49f5f02b47d74f4b8696099c0248cea939b27343c88fcc939b264435489cd1e963ef27e6cfcd1469402e18a83b9069a0d2c120823d1fea0bac17b8073129a069c648827c9f9b1aa47e65009845e3efa803c36113e940163bf83a30e021f6a801c043200308a41344fff890e13027fec6a91e9715247a54ffb875636ba7fccb310c593fde03d8aa4966727c416a89b4956f13143c285a316661bdc1178ab69feb3da41f84fed86c23fb44fe8ff38ff6294a7f6c3611fda27f2599c6f70f023efc599892f01d225f41a6839717b5113e35487910f720914133844f0cca02c47d24fed8f22326450e86a9100e28d47f68a45048a099c00f804919d63fc6727834a9fdb1aa43bf86f71fda3fac1cb83b919d627a40248dab04ce25fc11788d71f7e) (ReplayFast.packedGroup 6 0x28f411782210d3e023280dc97b12fe2cbc46f901f176228f425082210d3e3c8450640558012002c7ce837500aa060c0be8599090a1fcc0724ff586363fd411d827906f60b343e587129d430c6c38d866d0cde19dc51e8a0d0442190479084130c7a2d1c69686ec9b933a845a3901a9a831bdc4df909906361c6c3958949165e407c51e82210d3e2bb4320863d100e122c3768a3508e234b46a08397168e01d46e450998d8e1b4451e8ac784422b1a6e4c6f70f0e00243958dc9128e25243a8892b12ee2cbc3278a5f17b63b2480f842d145611d451e8e831e6e088434f84270c812e4e14e89bf06360b3c16b8f4f146a42645c98ff4a1330e5c1df8a531762127476450979eb6326c21c50958e6a408c03950938a9214cc21c4a7d8e3629f48469073937e3e8e1c689fc9ea7311433e8923129612843944a7d8f1a186c11f86930cce198c18d8a7d0f7241f47d185130ee61f2c84782bf00de3d4a7d1c61b047e199c331831b08723e8c8398b7d177a080417b894c8673065c094433186721d3c19842a794ee2cbc7cb429d853a0a9c66450918f223a2a845ca8701d239ca153c273053a0a9c18d908b02aa0de41c08b3b1f3a123c0c1508f8f961f2438b4ccf999e1f7215fc2bf0e2d30663c88c1697af030440a45d19156252c2e883ea854f09cc14e821f054d2e7e5eb8efe8953204c254429d80122e7c02e829d1831423611f8cc690bb09cc0048b9f10ba30641bc805d02aa422e5ca8cc8a1130a9414f86c7041a18b246ac2230dd22352841c3a113a9217614e908316760af484481a910b9421684283eaa11309cc0048b9f030625042cc8472a0ff1b8483f5087860631a2842c1cb13210a761398009173e0c6c02e805308e62d1c5d2861d12821f2c0d48bb907ba3e6c165829d0d89420e1398009173e0c6c10f8cc91ac20174239861d12823e6c0d48072a103369452249f993e627e44f689ff1b4a27da83fc6e908e541f629d854f087141ee1d58d66973f056c3e68901173d41e63b684d30c8618f43508426a0ef3e0c1924eb5819639ec75a8324a0eb02ec6c35073847e1a5410582610cc60b94360871692bf0efc4af507187760de27efc76b1fbd41be3a284870e8141b6402905ca0d719fc834c4031f2d419e17c83f0a0cb0be41fb506380b20aa2830c7dd05721f6282fc3fb07ea0bf45bf4c7594ee31d282ec2f907f525063e58940a0b709bc14f50598f9a415e0ad837c9a5b1af469650558e6a0d2c10582c307b5414e37186dd08e541461cb83990fde1f244f44cc78636186c10f8cc6a09f1a94827411189a22ac477781af2022001c0884937926e3e72827c78f0f65413644b89289ce71e0c7394de7845e379a825c6e70dbe11ca824c15b0309411e13b86df0e0e1b127f1c54d1fc541160ad8b54a0871db431d50419ffe1eca6f5c7831bd53b8e3c68ee29d631b8c7584d51883e3542680c77b1a013eae3498faa9ce32d6c73840a38176028a00dc79b0035394630e8e509b37168c6cd4f7b8d1e3dea6a8c0271aa140ee3c2903a9c1b1d347064e378cfa38da7a8c7811ea102c63cd80b095c70d5c5714a5b8f12296a736c0d31cd92eb61ab8bac9d771e1475d4f9584523e526d9c683186935f63c98d7c89971f042654c898cee32226a7c79d1b65306618d8d4e97df2fbc60c4c5b8cde316a77ac77d1de93dbe3738f6e86ff1e4c1bf40a3861e028a13ac6e104e925863e689609cd30bb47344c4d8ce6313222fc6a108bd400e35090029fbf1ffc7ef500f8f2e403a625c79d189519a63c686689ca30c6c72845638f82158a6c9c78d1b2525e626c89788e4715043914fb18f223ec2627c79d189d40363ce900c9ee71a347b94c338f1e30ca6b2c6191ac9253e06b894e9f3b1f2c7ce4275844609d281fc761004e009432146f3898e132441088c111b210c43794aaf955e36c25d6c30301962eb419b486998d2225c434503d814a051a81ad03520713c8e79184e8a07710bc26286090ce6100c317891f124e23c446588290a1a112427480e9006202dc0a250398ec235aa81ac009180b00fc602903184d20aec125502d84ee0e02815c41709f940860798e90a02b10bc5074fff8f16294a7f1c6a510061eea72fc06d008a045c0a34725880e086c31747238ec6397a25fca071b4a288a24ac7250e450a6624184be85230144003802d003e0a4414c837d012e12540bc81649f83168c17d496182c20c74005800708e225847f183809f4b19dc2178ebb91e224ac75d850c9f2b1a8420d845f1ffe19127a5c2450f36049a790c2f71f653b1611383871379048e0918e589a770bdc69d4ebf81963de2745c3b9062a0d2a734c2251a7539661b28a4e9ad30e244d34c8d8f3a3eba58ecceb00920bdc1334b198d2a1e6c12284371632199c17b82e51ad12c66122869516322c72601c5a30b4239a25f7c6a118052c663b78761048a1a547a549338692231e12683f08b9f1a8431d433f882e1a845f741278d123a2a091c123067e408421f8fc10b961f3c4998f212066396450e8da50cee1bdc3bf84a1064e032c58c8a3d1d8a100c4638c391d7e13a45d8872f0ea6132436482ad0fb2367c6c485a70b9e213401a80fd089a35fc0934b198cee1bdc25088eb119229fc46f872f059e28f43048403089a323431748c79292252c53b8b2f118e2c6480a4f21a042)) (q (ReplayFast.packedGroup 6 0x19fc5044d739e2a1de45228a351fd63c5486c90f703961df41c289d509a20a5428c877521fe292c3ba8a070f5625b448c880f13d228345cd83cf1ae544061e7831506a5281e340867b140d43fe309865aa1ef072c1c784d10a5643f421b869521ee359405b901309f543f63bc8a44a1ef1dd4268852b086e1a545ae851d1aca03a42ce85bd0252317448b85db092e43a622d90dd882211ca86ccf1521ab1dec51550b380e6170c2904fe79d4a190278ac295149d3a9620e847296931ffc3848b489cfb0e4c4d34e35883a1ba43224c87816e04aa5c8c59921b1291e18a8b90923b1064280465b870a27544f48b9b062a1dca2f2c815121216ba14ac65b0bca0a5428c8a5321de1dd44fe90f10e9f0f1471a83f301222f943b5834b0576409a2f2c74f0eea0a543db87b50f42146452990c50a0643bc2f290e68e9f1dd414a87b70b961ed435481190e9e154c7f5865b07c20e1487489e921e20c541e78f148e9f1dd414a865b0f6e14b4877465b8eea0a5475245e587c20e1487489e9062a0f3c1a5865b0fd9113e87b8a46852b146408c874d0e9e43d448e8a1d0196113c7f585e51e6a1fec52589fd21ce43c44ea81cb0a063cdc3238e7d071a28344df84a1070a1f9c4f48295147a3afc201867d11de23ac445882b11923f9c63c42958d26184c1138b630c7a35b421086e11d5200842398ba504d2056c14a8378889f3fac79a87fb149627f41c689bf089e29143c28a2b1e6e283433b87e721ca43a485983cf1cf22ee468d87b10d3e08941768aa1147a321c37550b38fce439487483cf1cf23aa45dc444f8a32247450e8feb0ff627f408c85e51e6a43d40e5838d137e032c3a68693048a006c85988ef185a0ff45b18a3d1d7e283422790e521d20bb45dc4feb8a32294a48ec91d21ce4354878491d8a32294c7f581190a32294c3ba8f3521ba29143c28a2b0a5a134464c843b1d061fa46118acb021a00347d58ef7147a03a42ce8a0d149643d426e83e106c2072c76e891d122a20ac5978129203e030c4df90b71a36439286ecb430d26091486e50fb845e43e61cb8348a1ef1e1451650f594a643ce3fc8a34a1e329143c389d4a1df28ac3c28a448223134408885229ae735cc76e4f479e8e1472876c5dd0ab616ba868c4d121a143ae30986e5176543a63e490e49fcf401c223821301d6428c21a4c878e9a1d2c363848f21b2321c50e4415808610547f350e793aa1e2451550e593d20e144fe50d981c2107c280502f870e27a2812c38913d130467d48c10a00f032c1b08c428a331ddc28c8a4e9f5b1a248124fab89f200ac27d4ed999d20fb408783488a331e0c4ea877f148a436408c87750a3214cc8498ea70d260914401902e8a331a4c86c87cf02321dd475390e30a6e3eac86f89e9070a146438d8fe88a330914627880d19223eb43338ed90a320c5c1a490070019438e3c08a2aa1c30e144f450df848a313c7d58693062a408c32e8ed8a04b184c7d48bef204943763da852d212e40ba86dc08f012a099a643cebf0806321a86cc77f21af2d0c52250d58d263d6a869c56f0ee5411e30c87cb208d43462958a54a19f16c4866c58f09ae4112865c6a30f7543260748b7a9db33b641a750c7836a04a2720c6971c8143165278a350a6628aa827c803209d430e8278a4aa18311c485b50bf937e1b9452550bd937e292c51e868b1a3142ee3e58a45137e292c30c9046a173105c28044798bb211e42ed50b7943a404e80989a8a16b28ac7ac8a1ca16720ac3ba8385025227a407490b1862a0d3a857c6930f1a2b3a757c5a31d5d2cc66268b310e5122b645683eaa15b2cbc80f50ab8d9e3622618cc310251309e3ce8315184d38162538e04a1530d7c63450a7898a034427350a591420e52851c821118142860f08d52a13f11040954ef58cf63bd2413c82712f94276026825ea13710bc284509982e605bc2ec4c8d869632341a4507b83c20fc2831c5a3178d406e3a98dd49feb1354006495192a23b720fec60d03f922b6456872e9f37208436788d89ebf03a42874f4f8f3a309a795c1cd10452b5e2a28ad6852f0a5c1c04ec7844a418a750c22500460aa26dac2331029359e185907a8a0b14143294d418b462e5c79585d89a6b100c69a87a89a5b21445978c4c972720146e24b338f3a2ac2563c36517f12a7e3388f5e94fb0d5418183a11acd28de59e862c936f1e3c61b495f861e03ac19b49418cea1de41ac8a9f203d187630b8ac6897f1bdc25f89b705ab0b5404644bf8dee187404684bf136918761f082d5166612fe6d289b0841328dc25f8a2e811b1b440464055853a26fc53e8a450636015430387670c2e082430e8a3d06f60e0480f866f072e056c0aa891f08e624ac4bb8475071a27f44af83b9168e33a452989d500ea3d3c37b8d910fbe297c7638a3480ab0a744df8fa306362e4c51e82210d3e18f414e871b0c82122c3768d2d1f3609ec4a0815500e629f452280551e4233a47ff878f141a3d3c5158da514692e4e14e89bf14fa291480f86090da219bc48f8923125625dc4a58d4113fa01543af87911ffe275437b808d14be2e4a6a0c29d16dd023680f866f1b69015614e89bf213229f4522871b201627543c38dc9100e1fec51a8a530dee3a846a082cf05ae0b447fa8397168e0fbc02a901b17263b243ed8947093a1d4449590370ca2) (q (ReplayFast.packedGroup 6 0x151457d4d73848a1e6c6b985511366331c858804b0d2a04045af8eff844a003207cc3630f4e25b448c896514ee258c12287a10f36191c193811909ba154421f804b0d2a03e45af8267044a0b7c1768e4f0e6a01ca5e9c2450f360424627898b2162091c5c0800d044a036c01f8bd304bd3b4e0e28fd6917f22fc43a4e678b463b4a359c96d1232258c4bb88f10b462e5c7a88d010baa1efc3e0843308ee399a07cc38d12ee23c44da85a3098a382428484331176230445e884d1dfe176423c857b11f21efc7228b970d660e944aa830901f13bfe26281bf07ce3bfc5cb8dcd1bf61efc4695111945636fc4f44afb862a05a43cd8647143a2dbc1c6852f01ba2bec14e8a0d145600342d18059222233040c38139167144462bc90b71f1e42ea887c9771b7d44362e38526848f1e6c1234d0f88062cbc53b8d0f1871442e0df85d8956b168c6d78ab5178d44262d18dbf130223845e38a1c96932d245274ca3848a1e6c34786670ede0d3c39a813b1945317e4748c5e857f199c3328619057d2d26122879b20fa1a4c5a44ee38d0a3b8a1bac1550f360c545dc807306ea09241a55107827243627e1c0e91f8543f606d800c95f70c540808afaa1b3077c59c441589b2043405a8bc920190a5620a829521f94356018813e852b10543be829513a90f5e0ab80b4852b435486c8295048a0f5c1e28349194b04244c843d7848a43543ba8ca50212262c627834f062e0f5c4fe4bc588922f1401b50d5a1aa10521ebc24521b20f541e783d7071a0e144d68073220b39a400651038ede09144ff8e4ea2030e144ef50ff821214bc6928e4ea1ef00ac320493d8af224f2878c08f0e8543be06d803b03be0502871c1b5164d2cde28c8249166d2fbe1228bef1c9e0d3a86cc4150eee294a5f6c42317d93ff612283509fe309141a882669dbf00fc0259010986f037c01f8148931b1f1c2de87f4891312242cd4415882a293a4c5c24506911d3e02281468a3307ac0ec8072882b146476f84151d4e30dc29d90ee882b0a54753898b131a10543ba874e986f1dd43db44158eea105461b844e9fdb294c3c189d49dbf146414a8775100e1fec76f8415089e274429d8109194e3cdc21d4feb94a61dfc5224edf852a14643fd8edf1df614ec4c84edf8eea3b7a7b3c4fd0042404278ac10916f53bee8718a5294d31a3c5344ef38f8e16f43f54ed98206051228cc519149d310620986408a33146462090f0931b26143c3898c9aaf050c0a481071aad38e60ef807298831a4c28c82950eea439c62089908a3314645274d1d83be04fc54bc0db152d328e1738a608e831c4432d4095812a1d0228cc5191c721dd4652853b1a3a328a71cce3921dd33966728cfc96cf08f45b34e598452013c0174e398eea329475382450d261fdc5a1907d1fd9329614a8990994714ec77d87b693a725cc752498b93161e144c64993808e01ca28cc519132629443c189d2932727444fd829513261dd429d8ede93a332943bf878313a127ee65187830f02272a4c9c9930f06261228cc2950eea1464528898f13f61dfc3c08a431452091408490b121c12fbe01f824506920d3c6d38f0f17a72cec09f49ff8d122fba4c3c03f1a4a051459d802904bd146614a8519130e27fc3bf878113ee27c429d8b428a331dd428c8bd31c7230662a68b4302123cdc5b987b70876312c28f87710bd23bcc60c4e398a9a2d0c2274519852a1dd428c8bd30a7635e60848ca71a3b2dcc685c6930d5210ea5e9c2950a321dd420a8bd321be43825e9c2951686105228cc775089e1a4c1228519168641f45a4c6670cca1dbc1a7834b02020b2c32e4a9781aa003228cc9930f02262a227c44f0efe1e04512441593261dfc4c64295852a396414a8775082a146478a87790efa3fac4008b49114627442db83c50fde1fc43b587c5152d2d2628c84151fd63c543be81190eea2f4c40085b7169227525e9c8010eea2f4c6854a97a01e409c38a8a9705ee352a5e9c245078a2d241a4834b0b76335a5a4c245078a34743f7465b8cd62f4c3314519852a146487e8a4e8a330a5428c89d50efa293a28cc415052a14643ba832714a6196c52790d521ca0f3c3f385b70fea1c3c3888a6320e61f9c4fe838513d20c5473c8bb906fa016401e82ed02b6025c257847293b327644cbc38f070a265a20acf150ef2291478a8d790efa1dec20a8feb0eea275408c8245078a0d241a580e90ed60c645a48be5143a032c5158b191db23eb41f88a071ecd35e651a8f150efa1de428c87750cb635e4522465b8ece1da432d89fc9af33c543be8feb13aa09146bc83cf21c935e620a8a1d1e2a1df44ea87e71fd61dd44fe80cb03960e145b789e9177239e488082ed044a00f407482630cda30726b9c9ef070a27724ecc9d9071226626b2c0e91af1105678a841521f9228e45187790ef62892451ca290f0a290a20aca351e2a1df44ea87751fd6228c86c8f150efa359412283c5082a0d241a580e9021e1dac6748b491ae5369e1228ffd1c9d35ce503874b07e206d43d58a0d147a292c60e8965164e02dc1918b2f0af2369c4984d658d12184c5fd89d5048a0f147f84415848a13442958e39086e1a5428e86671aca16f430d800d082a11ca451c9fd1e2a3fac6b9877d0ef21dd41c290d513aa2914122868f0e1219944f491010a36228a503ca071472) (ReplayFast.packedGroup 6 0x43f40748d72a2332a5c0a2510f800e1e745d487e69ebf19e42178f5ea1fb418c5a890fd028943ee87d87a295f7168c47889770a161d4c57d4b5f8d123ea45af4f95848a1e6c0848c4f13162d444c3800c97532ea406a8f94a00b012c80242d58dee0b52802c6a705ce2fa480251078096440620b86a108c1436617382669997332c213863a9c73143c2178a0085831d7c3b28bb7028e0b0471c4e598d4e3962858c0df001940165be800c9ebf3d7c3d14f9582122ea45a890fc96cf012c83186a116ce003480280db087a3df47ca5063820203540a25005952e2ea27afcf2312c526e688085a313ca44044dc8363170a258c88789e89373282c50d912913d126c64d889b89e4723c47af90b093f310ec4fc8ca713e13bc6632842f1de1268e4d189a51b4a266a72cc4b708c5329e3c88109194d26c64da89b11b4a26ea700c1970a1534460aa906294af11e452b8adc97531e740848ca71752051421d80411c9d2ea63ce8109028a050c0458b3893e702042ed49eb8b42380224dcf9d16d1105606d80d516a20032003c00714a5082610f8b9504bd03e6526901f1381001e20a8791041203e451889f309362d448908415041203e451889f30936001c88e4999898a100c7918c5a8ebb131434f83db145e24b42018ba8893714ec510854f140a10bc2a38a1301d20404082813b19aa23dc47a88d711be25f41ed875d059e0b9c51986770dee193c39787510c1e129424d90051a2237523aecb7d04ce09a4006822f0452319451743db8d3e1a945178c5b1465001e20a85470412284c29d8a21098a153c50280f914621e446f183db000e0c64883834f069a04fc117824104ae093c03983cd02a6278405a87c3060a1db46b58a2f0c121d7463243db882a1e445a885470412284c29d8a21098a153c50280f9146200344f5803f13c20f6c3e183050d3e1a945178a33127b182462d875d91ae1d72104c4150f22082409a8b512231082620a85470a9e14ec07c899901d20404082813b041227dc4f889ed13f227bc2d1842f0d4a0b9c5e38b7d04ce09a447b800d045e08a446b8d8d13e908263f380f9148a266409d8105020203a420a85470a9e03e486c85a3041228046d2842f1432143c35282e711ee2df4133826911ae0034117822918ca2852104c5a3027604e4082810101d2153c3c8853b178e23cc47b88f514ee235c4be8dbf13d20c548118073225a308c1a5822f226228342628c6522660034104804f1cb224f40c3513385ce09a40068229147944c63c8866d0d3e1a941048609156e194c2178a08a25b04143c880e90b462f1c47a897d1b7e27a4811807302760e5c1a08bdb2256099c17382ed071a26ea895c6a51495436629d8a2a933310542a3854f0f2214ec07c8b51225627dc4f889ed13f227bc2d18da5085e1a9473388f711ae3a744cc83db007e003418c834f045e36344fa8fe915d93a760688e9c87b704fc6f190d903a60f6c5bb512b882a44ac89687e6a25f369450c512d8f220c641a6834f0482378c03983cd21c144ae20a879116a2003401f90e1027e10543c88b51062a0d3459c8b3b010e00342a3854f225600bc134869f084a122c1548b6ea25708945b751299b7e10bc4c088e11ccd08261048a38897f288c25f8a26a24f00fc71882df044a4496120825ea2471f0c3ed4415882a28d27cac41b1cb23e541739002a2432a5c88e4bd39bc62f4a858c977216144761c789a0a1f724644b650b191e224ac28487530eae1f7487d8652882b10544fe4e31807e036c88e4bd383a601ca20aca4f17a603e4718841501d204247a4cb49148a0d8c3d3896311e228ac287842f141938c62a28a1c882b2f4c07c843b082a154487287e719c303744f5cde3171e27ac1e6807293d7378c5cc8b76882b38c420a859d19c1276e4f589e506c61e9c4b188f112ee42c43ee839b13b63d244ef50b18ea61f0c28589de93d70e144f544158f3a149c5a88771152e1052718c52f071e26726f1c04503be04fa670c79d0a5e2d4454b8363082a1e9c18a896313ba25dc6f14bd3949e03e452290b10a72447c51585a317a603a47048ce11c61447e1c789a897a714e4872804b171e2f4c54b911d827e446e0e98e3897a72e3c11e8b41072e0f340398e31198a258c4bb8bd30dee292a858c4dd01f210ec2a8879d02122d44858859d0a4e40343b8800d0fce036c20a50b189ba154488b896d12324394084879d062a42c40da90d9222a1762858c1090f3a2e3c61390b1079a01cc11e8045027e446654b87e6a22f0d8c5fc4f2f9c1233843d34e3186c61e9a521c66d0f46258c4bb86a71486168c4f58de1144d2dde5bb834887b70c5419d83db057a099a521c66d0d4e1e8c4b189770fba1f7c3e18f2e93cb290c4f283630f860e6c71887a69bc71f0c6f1441582121e741a79107082a08f409f803f00193a5e30484031d2e18ba88ac5831351444e37282e3055144464d385471339429e2c18cdea0c7074c0be42c187960d24160837a9a13055c68480729faf168c7044d739456418c50e4cc792c625dc8884bd38fbe2d262d18a2a932b160c85340f993fa28d407c899493b3258c3d14995848a1e6c1c7838d13b2265418a90b1198e4254080910495f7168c122879b172e1f641cb86f106961dbc32d40f994a62f4c5a483630f4e25b448c87a101f243941c68bd31ae6))))) (q (q (q (ReplayFast.packedGroup 6 0xfa64d1899e87b706942e342979cb63b2a0e6c5a307420d543d38963158a2a1c478897714fa251452e8f510fbe07341f4864d056e12246c786811b35074e50e89fd071e074c003829706ba0d541d089a907b60e1451589e9156a03a45b78257853a2a5c0a28143007e2f4c006826f063a055c12b838087b726a40e98007052e0f6c5c6804b101a2dbc4d88225043e2a5c76c800c87b71e3c77b89a916de43944f2829d152e003401f8059044a0f6c7be802f03be01cc21282df091630821aec00713a90a5e1c789a913aa0e842a7853b145628341aa8385156a41cc4f480e9053a2a5c6f1829706ba04fc4d88bd314960b7c6d282690d671a4c522435d952e04f401f800d063a055c6544297853a0894006831d02ae0a5c05a876916d1074e00389fd0d6627540e98a4f06ba21fc51541d3949e27545b7835d17f225bc4588963150e0e843f390e51ce63384074803f01b6016411290ef03a60f6a359ce6f13fa27544d48b6f0d664394670803f01b601641128b9f18b11ace1aa8551087e28ac3598a4e98b326a45b790e518b233864f2829d0019316611283da83a706d40e983eb00e60b3c82d4b758ce23162556c1f7047106fe2bd80690b4e06fa43fcbf912c625dc54383a10b4621fc7684a3381a6102c5ba8cce945f169c885487d87d61774158887c91a3034c2058ccf155a13b243fc3a117f2258c4bb8a8711e2168c4a286b314ba399c3ef81cd085e0adc5198488837f1f7c6cf88d110fe06fc37b83eb0fa60b72468c5810fbe367c46881bf145d33460e683eb01021772667c0d31cf5331e33f87a28d672fe44b1897711e22a1c1d085a30d66399c3ef8bc30c9a0cca653c0c11c6531b601f822504c52f3e37b808c9753089c5ac4b9f82722f4c5c8c2df20b52e3e3c78f5909fa105c21d8e830a4606bc79e4b678b463e3a5b0ca8712ee333c48d48fd9d121f7242ec85d0ee21da426984d5001a0dec5c888fc942f0dec50b8380928b168c1ae83a1170a3e7c4b1896d0eaa1d4c3df87c1150e23c44bb89190666297428487df0bb60adc326849f9af61c0c4688945093e208a59cc47b12752bee20d8644959f223c4bd891b121e1f6c074822f0de234aa55aceaf12352a2e7888ec30fb5290e3ef87dd0f823c42519c7df0fba1bec3a98ed71d8528c67398bcf14f928be6e883ea944b131426480fa944303046c34a1783520592509c00d1f3a11cc502c31d151527e63488c4893ef0c740ab902d08e527ce2168ec093e30ab41588e55066521f6040806b1dce21f416e49ed8eca27b24f7cb29005a11824f6c3010ee2334419a493b92761b624f2c0d5041106fe0df8f2a93c33a9427f4429804e10a24dcc6610cca181c117862b209a243a104c31d020608224d7d0a308650f760d183dc934310246808987890218c23e9c07d13e50a5e0ab80b502fa1da414b475d8de208bc33246b397f2258c47889771cce2e5c21987bf0f821acc45d858111f112267cf87df0f7e36021edc059030e05f4017856b09110f5e43187d30ca10d1e0ab8e7704af1da405a424788062d2a104c4d907ad05e6808802d09f9001e0038a52813740ec51f4007800e0c9c0bc87911dee2d0c10489f713ea095c4f782470062012c21d89ed194e026c4f8425796861e445678c990d4a27e2123c79118da2d0c12389f113de1e4477b89f513ee27e44f6903b041a085c4d889ae8413001c0bc8b430f223bdc1938209145e28c41238a21068e00c4022804b140a026c5098acf0d4a095c1ed8a33125e25f46f089e108930c5484a409b885e19cc08c84c5080640ec22482130436230c46288f114ee335428484e90332026c5cf4347800e05e45a182090f22261c3c88a13068e31b450243479686091c510879114621ee43ae80b7068e03444d049b18d4a2d82104c2090fcd091e3c88d78841305e40038209007e0114123804b008a00fc3c88ef7159e037488e901104ae0974080876d0ee2003484a9054848f001c1238179136203a408280730f22408c4f49109145526c63c88b51152e050c7268b38841305e43c88209130f3c7c56784bf8d4a2032104c00702f21e44636800702f21e441238987020a03a48318ef7097e01cc0ef8149152e08f410489db071a26c225fc7910482408c4f4839b13b612fc2d18dbf156a260450b88e1137112fe5128eff097d276e35290d893732f1c71c49878f2243f21a3cf7d0292077c1c28073204627820bcc17914690b0680d850a82f305e44fe42478f3a2ea20bcca4f000e05e47ca8a2b048e03a457d8963222d091e122879b1316091c1a789871c9905e688f910f000e2d9c3b182c101ba13ec27e859102f200fc02590111d4a26e40748101068e276c00682211ca126e667090e482f31d8c06e84fb087a418c0a28f7d029203a41a2817912b6276c8029101198d0b0688780070582011402590e51e9203a45c7807303a60f340a18b41152d0b068878a2b058203a42d1836317f2258c4788e0914390b068878a2b0b462d9c0039119028e08f45a0839716760b0413389b9148627925b3d10f000e35cc88e80e9020a2d9c022804b00e6408c4ed4b67a23a041408080e901ba10f40a481df00e6408c4ed8b67200a331e5208cc70f453bfe10482df1dfe097a88ec0dd028a050c6f1803f1c9e2ce26b9ca2b0b460d8c5228bf912c623c47af8a0d0096) (ReplayFast.packedGroup 6 0x3ac37590851022299c15586ff05620ab4487888f112a224453b8857123225f4097887d0fb600c40088d9f0ea6098c4108c2d0496084c1fe90bc90230d8406581cb14961a94177820d0dd62b8c0748fc1145603ac5e6812f109e3174543891706661f4c11781f70b3a098c408821b102a20844388bca90231e3c5258a3d217e346431e8021084e1db464946eb914e22ac5438c5d066604bc16ec22f037f00c413140fd8fce41cc7b78f9d05de032c18a884917a22edc4d8805315422914018804922261b1c0978a0d1a5a28f2034c36114961a940e5838513d20a7406586eb13aa21247548075001a026407e8069114e22a445588af11e229ac53b886518ba2464192858110d901a603483610dd6032c84282b1037e0c94440888912ee215c41489190fb6401c423887c837f072c06583610eaa1d6c3ed898312f626044158a7711c22464803812f1bf6268a07ec3610dd6032c07e85a7110a421416e887b10220c944448919037e28ba408c75b178620444b8897b08163ef2375c0cb06c231e444089770dd5212614e87911772408c7ce80731ede2e641128fca81fb0d84065881f106e212443c82dd210a22a4455888514d631742d18c79064a401c18480fc915b03bc5714885914e22a44bb8a6b17860c92408c1cb01960d843aa8bc315d2260c4bd89810b0220ac53b88e1123220422e8c4c912a9144e8728a35043a144c1cb83a10a2a1c6c40689d50f220c5478e8ea7147a0d341a58a4501d208bc37b90071f7e235c42a4515800e2642289ca350fce001c10e899101960d8438d880d03960e3483985d113aa0c0c5718513130622c4445882b112e278463c451386c20c0c7e08a2b0196072c57180ef01d61bac63c820d0a2628f473d8213102a206441088bb10e214545228885114e22a45438a77066628c411c8a0d0dfe367c61c488590e2072c7678bcb107114563378d91110a1efc3e0843111a6367c1ed849d12261772289c78f0e3630cc34f87b3141a22145228dad16c63b8c37086e907fa145428984731f3a056c2bb857918be13b2442c4a10dee19dc6c888ad0ea61efc3e082d305b22b742c08c5f1bf51bae06581cb15c603bc18183611112221441489191156373443e858117911746003871b101a2644839836101961e4418a8f1d147a3a9c52286f70cde18242e8898312fe20ac46b8c431c1619422e8c361147a072c065871b1b221ef43a98c0517720bb42e8820d1ac22a8413b86c70dd611d47648a5d14f23b3a2e8cd910eaa19bc37b8325110a32f416985d0956b03cc55a4cbd8dee19bc6c88ec9093a1efc3a887df21563fe43944ca99032240c2c44c7591de31664458c789023310c408812e9797019c0e58bcd025e213c62e8bcb122e367c6684c41881213b2602c07517712f4e2c0849d0bb92f46349824504c1278676783eb025e0ccc03c89e094bb1bdc76487df05a6173476d486d9886268c097486594d631d210eca1d000e26443f3907321ca0d840658a35149e072c3d3896312de2a1c458882b188604bc5e9831f002208741d08333210a2f3452e421d83960d8406587a712de20ac0978bd300220c7c106896514ee3734621896d1232258c1c689d517a20e941d18c050b02219451e821d00ea00d45dc8a0d0ece3e743508c40843b0e8c1d28dc11d862124436821d000607e407e84c512a9301600880cb09da17742228ff697a3275410680cb06c21e9c4b28a771b9a072c4b7882b025e25b448c88b112c625dc1c69085179a0b3c43e858110ca28f45e88f9d0dd230825e8ca3d062a2edc5dc80531542444c85f8bd11d9e3b245f5ca450f360914561487d819637340e583611c7628bc3a9887c97a7032c1b087a712ca29dc0e5896f105604bc621896d1232222c4b188f1169a220c192858113452f2e3df8a8712ee0ccc3ed86fd04711bfe3df83a10dfe1f6c4c188b1112e32f41f54bc9874222044448885150e25dc42b88ab066604bc1f582ad179a20dc76188790fb63c4416e41bf8396221445583eb1112246444089770af616043ee87df0f7e0ac40df8adc90fb21f43ed4bc18ea61efc7014b9f825e3af41f549a39346204252ec1f7055a31ea4f0c01103ee31ea423c5810f7e3b0c6cf82b1109a37bc3ef48118eb60c1c1848c2d002620544088847116a103c22284410bb6399c6e1486586c61e9c4b689190396032c4b7882b200e323c4b28a771116258c4d18ccf064a084c52e83a510ca30b44f086251ec61f544aa4a5d86c61e9c4b7888b01960c941098ccf039620ac8038c8f12ca29dc458896312ee2f344f087531fb621924f0cebf185a00e4312883112aa1efc47c49a38eb60c1c1848ebf185a102c40a8831108e00e40328def1ec5261e45b840e928b1f042d087dc90ff11f44c348458d3a191431e841b1c3112fe3b487cd0f962782003c00714a5122606f8b24884b1a4c5f54007800e28d212bc00904ad0f6e37b892b12ee3ba21aec21f047e098a12bc69f1809001e00389fc841319fc5e541d390422112003c1d3000e07341ae83550742151c3f3907321ca095c51580e9156907367ad84bf15cd001e00381cd03a6001c21289d506aa134426e838f0fce41cc8728a4f01ba0a74104800d007e089402c8bed005e10645068bc112c62a1c73980e9028225d45e483db21820612212c52f039b275452781cd1455)) (q (ReplayFast.packedGroup 6 0x258c4b5892b11be2dbc3f383e519a212942a58a0c87d71a2469f41c7838e0b641f544eb8f7e1f0427545ab8fb61f7437d8df689d71d4c42344a98af23402086c79d182d015608684a90d3e13ac02a8a4489d730d45b744a980aa043443d87cf09ba2c44522405590f6043402a8e411fc6264425484eb18fe2832275c30307422f3451584cb98d238f479d44a990f601544018f1913a901562548055021a1a7c43d83e1141a2dbc3f390e5044e433c15fd07f1089015602a84a9021a1a7c5e6887b1496191c21e80cb0b9628ac506854916f227541d087d1057e364202ac4a9149621ec08686470d3e13ac21e84dd132228341c2854d171a012c64289e908c6106c2fc814702920294006805501cd12a6434810d0d3e21ec27584a91496032c086869f0dee19dc51584c5085e132c1ed88e5128e0e346168dfb07fa26fc113864515261b1c327872b125e3e8416c82d312fa16ac54544a990f6043434f84eb14960e8451584a913a921a646e832710f6043434f843f0c8e13744c8854d071a21a44df48dd93aa21ec0868a5d132121a677b8227206921163228845082627da3e8c983105603cc3e88f4302551f464bd8a771645147e83f863c89d71e3c29987b889531e441cb839b13d20c5446e834c821b28f443d810d09d612a452244eb90f6324c2628fe313222f342e5860909d627541d08303057e21a2275cfe31322032c64984c50f2231fc5068673085e3afc27587d111c913ae2628c3d11ca10bc4788cb115d112a64018ea6857f0c0c1d08bc105f50a9e7a08ef8821b292c1f090e5147a2f3443d87cf1686046449a810d148a0afc4ea82a70ea21d4c3df87c10952364c50644a98606032c201867d1d7e28cc47288ef11d62a1c4458a7f066a0c9431580eb04263e6a153c3030d261e345e6887b054e28342a484a91306225c6348a31145512a618180cb179a21ec2e587db0fba1bc437a859d1aee28ac2628c69071e223c53b8e02854f0c0c3c680cb087e100c33e8d2b0fb61f74378859d054e12a4275888f159e31a451544eb94d629dc75a44a98f1a1e842e59093218a1984262860710d10a9e3c689b9212610e41538ace821b24d406587a1179a21ec37b866f05aa26fc08689d50606322425482fb0fbe260c4bf8d2b1116225c46b83251cf60cd477c821301d639fa254c7c10f7e1d4c18186090cde1bdc32380cb179a21ec2e5859d17824314515851f087e27cc44088e5123e251c19284a9071e1b3c31488131c1e13aa254c62b0e561ca420482d9095127ce54383db13e60cd228fca0d08763afc28f908b11c92f0618180cb18d20e3c4478a771781322618186090cde36444c1897b12fe34ac44b886311ae283419a8c6909863be42a480e9145610b4651410d8cde1bdc06587a10b961e446708a0d191243145158b731bba26a414e8d2b1b221f7c3de859d17822ee408688e5001a24ac734822f1a9134ae20180cb130625ec4458a77165e3afc6958f96926b2f3443d8397074227543c88315069608bc1228a451a9224d4496888b14ee2cbc6708a0d1d7e3134695c75b1d6933862a48b78968721ec1f089910a9a2d0c52282d5137e1f9c668c29d152e078c0a4803f197b310c0064ca38f1e148a649c7a10b9643148278a2a98ef11bc758403b8076025a26dc4db208931d67e8805d13ed317e1b9817c98ab298c0c14b118f1a3ca458890931dc5310e0ab8c19030130ce7ce905708e530662c7859713ef27dc3e58472962315245884c0581d2042479c8a2a82a71a9c1738bd104820982085c10b02a602d25e8c6a705ce3ecc0394bcd86c20c8246ec34b01d208bc46e4bcb991228f25e4c5350872328a4f0c54b009627840a2810908792e6621e89e08c3b40c478642ff8f8628ba08bc1491ac6029408b800d0aee01c430e8b7d20fe0bfa190c32106aa2752581cdab13d10c861b1832094cf01140a4432193220c8443d8f01149d0c864c8887b09ba0c845278a79087a283452e854d0d52012c64289ef16523ee4132802b0576299a190c321149d1f463a8892b0fa23c8a574c92b0c12363463b89548643264443d854d1fc6297453c8a3d148a292c1908a2a94f31e4460c437599820dd40c04a678a962aa40a18149020a264a52ec7910a9a3bda517cd911a5233c23e8c7d10c9d27863538b028c1f131484d42bf9d4e09143498791168614cc8498669057e02c46d38ada864340ec1908998894b10bc37b867709961cbc395864f08f612943078adc91bb1bdc33b88dc9363029c1be49a384020dea46ec42f19aa3a3432a48ad8f363152455c4b500e52216245802e90fb2a1c4bb8d671bce1f6a43dc7cf07c213740344879803213b2013c027084d08ae115911290db1b943a3410d89b20434290484999aa36dc09548479bf231f2408cb0b025e004c255406980d227f237fc6a91b05145656e83b518ea3732289c2b50ca112ae27685dd025e01ec6ff8445095600e441a88dc899f22741ca406980d2287218fcf63025908764b884cf12a901a60348a3481fb1a5c372863d0ece2ee417a8aa080d30874289838513d2292c3f3907300d20e5c1d089d50f220c5468d86a505de21248118ea9069639e41228f9d0e321b9c258874280d31f9c10e85130a2a072c1c289e920e60a741c683611496032c00386a505de01a4106831f1ede03f44ea8ae3115a) (q (ReplayFast.packedGroup 6 0x1543bb83670f4e259453b887b09ba0f840dd90e116de0b5411380cb0fce0a7434c8d1907fa106c2098b2309da00344fb8a2b0af225e216acb6f0d361b9411382ef05523464013c48d004d091e2098aa8848b287451e824505aa264402a877706420d541ba838f13521e9c0f1896312ca2a1c5978723137e0bbc4488a0d048e291434790e114fa0a741178a97188631b40064891937e26a402590e1108a0a740748a971739091e0f18c4d048e1b1c10682a900b2438414e8a9719791c8e1408b6e848b09144ea43e3976e0c8c7cb424587c243941c7899100aa1ddc1ba832106aa1e9c4b188f11352078c5b7829d152e310c12289e1001a2914506803f180a04fa16aca1d0742275451e90e100aa1ddc1ba899106aa0e5c18a872313220d5416a857907c601541cb8a0d080634046138a2a86ab01543bb87cf07c2001c43d898885ab0f848708b6f13221f9c0f1829d152e061c6218e14816b3acc4b1406986660cd411a823318f5015652780550f1e31bc05a405580d202d402a878d193101a605a806905aa04644e68355146a27543e789fb07422ad45154355816a0d5463f8a4a86ab01a402a8a45210601a44ea80b50a860b5451580f306aa22444be8a79160501a605a8791193233840344c5fa1ba13e2034c7cf07c201a202ac7cf143a3bec02a409f8172027c09448939126316a62ac30b18d12e3e4e48f1914312aa63718644816b02d4527435b84de073602e8c5481fb014c62f8d60816b0b5405a8aa921c21f3c1f080fd06b63fb402a81cd14390d6e3c7869f16e6437c5c740fd946a0f8451580fd13aa0d6c1d08ae881fb28ac1f08ca320e603f43f34b8f8f9e3fac02a8a1d0a5a2e3a07ec22701f93296371863a971f1e44268831508762e3c5658e831a9e02942b287cd1f5638643b94c838f9a3a9243ec78310f901a614a8068816b0b546418aa921c228d451e836102321f3c1f080b513aa0e841c78ae9145614b4268878f022210ec68586470f66203438d89a909ba0f841c6907321760a7485b875c95d30a5455a40b5941a28d408c87cf07c21e4418a81cd204628ac63185a315d2328c35283cd00e60c5483987e705da3aa400684d501b2055c68480b50116330a651ca35141a1f3c4068a4b1d4e4202574c8ad069a0d2c5228ad381d208bc5744aa99906438429f8a7987c20e3c4d4859520e62aa414e8a7909aa0034070822500b22b4c0c34c89845e3f523aec75d09f530de0708186986b1b9c3a34aa990ba2aa25ccc0d901c2003247ec977150e1f0c47e8bba96770e942804ad3830a2cec6934aa9853a29e62ca8ad30ebb3eac06c800c822314b43c78110866303cc5438c350eba0cc248ec0d72161122620b86a116a6122472540df81be247249ec02d00191c8e2a5804b184e22b45cc42d5949e1f3c1f089911622320c16a8ef70eea001c391911e8c6713e43198772925f1da43e587cd1d4a13e216aca3d1322320c3e783e1162242bc52282d513aa0c0c14a87cf07c2001c1c689bf0fce3f8c52584dd0e4603742ca8cd115a6326485a89e9098628343e1893c85ab0a543e783e1000e3f8c857879119c229e45068a2b148a292c62d82d5125e26fc4be8de113d2408c6ad8aa91ab230dc0064c83852a015450e4b118a9a0a5400344498b3216444fb42458f362c441228f7b008a1122632cca514550d4e3cd824506a530d63c18a8712ee39546344c17852a06ea5f7c1f7169d2f5e0c681910eaa0cd20cac977150e06540c98bc306691bce26286f2852311b414842bf8d3a0afa5e6c0d317ad2f263398e9697831e6c7f84bb78cfe34d212bc22904ad2eb614a8e9c95c71e6c571488386ca220a5b1c79719c928c634a8a3096c31e7478a46f38e9a1bca5a1c29516c10a4603682908cbb1e6c32e4b318cee2cc2588c54b17910f6e3bf83da95d31e147784ae38d122fba567c7851f492a7e1148ecc94bb19bc81b4a47852a2b8a1a3c31d068d28ce3cd8ffc946314e464149ff8c2627fa4f9c779153d26e614a8bac931b11b483c49358ffe417a085c3190215183e3c2860e92370c545db490f8a8a3ada46ec78518c923563448b6291571a0c875435586aa39ca434c1eb1a29211e30b88d4908b0a5448d47d1852a243a212c78d084916ae3ca898c8a4b1e5477944a98f2e291a252cb5b212d10a68498e70874b123421443a3821e01ca0ddc055179a21ec2e58a4f14960dd43d3896312de25944bb88b1105629dc06583a3038e0e3c27587dd037616aa1d1c055149e2f343d3896f070a27a4415887b072e0e844ea8315071e26a41d180e916de0f9c68d8c8f186600c402e834d0ebe2eac5dc8a6305da12bc04b43a381960e6e3d3896f10560f9c094430d861a0cd21bac055149e292c5e6887b07c226441cd8b6f0fce43940f1829d152e0dd44ea83a3148a0e945158c43001a00fc1128059005e061c1fe84a8874b2a5c0f18535074a27944b1800d150e00fc73980e902810dd614e8a9703c60c542528a45048a1e6c1ba909518324412252c67519a21e9429a854b12c628ac506842f07b50e9629a87a51dea19b43408a3d141a012c60a843708c6090c29288aa87471bdc33a87a512c62a1c4bb83db0fb61f7c3aa859d066a141c515853513e50e6e4c88055149e2f3443d83e1072e0e6c1d083a3074a27a44ea8315184e28ac4568b85148a) (ReplayFast.packedGroup 6 0x35f40e3822500b2010c5c8824b04c60b3c176908500e62e9445385c302aa06cc54389ed16d1071e14e87c91cf200343f484d9164100f63e48315079e2ee448d90591a3639e41be803d08e5003e2818a0d03f202641bf8a350396032c1c789a916de438408c8a4701de03ac17a800f044a016416c9085038e0b3c169829f1d8e09ac37483e514790b6645388a9115e2a1c5358a7712321f4463c8dcd1dba07dc2f242d38396032c0fc8a4701de026416782d305b20a7c4118c7b04d609dc488839908e631e42ac81f70b5e1f447768edc85eb07e404c8fff06fe28d40e580cb148e03a4181850316de43841c789a9053a0a543e481191cf200345d2831d02ae136403a805305da0e043b9826b073a28f417a869307ca421445486eb14d6083463c43e58396032c0fc8a4701d603bc18182d30732207c63c8ccf1ee90e7626c82270c260aa421d86e90a4e16f44fb437f81960a54740839d1456275432b84c501e62834422888f112a29dc42b88e1185a04ac2208cd4839b1f240ab8c191cee27dc1e881cc85eb0c7414e815709b20c844f042d5a1c22dbc1c787c9149e26a416a8315079e346c73c839b18650b560fc83e113aa0dfc51a81cb01961fdc04c8fff071e26a45b790e103f2137417786a52082291c07480f314561bfc16a82f50e12411c292906f08e50bd6177829d08760bd43b8831d0a4e00342de904b1d8d0bd614e8429174a0bd4221847107c9110e177829d209627dc763800c86ff2754181865706fe324c50684cb148910a63e487ef06f6144413b89e087cf2b043d443e58c3e38721ecc58118810e7e181830513850e763fc8e81088628aa1bfc7f908521a94384862f06fe19a4538876704862e947b283d886cf0a543d343018cfe1ea4537906883f302640fc8a52857f19d432841f9912202640fc8fff01960d8414a839707c21cec3b783010ee20f941f387e721ca41cc18a89d506ce131407981291d2a214442a859d14d629dc46f87ef0fea31e467f90f50fee292c378820d0af21734396851f208a3ad450682bf14790d9e0fc80991ffe1cec1f090e50fce0e5c8398e79062a275451587dd14961e841b3839f073a003c1f387710602032c1b085ab064a222442b8829123204a40978dcd01d221ec5068aa50a6e3d8c2ce8b2090f73b7401a89fa8b570f8487290730fce0e5c73c8059044a2e440fc80991ffe1cec18a89d514561f7452587a106ce0e7c1ce800f070a0e3c1f383e50ee21dbc06583610b56213c4288c5d14ee245c6e6851f141a14dc02186a910f601d425380730bba170c0aa85790a4206840c1487b801e20e4411881f10b624440a885af0146176c40c84970426119420d8a3c8a3f317448b885511be128476e892114fa16742bc866d0cfa411428f8a3c8b5728ac7ff8129025e03a42d58a0d154a14dc03a90b28b5728ac2508035104631ec4888213147a1a7c28f863d0ab216ac36385af0de2254439647dd87c21f9c83987f720a216f42e1904b05c63b1a39dc39707c21f9c872907320b20dec1be8e7904ee09bc0aa847300e600f644281750079110e3ee86571e3a29145e58a0c87370df40aa837b04de01cc82c904b05c612c443d43998396222448c882910ae22040658361013225e20fcc89114f207e418a90e083f329e43b88765149e032c1b08295072e0f844ea8399073a0e7c1cd89e9065a0c7418d800d0f4e258c4b7896d07ce41cc495888b105624645a68c8f0fce00c4106800f01e628ac07480590cb228d40fc880f05de0aa439d826883f303cc14a87ef0fda16743788f63104631ec55288c1042607e476e8443147a292c32fcdb3148919665d185b70fea149c29085310bda17dc21d81870cb2197c7874a79949e29e40658797149e0d8414a839707ce1e9c4b7882b186129e61f087e713aa0e6c079839913d20e7c1ce80cb06c20a541cb809907c22aa451a81cb0f4e25bc4b2896d20e6222c4158a7712320dec1be8e7904ee09bc5a68155001e30cc039820d00ea208c7b7891114f2292a1cdc0cb06c20a541cd4aa993aa0e644f4839707c241cc1bd837d1cf209dc137815514c601646198073154312bc176895c94fb1cbc2ed86f11a6d29e60978dcd154a16bc76e49fb9aba16ba4f0c61f0ee50dd607983748d831b0416287148b2f26a42cb8a3486cf28ac51a8367149d25e641e890d1b9a04bc2d785db1dba2a9400984e90ea61d5c24a48918f924382442c057172a3b1c243895c85eb12c417a8c34807b014c01e8b95044a2214610487b85222a823eec7f91d4d0ce60c783388e4730f474d860e8caf1aa47ab462f8d1632aa221c6570ca2110c21844db85ce340a24dc79718451236360820683f71d2c0fd833686eb1dec79743678ff22e8a1adce290c5d08ee11d820a86ab0adc3ed43218f9640b20ddc18503020174029849a81330e3c870832100aa1ddc1b387a712ca29dc4b7888b12c625dc43d85cb07c206ec5b780cb0fce28f427580992096163c0ad87cd06aa0e5c1d09059062a27521aac559019625dc3ee8e0d185a38ec6fd8e03081616243058f171205026653b85cb019613ac14e82ef1d8e003418e8157183202643ee839720b20de41ad8d4c81330a741778ec7001a02640658a770b3a37c41aa820d05423dbc13b84db08e50d5653b80cb10ca0c943ad8307185a37ec2058ca88643)))) (q (q (ReplayFast.packedGroup 6 0x2d7c5224cd99dc62912519ca331489228e32388a295872b0c5224cd1a2062912661cda7148929a65348a4493a3191c4e8444f8c8e113a4c5c98b14892cde59b8a4491ab23545224a31946229125e0cbc114892b8e5718a4493ff27fc522465b8cb6291265ed0af14892f9e5f38a449823304452248ab91562912658cfad14892c6658c8a449957411c5224baf975e2912652d08d1489197632e8a44824f049c5224ca39ada2912058c0b11489006e00d8a449927191c7724c839a86291263fcda914892d965b28a4498ef3dcc5224c739ee22912334c669148931be7538a4498db3ca45224c618c8e31da62ece53148931366d68a44989336645224c439a7a291231fc63f14892fd65fa8a4497fb2ff45224c15982a29125aecb5d148909261248a448487090c522423f847e291221bc43714891c2e3858a448e231c44522470f8e1e2912383c7071489186e30d8a448d0b1a1452247938f2629123ccc79914891e363c68a448d1f1a3c52246898d12291234ac69514891e6e3cd8a448d231a4452246878d0e2912346c68d14892a6e3238a9a8e2b191c38a424b8c8e092a335c66b148919963328a448cc7198c52246678cce2912330c66114891c4e32387129483191c52047098e12291230fc6470c3d186630c8a448c27184c522443d8c8e10f238cc6470e311aae32386aa8877191c21d4a6194c22912341c68314891a2e3458a4495a32b44522479f8c8e1e7a620c39707e530de17583f6917f10cc45f8238986b19ec397431f83920c7a618c0c71cf530861af80ef037a307260cca6307ea0bdc5a34c0d905a31a2605c2cb0e31301631284df10c52e760258109173a2d1428c44f389e613dc0a44bab903e2eac56e4bcb89423e245b385a30b0a176c76981b91e221bfc39741398a3204e45a24bb98a8a441a5dbc18107e2069c6744bab85ea373a5d1c2f511a52e7e78886ff0e552e7629c8ce297270fec1fa82f1168d2a8e18d83b91546302a5b7c3f507f60bf45a34b6b85f21ffc6a58797180e14647ef8b6296430ee483d4b038d2e2e4a57dc03f2001026611e809895cb134429784fa843b0a5410e4ac18a8e1eea459c7c315c906de07781b7025110a62148f5a8fbb1e3c60644458fba3612009c58306be1df406287a712c625bc4b2896d12ee20ac53b8919025e04a45858dcd18fa176455e844500f603bc0098477081e22d44598837102616bc1d88e20957b160c6304ab586be1e9a488c3fb07ea0f0c67444f191d22442072c4d309e20392557c059186d2aa67ff87fb0fdd2a8e11e8c8c90f721ec0c140e58eda0392358c6b112a92a86025869504c92a263508afa82cf15c40b34a7d81e6032c181829511ca23bc54388f1111620ac843833719aa0c94095812906720ad40088077154a01ac2178875155929ee14a83050f86255253cc68f1b4e22b2538c4d90206148a531c3fb07e607ac5a346a38d462daa52ac3e114aa3fa42a3912b0f7529561f08fd314322e3417c86a51fc60fcc1fd85190596339a07dc3370666065c07d4a478262029473049fb89121a845fd873293f308bc3e849ed83fe196a4f0c31704150b063c088f112ee0b024e1c3ab11f926be3e18e2492f300d40e4812c92a3030c8104925841a085c5898268819303246b84921898a2abc42a4911922e2af2458c7cb190522be3c689f8915312dc3a248a78f961dca448c61317fa29545fd82211fe922162d1850e90f73da4137907090db1a746244855818a408213dc27b06f5214629d878f1ded209628787d71d75204680f87f99512316a3fbc2950cf60d943d247e98a5a3b2a3eec92518791d0626287410b52234c53a88bd01ea10cc2864741898a382428480f5135d1cee285850901ee363a37fc7d90fbe0abc76146eb8d3621b20e6c295080619fc3d4882512ca03040698b2f039a343a30ec0210c391a4e12187408cb32e044fe46578342044a1e7c3cf077218be52985e580aa27f22d5c1991089001e0f68519000d14963bd842f0cf2194a1f3c77907ce237228fc47d0c5513be27790428a23164482444cb80b200bc6a88277053d110e3708cd888833d6c2ce84299a163a0a1f2c3191a650e760078a1c87331a9c11384171a310dfe2ce850e86c33a94652435398e63b7204cc22104c1003e04c800f14a50bd610d8f7485b325bc4b2896d105629dc48c8810801f0d8400741f9861642a2007c89107c2003c3f341cd8b0215ec271835a839738b4207400f801e438207ec7a9151e42a2072d07f0c85003e1f09073052a003c3d081f90232039451a87a70396258c4b78a871162222c4159085200e0b3c07480fd0f2e0c541e78bab1a360d4c82c8e7908e63b1c1cd8dbb101e1fb207ec0cb03f227543e88c79045e08345cf40e587c241cc0728315079e2eac68d8bb920b239e4531847300a62a82072c3e120e6032c14a800f03f213744ea82d90f4e2e941e983d10232258c4b78a871116421c3e88c79145608bc10685b7219a39a407e81cd01c90b6600783e113aa41cc14a81f9105a39e411280591722211484387d101d228ac11787950cb239a43b881c681fb01cc53182ed01f90b565438a7a85a706140438180838f2a8c039403d81e6291a007c2d5149e2dbc870838f13520a74065829514961f240fc811906fe28d40e5803d13aa291c07480f31456003c35486ff0a6e) (ReplayFast.packedGroup 6 0x2b246d54e258d5215243dd4e2199d607c44884e1d87e60fd40ee8ce897c70bbc5f14e15950e258c5fc4e0d86be2fe26acc5310bf534ae3e487ef06f634ac3f84d2983ba07c40394c6b9a521f6247fc58b102623fa5c7c4b90c0529565c7871b14a92e3e5c783971c192e3e4c48f35143e201435282c70f7631ac2a4853714222ba4402871b171d31ae40286a50f7635644ce8c6b0f1e154c707c1e920d9356640289890e362fcc6358b8f0f1e284401e81b520d917d625c85f51ab138364028f6c9bbf1a9c6ef4e0b8092098a6f7c2e70e892e4e5c983f303e22d1a6c8c93f0e052bfe57f8d9085a71f340ad82d2808f04240f781471a4a011c6758f4e845b12cc3468531086e370c6f7860508c633bc1164dc3901207c40ee8dc29a1f336c7f34c7789a21e6421b8d0f0d1a31da704c1bd15b9378629f87b695031e642688de0806710bc25088cb11c23bf4286850f006613342d28a809c071bc43304df980ee074254ac0cb152937de25686048b9f104c2e74df599c240a462784389be3128437b8f0705161cba6c0c75f0ed63602071c16901c515d625a845c8adb15b486945738ae615d43b946f98df20b443974def886e14c422d46918f1a1a4263bc4b30a7a16c421b8c7721d10a5e26882969bcf1a1c3098bb29bc310dc6874ddf89661d1a6e8c61b047e36f26e4c5fb0c0a06940f88dc380e62f7c38587449ae3152c0f786048027070c00947878d1e35c2034c78700d123f63c188fc9b831dfc7af4ce78efe339a39dc7890e7529f61ab8a7c98ff1fec63f4bd7831e2f5a1b0c46d06c106563c1819491231a244484c298f0a30a24a8c35712a10f9e33983e6910b1e044424db38da23b8226dc06d09b5361e3538db296d3068c5b44d358a72361a554c1eb1a6928d63e78aa8935f1e0c4d748b38f0622ca406c357210d1a8e40286a2800f01bc00345b98d3616e206fc54501bd172e2e5880c9017172c40545518b9615422abc5cb0aad07ce2e581f28b37172c2cd45558b9615522a9c5cb0aa5203e2e5880e897b172c25e44c18b96130225dc5cb0975171e2e585c68b8b172c2e246038c0628d22fec5fd146918063008a348bff17fc51a45fb8bf628d2302c605146907b60f68a3483e307c451a41d783ae28d20edc1db146907760ee8a348b6316c451a458f8b1e28d22f8c5f1146916362c68a3483df07bc51a45298a5228d22fbc5f7146914d629a8a348a6314c451a454b8a9628d22f7c5ef1469178e2f18a348bd717ac51a45f58bea28d2257c4af146912e625c8a348be717cc51a45f98bf228d225ac4b5146912ce2598a348bc3178451a45df8bbe28d22f4c5e91469179e2f38a348b7716ec51a45b58b6a28d22d9c5b3146916de2db8a34895b12b451a45938b2628d23fec7fd146916562ca8a3483c7078c51a41e783ce28d2404c809146917b62f68a349007200c51a45418a8228d22a6c54d1469201e4038a349003200451a45338a6628d229fc53f146907a60f48a348a7b14f451a494d80e201b44a64dbf891e3a3a6dec799086e199a6ddc22707d515262a48a349b6f37244f444898a8a12226d9c2f91965217614e885d0eb92e8e02a8a5290fb0eac43e441f81c21da47ce8599083e13fa36bcba30dad2c9620b8545164924d63ff89349b5b336483e8c6c9b531fec1e283f895b7330c2528f5b15b602c43344c258a3209046128b449ab7356c5304da78d021e925b4c1a1033e2d5a169c2d316d206026d1c6a71f6d2cf63cd8e8a956b1de459e4a378efa2ad23a4c7490ea228da6cdc6f10cd5306e11f8aa096ff1a8460d4a6783d6299a49ac93507e607ac5bf4d9985f2298a6c9c69500962f025dcc54f16f11a4634887b895ab40a417c8cc519d629e243dc1e107f1122620b848917720884114843d001a134406b84fc85c3105c7258ad509fd0a4e1708a650526055443d4d8d83b22f7a6c3c43714e12c2658487a89b0714ac5ae49d999ce27626c0cceb19f935f63b187710a3207ac1e08cfc93f715144fd4d798a32051a65dc3b10df632ec3e84d77825e04ac0e08c7a9ae7359c5dd823901d637d2536ca6d18f135c6814879b198629841a780311b7935b65a3837c9ac30be46ef83f3078214626adca79008a33aa6accceb07f12dae1e28b6a9aa30a3c144872a9a9f0fb46748d49820a0d22673c92b0dee19d42178f0319cd350e37b829506b226bc57fcd2915fd27e61cb89f8925b42b44964d3f848601ca069cca701a638a269ec3871375325601a8c9495971e3c2968f5b1a162b2a69bcb9314c60764532423b863609e411d4d3585ee1fca50bc00b04e60a7450b4d3399d20fc2696c4d10f321dca1aac3550fa134ae36087929a4b393c0848d249a4f184c34286409a3708fc33241918b4e06442ec4d158a8613f263fc8050f6231fa687c52b0a3934360618e9098971e7462581090a6a4432681c6a7096e3d72673c42f0cf21bdc56780e921f20f6a62ccf470a45302e1068c588c8f191c6054a458c8e368a360c6470d8122464488a4496372c6c52246938d2629124f6c9ed148922be4578a4487d70fac5224aa19542291253cca7914891876323861c99cb3434522485990b2291243ec87d14890cc61988a4499c73f3c522488d911a2912456c8ad148933867a58a4486bb0d745224425884a29121f4c64707d1095e323825696bf)) (q (ReplayFast.packedGroup 6 0x24d467583c3008a097c134823d06820d0c34d873d027e1fcc0118afd0876154400680ab201a312c238861f0ad915d62ba82f91b4515d6102833b05ee2d8c3d0880a86771e8409c83f1078a202a18bca1f152e26544d54205840a0c5c12f8c2506760fc2257ca4b14a628346738a2a88f742c450e4317862a0c5a1a8c02b1c9d0c5e175902f137d08163b2820504a60d42102c04519d630941f8417fa05228cc0bf825f007e01147278c5c82ff28cc0bf804504ba330c62e417f841a40a43cd8317115a04341cb83c502fe087c30d89ed0de20a545e086b30cda2d7c59e8205149e28f41c58a52888b1e8c5378d8487171e8c4b189770fb61d243e18f8082ff40a418b810d115a0f1414a879b069e04041cb847b03d601bc5e086b30cda2d7c1068a331ab62cf46c9893d001a00a4012822512ba052424b84af0de21c5c23784710976307c2a085eb02fe0e2c22287a312c625ac4bb88df0e5215d451f912313c515d614a85750da21f6c3e189ac888b282c51d8a29143626f422289a68aeb26ac5078a2d143e2704222c0d108890e2e4f389bb07162692257c1eb02922f043598a331ab640a43cd8d930cb612bc25d85f3122112be3b68485095e13fc2a84317862e0c6423d81eb0aea0cf409f8607805200322bac47b03d628cc1f8447b946640a43cd8c5d19d61dbc3b88319062e262c49e8105021201cc32d86930de211ec1f842059466356c6c9820488f704240748bc10d6619b45af8a331ab62cf46c981ef03c204c409c84fd08f608161028a4888f70a5423d87a312c625944b6896b11e225dc53b891911be15d47d389aa8aeb15d44ce8a01179628422bacfd7133e280c61d8a2288f729444d38a0b13d2286c51487c30b46160c2508aea840b282423d82950f46259453b896312ee1e6c8148b3d1466279c2ba8a27136222b462e834f072e0f140228101149a097c3e18daf0fb61bc4182865b0c0e08144aa800d098a00a450c854114cd26c659e89e7146640a418c8317001a00fc12f82251a7915d6814810d0212313c2ba831719a22d1459b8a19001a28e46928e310a6a30ec4d24575821a042459b90fe88f7281c33c83a399c22d7c5f58ae319a222b421c804505960e8a023c04b1b26011c611843d0aea33aa14cc5010532023c0a442e18d420b820f6c47f08f6111a0edc1ed03b601ca3e4c7c901aa39dc5d283d107a6077c68449439aea36f45f3822f01d23272482c30306b21df460648378a7a1c0e25986048c9b11b42568601036217222d4ce151acd14964048f6c8a0b429446c447d9012419223ccdc30c010e862d4850a8657152c67642e983de41720afc15f06f10a4e259873e80d726944dd829313cd00de1958037074227f4035811906b21df43d3896312da24644b7888b12ee24ac47883b10766168c0da81e10a32176423c85db135215f4282820d08fa292c174864d080a368c506842f0a4a0cb4442464d94960834174868f0486098223ec5a3094e11f4324cec31c890cae01b83a1065627f21ebc07f039e1762195c3970f9e1e8407ac0f50e36202c1fa40f5a0ce292a035c3590efa1e9c4b18a8712da24644b7882b111625dc4788965006e0ec41d985a30a061e844c880f3114a254418f8c9d0a16143c50e806b09861d4c43a89431c8a0cac326843f0aaa03d427d80b7155a2d3207ac579216e03d4356870286eb0d7c1ba432b91e2168c079831f0a1e168c478832b12562a1c1d883b31b1e1014324864d07ad20be45289908fa70b9428c47ab8302008c0c1473b847e0032054c0a91361192e1148b7e80ff01fc2ec4505a13231e224fc22f065a3ab4332447d8dea3c446bd84790baa16140e7432b8eb60cac28543d787ae0cda202c97711e2168c3ab84050a110f5e28283d6880b1d443258e44806f0d6401b40f7809615140a440f58d0243ec5b340378efa315c57485a30efa2a1c478897714b62e5c3ef8bc301ee1d4c3e087bf0de20ccc3d38509045e0adc4b6842d0c9a232c48c8665093e19b42ea80f5106e01ac39d8ec3105e21d423e844d006e000411c40f58b461df44bb8b970f4e25b448c87c1150e23c43ef87bf14b603dc5e18333056e1d4c284864d093e17542ed822f0de210b4332866d119603d43d58f63038a113423e881d11a624142c584e3080a2fbc40c407f80fe17523d5c0650b461eac4b1896d12d623c44bb891911be2e5c3ef87d30ea61f043df8509093e10cc2ea88bb117a23e449f84810e621c0a72dc80903de0fe23e9c5a30fa5388617c8e2110120fca710c8091c4137e60948df90255395640e890c9637201458d4af790122bda59ed029167929a63728a689ca70bac34f82270542098454d8c4c9727201c5c94e4d863a35b40ae8072993b0a5464e4e4b81962d32145c72f05161ca2721c6a116a533ee3ce8ceb19f6409a2fac8090be90aee15d824a9c83202472144658d4e12cc2324b7184862dc2108c6d50d9a0842715c67f080618ac83486311c561d5c3068015017e1394410857f0b0e2362639c68f205231ca067ca77165e139427684c70992033c2708211842229d271fca77165e38fa085c10101aa378c08580728907118c241846096bf2b8c0808b5e816b19e4614842f0169079e0f380728c7718ec241873e9c7b2d1c1bd4e3999d60fca719c07500d137062d18dc09c5b03d42864ac99762) (q (ReplayFast.packedGroup 6 0xe244d2438b8ef21bdc1c542ff947e28e417f89e289232f6451f8a391592278a22ac1eb07e1114667584c1001a121464b8c2284a305fc5ce843d0a8a117458681ef096a33ac22a85ef192e094219ec3c50f2e0946611800c80c72c342a286a10d4e2e74027825104b619b41fe893d1c9e11442088201043e0cf403183c50935018e0998b9d02fe1de4027820d00c607ac28c8d8119d60b34378837b167e28fc51189e30f86209c722406381ee03740318aa901550fa61f489b4867b05fc0f7833d1efe13cc06e86050bfa018c40085c9155211c467580730e260b3206fc43d005a00a411280df1422286450a89b3203e2cbc4b28cb681bf151406f833d14ce117424284c0889f013c128825b02661e840bf8a0d089e15d4248822900520094355856d16d6042450f8a111b8207bc72d814919d617d43f94491809e04cc128825b0f4205fc0068203043e088408686ab14222dac50f8dc103de396c4048ceb075212e42488aa88aeb04cc0bf83190202313c1a48ba714220e5c1dc8a1f13ba37043e18e21145e2862227c25d089e15d4006813302fe1e8402782210d562dac5294575889e05fc21d8f8d141a28ac12e85750a820cf406e85eb0019187e0f78e5b10122e3c67545eb83de013c12d81330f4205fc10f82210d56396c4048ceb0972348c3024575826637040bf444f941a013c014856d067a04cc3d0817f009e08a43558b6b14a605fc09981191b8231921f4c38713bd0cf60f785410291097608080d70ad904ee5a28d78826704ec12e8133141909763c8804f02fe012c5ce86a9193221b42a7843d13dd04ee0998a0b04ba078409d80dd01ed04ee12e804f02763ea451d817f0c1204cc5058b9d1452286c262833d152e07fc10f8d87137a292480f891f07d20f141dc8a5114f627a21f4c17f009e04ec7d48a3b04ba286c19e8a97043e26f40998a0b03fe361c524901f123e23c45ce8a29098a228c5a083e9184603a47d8850a867b09740f0817f009e04ec7d48a3b0266282c5ce8a29009615b4195810519d241ec67583c5067a0d041a28cc514a22adc524425d934e409409d81331416013c12e893d001a113c014854507da3cb4811444f809e04ec12e800d044a26f41dc89a71f5228ec0998a0b173a28a4025817f143633d42b683e9089e265452888eb16d629fc80f8a488adb2d1428c813e889f04cc5058b9d1452286c262817f114603a41f485a3132a3a6c28543e983de15b212ec3150772013c09d8201181e2d0209dc1331416012c0808b450a3204fc06a80a7134e0e244f483b916ad04ce09981090f3a2d845a2824f16a227a428c8147027e14ec54b8d688267293c1f48101009e3ea41f48105026604e409d825d02fe33a46d4844f0a9a151c074804f041a28ac30f85eb085e33546a28da084bb33a440289db06820fe2099c3e9020a10fc027820d02fe04cc2ba81ef1afa1464098824104ba1e4477b89db15e205e43fd8a2b0c3e40ec2f5461f947e369451c425d826615d428c8b3503d633ac1f481311afa07840f78101009e08340bf8a29134e097467e8c231c9e24f411484fd0c3e28ea12ec42f087e1e5c7d88a51175a369450d8a490d3605e2099c3e9020210fc027820d02fe007c022825d026633ac5b98e4f1452003467e82210ec628ec808861fa076286a2bac04f029200a41f4810519d2040421f817f0c3e193432d800d0aea2df232dc04f02922dcc128909113d23c1454b821f1f6919360a483e9020a33a46a58f3302fe013c01480b707d20404514800d14a2087c11085a3137a28ec3918a1b01ba39f230fc14907d20414674856d06820d141338e21009e00a41f48101087e05fc2ba88070f6d15d600682210d550fa65a28519049e051c0278b450a3224cc1f48a290aea150450d804f168a1464127813f0052393c5d38a51016e05fc1dc89e91c4229244cc8ec5147515d61f4804f168a1464127813f087e154426e891d01ba2e2c88843e9849e0fa42a6424f809e093c0228ceb06910fa65a28519027e0fa44028d6087d3013c5a285190aea0fa22f5d12f143d15d63fd8da904b637121f4c79116f627a45a8817f087e2a5c1c483e91355124603184910c9912be025854b028d013e02789110fa6309222ac3f91efe33a2129c2f707e108161a083f0809f013c10282410a3211540a3804504a602aa22ac2050482146408283411a650fb628c8a6717ee050a102cd4f184a097c09ac045015733ac1f8404f87da012c0278d4f04bd013e05583ed16022bd40bf854f173a228c2a5804b02720814120823d095e04040828135001a01cc80e8455005e013c0288b89134d12be11e84c502fe2e9c09f8a51152e269c4ca88e5080a29ec4f48d5517110fb605584af19d60ee41f6804513d2097c134823d06821ec468e8d68895f04e4257856d820a34ca257c2051e9e12bc055813902fe0d345d3879114a2282c5148da520ce2922257c0ab0a9a293a12ac0451f2102ae09c817f0ef202ac29a88011012152c12a83f119d60114134866d06750d0e5138a2d1b56277a12ac0ab0a82152c40488010a6a04e41028ce905ee353c1f6810519fa0954129813f0ec20d0c87b9038868705fc3bc8a4106771e8c257896281571e8409c82050aea02ac67482f71a9e041467d823d04a604fc48e855081570cec2ba817f0f4204e410282f920ce) (ReplayFast.packedGroup 6 0x293a0f3c5291385075e0eb81e6812b025425e464d85ae2f522cfc67b0c3d09661108258892b150c62f4283852a1bdc5e7901f0c12297433782d705a20a0c48f89291246127449589770972252c77c86ff1d8612542cf86f70862230445e864d17621cac040849d10460ecc764464d8d961b4c6018eb911a5190e36987288c6f4024683898e892313fc24885008c6b090c12f463187562b2230fc2170c61181e3e1887c8beb3ad425545f39b9a29d21f1c67f0f5225945978a7707c512ae68b896514ee032c180449189a2155213dc7cb063609ea1b6c90b03860c0c3be8a590ae63b742be84910b5d062e0e1858301960c0c1af8ac712c625bc4b2896d12d6004c4418a870972222c4158a771232237c61882131616373483a84ab0bba384440c8627094e32ec40f409f94ea2364051886106da027c0c581508bd7298c3e98c188ba30eec1be45c98cea25dc54386f70efa2bfc3aa83db066a35943ef45c5848632ca25cc1bd076612e22bac54b03de05222b9c35f03862c9a2b6ca8f146d06ae2b881ab0b8907164988423120106e639881c503720b6a2a8c4d10f322d0a279c4d10a5213ea26dca21102a2f3443c8b4c897303bc0ca85a7033909160078244896f14f444844a986b21df409f80e9105a211224dc72905620b6a248ce291085116601a8c7a88ab2ab4439881e88a3185c18d8772889f184c32086430d061bb2215cabf12e9105636386370c6a380c39443ed856a08e2166c70b05990cee395833b0e510fa66028f9684cb1a8402584af1a6209921e0c07d11b50e2e259854b0c050c3e18785d0869b20241a2c1ef07f50d0e5838c38868340a434a8b1c867b20246ef433b81020b6a18bc79b205233441a542ff915a32241a542df845e351c814425d8c9e194c15b823684b71a546e842598c2e390a128c5a10f8227ac830807f0322073a127c619114d08f62a18690840b1a145b242038a7e1eca100c3c5146a1fc43b587c50e2a0b241a541ff8a9222320d3c8091a520fe20bfc4b709b504ee3b8876309aa134432b834c827300646404137877240ba09ac3151d1604c6646895a821b1d143a386b70c8d042e0d38576821300b466941058c321b1207cc5730aed037e0158148813706d476e40079456001c02389fc800f1e740848b51000e2e044cb809b224e0032003c38f0f3a042461383cd204601cc02284a9052a001c09f89a90f3a042420a40ab8a9a43cc3db409b8632043426c82410215018e16f9124809f00fc6824047809e011c12c824f026e04d2023c04f01be011c084879d189e15b45a88606808f013c055813b020203e430380f9015604ec080804f008e08a40064047815605240f080f90266018c023813b020203a406f817f009e08340828d8716d60034112809b133e0e4c4da4105815605240f081b5009e04ec08080f9127a04cc031804702fe10f406f825b19d2099c33687790f421aac22e84970f4625b448c91150bb903e602380ab02fe10f406f825b19d2099c03184dd009e002410082030442041435380f907da299c1e0900f059a1c4c237842b0982117207cc0df04b633a413381050d4e013c110821f0266018c02380ab02760404074866d09ba05fc3bc820d026233d41f88b21072e0f1455a82ff01f21e8c1c58963144e23c47eb4105809e0884100813300c6011c055813b01d2037c12d8ce904ce19b40bf87790f4208343558b6b020a1cdc3d1896312ca23c453b8b2f0272052405b81ff19aa3f5c80a41ff944630fc50141398a320fbc166410581be096c6748267009e08840bf81330f423584355409b820a370404d4105941e266c7eb8e9b1329011e05580df04b633a413381330f42013c0bf81ef020a088402386ab16d6187c72d88090b92159467584b90c09011e06f825b19d2013c05581ef029204ec080806309ba041467a8b21043e0fa4099806301be096c674826703de052409d80b70cda05fc3bc87a312ca29dc59183fd008e0d141f84105809e02ac0f78149005204ec080800c8157037c12d8ce904ce19b4099817f0ef20414055831902022e9c09c81ff0a960cea0ffc13901be0414055810106920ee41cb856d01aa096c18c8ba719d2099c336813300c613740bf87790f46126c4b1896512ee29dc1a18bdb062d04e606f806309ba04cc3d08138820b037c03184dd02661e8408281399b0e15447104105809e088410f813901be096c67482670cda04cc0bf87790f421aac2a583f1072e0f141dc82ff156a1e8c4b18977068603e46d78bdb13cd02ae09c80df04b633a4133813300c613740bf87a1009e00340558229020a11642a884b90d55037e0278241049a146410280de820b00944ae40df847a15b406f8a9707723c1206fc04f04821464463406380c62cd428c81ff04a2037c00681010ada03544ce825d020a0d2212ec3b907122772082c8c7009d037e0318251166a146409987a1009e05fc114802d005200942b683ed020a04246748073087a099c4ae8341180e17cc2a88d0301bd09460ff8b350a32013c12880290ada0414674820504cd07fe02781ff16fa33a412dc3c31a91094612e800c80c705fc099804f0cda096c2278b9d0d4e1a8421e80df143a1514586806308ba125c128833d08a2003453380dd0266013c106817f043e11541cb83b9156a124417f849b0da20e2c4e0449b93ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fa4b0c28112c126ce65089be93633c244df49ad9e8a26fa103c281040d26ae54c89be934f35344df49a59aa626fa4d0ca65137d267e66489be933b0a04604499b9a7226fa171c2e3137d266666089be932f2e844df498b96da26fa496cb0f137d014e02989be80a301444df427184e226fa14dc29b137d09b613689be84ef09dc4df46ed85021bb2370c6e1137d1bbe14086ee80b301644df427384e626fa175c2eb137d0186140806084fb0a0413e42a3854626fa152c2a5137d017602e89be80af015c4df46e98dd226fa150c2a1137d0aa615489be8dbf1b7c4df46e78dce26fa112c225137d087e10f89be85db0bb44df42ef85de26fa178c2f1137d02ee05d8cae86870d0c68b485b872e38cc5a3418b806e062a32ec40b14e9027e06587530f7e13a46fd8019013d02c633380b10cb916ae1ac89f28ac724b47ea44939f763f5214fc07103b2355a137c26f137d04e62c185a30271008e14f87d1193a0e5c07490a11aa607ac249803f00460512233c25f04c2012c35542b9856e0ae43e841cb833616aa0b5c29f137d05363cc8d35086e1a5412d8be90019027600389c480ff131c2d087c108ce1ddc43d87a30df6258c4b2896d12ee158c53b89190322229c6e686911f1e01fc2ec881f116e216c00b816b013a20640e5814c8db7204c49c86da91b31efc70f485d90ba26fa426c4c7144a213446c4981828e02940a4485d8b2a21724bece41137d243e3b6890f1649257687685da926b14641fc4933950e25dc6b387db045e366a435c86b0a11111633d844491eb0c2c4aa4741860619ec5ee896f1116333c4b28b2f12c623c414a8dcf134227cc316860d0e810c5e1a0831691e71a0414a89d88dc712cc3468dc28c771a0c371863a8dcb1b944df48e192021dca46ecab3137d0ac639882b10e51236e3bc8b74918f12cc463487b98d61e8a113c69b1751067635082271f6d057e1de815e832b25dc54385a7076638bc0ca8bd7033921562c788da9093295450c4203900e080a417ca3f00aa27d23c0c78d0f691cf626280f31ade31a2327c4b31ae1088e11189be8c9303cc06588488c37186c0064553941a2c6c52584a10a0610e421285a30f9e006c87389d50f4213742628cd9147a19f42018ed50af2160c4d4864914ee30f405b855303c23cc439e455389ba154c327473d83c2378c09f8031007e113400688c312ee3fec4f48b47068d19262c189a911e623145e3882f089a03a40f08a9721a9109e17c83a9132213741418a0d0906168c3e7801b085e183c47988f7165e235c3248a3d1506095c3b08c61175a109c04789a917e21d14323887a8c9323745468da089071acc3528da514950ea626e85a30506283400d89d50a060464452855311ee2bbc78987bb11ae28f45258c5b0d650a0e281801b21ce27543548b8d0f7626444e6854301e6287414185a3178e23ec415889710aa2eec6db89a885071aa47ff87b481bf140c21e801b13aa0f8440288070ff63fa45298da50b46283406f80ed1322273407981330582287442785431932440420b87630062321c68a413395d20ec41d980f30b461bdc45282c111ea213c489897d1bfa0c7c32440ed8d52153c642804b0826118c26081eb1cbe40f453340df941a1aa451e80ed143a04cc2a7804b01be08062318483098104ce00d89d5132227343c08ab913d103b6506801b0a0603b44c889cd050503b62a186a9190a012c2088463098207ac72f80d714cd006e076801b07521a943548a4b141a04cc40387fb1b4a294a099c3a90d5228343528a4b0d3e28f43d08133132203b44d48ddd143a006c3c88de11b4a294c100859d0e7a1dac5f2473d878a2e9c569834a87531e441f083a91fd21ed21d4c0ed13521e84099899100361e443da88070ff6070c52985a31b4a283464d8a1d0b0604e6566899481db1e8409989910f220f8480589e912661e141d4873d100e3fa452987c30b4636946ea8a0d130625ec4c086a9139a326c44588e1123228745e38dfd098a03b453b8305019630b443183251b9a04e2499c791201627a42818fcd1265219e30488671ba924ce1d487a102661e44359902919860d2c6dc8267069e0fbc6758faf010a05f23c0c7810c4e27523c0c791167a0c5455b46278196168c262878115d203cc452830314fa362c1d98e9511ee23d419284e91bf63ad46e681c911be25f43138b9e850728343548a3d07c2150c11e8f5b16f21eec51589d5100e2ae457480f30b460ecc1d882c1109e244c18f883911363434141839492531bc448ec74520de023e25e90db00de023c475cb7d0495236e2cb8472919335ec39445a58b4a3802463c1db0c05229e830807f10711ece3c785330f65228e68c89be9123371c4df488d9bea40a4658487d8d6e1982010c69f05d6235411382690042328a43cce53137d21860e180c5157a391c09448339e7631ba019c42f119632543c28f3f01e608cc11a803285e70bcc4df482d8f4204ca413c5c708da159414b40df88c62ca4230809301bd1f4e1e8837a8eab2014865473d8ff630047cc47378c12100c20486f283cf13440f346579192235c32b47158a522ac2389c6cd0daa23e2349c6930bb9157e2af855d0ba91b162d08eb88d27156c2ed46918af61392289c2b90a25196e15a82368caf09745e2883310e9033e36a86cd0cfe100c067464fa1ae) (ReplayFast.packedGroup 6 0x173442941178a0620442a940ed81da28f400a85471622153c26e8dad008e1a7c12b81170f6a40e47f785eb205d045e29d80df145503b63d080150a6603b4417869d171a172c4368dd718da2efc3b1879116b6095c02584630bde17e42f384b5022e12ba076c5331fc214cc51e801510da375c3c88b5b01d9209e02289811cbd14ce3d08a5300aa27f451e853314a60054525854709ba36b45068da510a228aa408d03314191f9e6b1838106f206b472b4547943a294c3d0805513fa294c00a8a4b0fce32f42a38b8d05d626dc50683fb145636940f74547997a151c40380df1456214479b8acb0852041c41347e7997a0054525881101be1f9c42eca2b1e6e2832408ccbd002a292c4db8ac1171a28ac73188111419214e5c68a0c8fcf201c06f84a1145629744288a3c857b439415e87e68ebb005452540dd81ba26a22cac9a91fea1d7215ec595053a21743ae8ff501c201644f3850103ae00b415e44cb81c2132a424c1b7055a35dc68f8aa486db0d6451b896f11160c0c192882b038604bc0088d0d01d62544610896d1232258c109884905ea205440d890b06da20c44ae84a7007121266108359146e25bc4458303064a25ac46f896514ee20ac4b18a8710670a5461885f51d6a084c156880518f620b6552812a900b072468f8c8e9007072468f812e8837106c51847dd882e27ec06b84d51d091a5e3cc86968f170fc41cb8b47008a12a23c0c5191301001e67084390a06001c44647758b2a26a2115c0591a2208aa3a7c0d11b991c0e29e86e30e0507a60f489a88e4726445158c5513d10bc61cb83bf168e0fbc422880b01d20bc2156c2b90e560ab415787d08d4b32ec16d8730882b202469489aa85e315043a7428b87fa25ac46f896d1196365420a416189420a2a00dc809003614920aece1704e60c6c4588e3d05e20a8202bc31d06f60df4137816102ba01cc4d38a0100ae0aa2351c4d11b050676175819c8d2f096c69a800c8d1709bc621464f9012193a055c78b0155195e5ad8c930f71191e1758a148c3b1a7c4038e2518de2bb46e28aef0ec214fc6338d6b001218722a4c78d0c2631b45688c7f10fa3132299c80715dd109e429812e87530be43c342c78e0e2bda141c901070504f6294858d052d04363cd8c72811f0c0c4ea401b968e07c45b74015802a023c0868a0c802b04f44fe88051e260a0c047871b027a27f440280150a7e14cc42482c70036264451589d5018a30f447288f11065006e0478533027a27f400d8a2a858f04f44fe808f1c1e26a2141c08f021a1c6c09e89fd100a005458d8a3d0d2e3c6c58187dd0f761d843ba8fff0a7e26b44248991141a27545158f3b085e03cc16388fb1056225c0658649108a04a401a83b307620e4c0e8410d827a15244fe408f8e3604f44fe808f1092195c1418b1b100a28f43ee84271455023e09e89fd05062c6c32b8805002a3cd45738991147a28ac34b8f1b16061eec3b089d50a8631840798a0d085e221416382f9011e23ec086882b112e21140da8979025232747038739017236d2141c13d13fa0ea452a8b1b0c12201457386470cae28ac35282f91e320a0c2d189d5141a19cc4948c708753191c32b813d13fa201435283a91eaa28aa323c015132118be86489e8827b3cd43d08ba2802b3cd43d080150d2e04f44fe80551ffe18ba09ec0150d2e3cd440286a316362c0c3dd87b50a9a1d8463082f9011e04343a28519027a2ef200ac6a5002a0c9c79a87a10e36195c02a89fd100a1a8c78982f9158221242a6868b126a191c2a98a1a8c8f146417c88eb021a011425e846f0c8e41ba345c8051e26153417c86a30d4a0054193868b07f204f45b88bbd12391a2e4028f130a9a0be435186a5002a0c9c165891d0f01195e79a8a528623223c6b34015802a200c2a68f12802b00541888f350d161e34317cb110f710c4658d801582323cd438d862f13d2287c40286a3105a275c4e889cf138e1f0c30486731e26151c29d88491396100c26285a3085e1734307872310d6005447b83110cad287e872862f9e6a1e8431788051b31286e515853b218512c6258859a873b0e744c8427184e201ca2e6cda1124e232c48f88f1080610bc81d84c50c1e153422385cd179123ae4758266821b04341fc4a0f86ca0b1c52744f789ee00ac77540fd8efa0d7c07e40bf899202fc273475585d60fea278c4f119fd1cde2058736857b0b0c15e816a8a9315243aa42d385a6283a4dfc9c10c79113e245848f09f1008e01189be844f089c4df419d833a26fa010c021137d013e02789be85030a04227406380c626fa50cc2811f69285e53489be8f931f244df4a15972626fa508cbe3137d283e63a89be941334dc4df4a03942e26fa500cb95137d27de6dd89be91ab23544df463f8c7e26fa4facc9f137d039607289be86bb0d744df49ef994a26fa4f6ccab137d22ae45589be93d730dc4df49e7955e26fa375c6eb137d1966140865887370e6c4df44cb899626fa4f1cb91137d112622489be8887110c4df45b98b7226fa1ccc399137d06ee0dd89be86430c844df49df9d8e26fa246c281091908ae11589be93bb34244df49db93ee26fa4ecce35137d197e32f89be853b0a744df49c59d4226fa4e1d04b137d270683f89be84eb09d44df49bda11226fa4ddcd2f137d0a4614889be936b39a44df4847908e)) (q (ReplayFast.packedGroup 6 0x56c4d4415582aa26a20bbc177135105660ac89a882af055c4d447198f9e202a1efc7cf07bd1c5e3e7879e8b8f1f3c2e347118f9e1c62387c7cf0e2d1c363fa8a528e131fac52946f38fde294a375c7ed14a51a463f88a528b7716ec52946499002294a31dc70f14a517062e08a5287a30f4452943d387a6294a1e4c3c914a50f1e1e38a5287ab0f5452945bd8b7a294a2e1c5c314a5189e3888a52877f0efc52943c5878a294a308c70d14a517d63848a528bdb1f9452945e38ffe294a2d9c79314a5167e3e38a528ac31f1452945498f2a294a288c79714a5132e2958aba85e3023417844b786b21d02258c2950be912ae0c888a6893f1d5c379448b86ae189a0cac783032911e63bf886683cf1e0c0f3432f865e127a234c77710f5107e1d889f087c7100c1f14405901211e21f2c675096d0af67d182bc87bb1e2439e43cd852a19221e5c29509550e6e3bf8404816b1e1405a438d8f5e31fa116cc770459088e34088e682bb088c0ae43778d0a15221b0c6130c750d1e2a588c6867b088c4df4321898e1a4209ac3b902690bbe368859e80d70bcc03542ed808e2a8a169c77916090a763bb8cb485231f3450241058f960412123c31b1405091617c833c84570bbc37541fb8eb207ea113c0471921077e34c824683af1b9411341c784522a220ddc79d07c9064e1228a1c811b2a4404641878ec6177c2f18e5c8203243c3ee40f58e5e1284506409383ae26a2048c5b314a5022e1c789a9071a0f84872829d01162a5c07a8091012604040c381bb202600ec2f64187853a055c0aa800d00e601641378546820303d45278055011a2e6c5d28193038d024e14e8a9700a601144cc81df05da05f404b815b090a11ca048c3e121ca0e3c4d4808b01ea0e3414e846f08e209dc19089db02aa0242045c38f13520e341f090e5053a0e7426e8b99030e003402c841f011642dc13b809300e201b40aa891b06f205f45d283dc81270e341f090e5073a13741c7808b216e09dc4d4829d1732061c048c00d00b2151a045c38d071e26a41f090e5053a0e745cc8187001a01644f38185033e08ac04580930122151c14e8b99030e003420f80590a2209dc1bb837308e6040414884ca84570a741ce8b99030e003402c818513ce067c2248072830f0c741694101873627d4619405b88de0d8201dc38d00b6438450e800f13220e3c4d4829d00762a5c122822b001a2794515885502020d1c1e583cd2236277202dca1d07c2305c1c6800f13220e3c4d490e114a61e8440780f517360a743e4846903262a5c006911b00b2089401f805b1a22061c017815b0e7e122c2cd446981ea0a743e48d2b03262a5c00683d3223601640be83730a8d00ee14e8a9701ea294c5cd87c90326003488d80590076061a171c295175611a441c8add102a131c2b08956857f184415f405180da28040288225055100ee88d80591a2205f403982e302b612c401d42a395360a8a0c9c26f0fa5053e0c9814e820b09dc08247fd8ffa294a2dbc5b714a51cfe50089de8af71dac645407f8af601fa1a6c2f906990cc61af8a370662258a04ac0950e7d223626985410b1a13ea442c187135108b6404822c83ff201c0ff46038a6216c4301470390121c0a229c4530e8521b68298a4a90d728ac42ac03713a9214e2f689a88b2316444d4476d8ec61db43e18932885716c42158576905f164c5ff47fb875623f23d5c26f1a5227aa279c0b701861dd42794781873a27f225bc67b0d0228f425b8a0c8c47005452745eb8b6235620fcc3ab03f1179e347873e822b068452384f30229033e53b8b2f019d172e6718d1b0f3210e2108c2190421076e0ed85351aad158e30586cd0c5914ce1ff8a7481eb0c6c18e80f5001902ae055808c8a2f0b941f840f58bd614cc06d80f50b9627f207ac5eb0a66145c3b280f50ed627f418d85630fea26743c040f58a66188c2f585e701ea27f22f6c16910a903d606d803f01ea04fc0a485ed176d1e064a68d328c47036c29985eb13fa172c1fa45eb871a158a28bc53301b60c7418a85168b97172c5a3405b8f5605f42b2805b0b35145e01f8149027e145c79345e78ac602342f387fb1f45179e06d8533011a179c18e83150ed61d943f7803f027e26dc79345e7974a172e1b890168ac7016406d853302fa0ddc6888547940208940b54533a23614cc0f08fa28a670164224c22513c50b4e22482d289d31344295902a84af02342a78f24819f033c71541178eae188c27440ed9462272a06fd0611b21023600a8a4b14a6095c2a380ed01be02343d0805513fa22bc08b85ca811b085c36886f70ac602347a9822f059e28343548cb281bf294c3d0805513fa095c2a380ed052a14cc304866f0dee179c06f86a91a16283440884a108061e3c5988a710d8e1b2436785eb006200fc226800d118623140fa897714ee2cbc3628ca70bf31c9453a45eb85d6011c2fc82250bd6097a2fcc2eb008e003410f89970bd72a6c15045e78a9e14ec40840df8f4201544fe87bb01be2be451545338f4201544fe85330b9b154c2e5ca2b0a76435a299c2eb0d66013c2a7804b19660d7412187810019118e14a81cb17ae3b7212bca530f4201544fe8257100e07bc3aa41e383c626a212bca530a9a1e8402a89fd100e1eec3598a530f4201544fe854d100e1eec33680ed0a8e085c3db878f1456) (ReplayFast.packedGroup 6 0x8342688ecb13c63eac4ba841100bd04c618a82410262408a17fc0b7149e0d6417f899101e61e9c4b7882b218e0fc217fc1ef07e103361cb83b9120a275205ec2950f4a2594597896f1116258c54387a1008e275463c80b7073a283405e81e1019a26941f883f520ce0e1c6748a4b0e3227a40aa8d8503021dd450e40cd852a1e944b18a8712de222c1ce8a0d008e275463c80b7060625b44658965165e25dc1cb84a9066a01140748b47028627a445989af019a073401b8a1d0a5e28aa066c5410a6a0d3450e8a2b1496100c62285070e3902f614a87a512c62a1c4b7888b073a283402389d518f225b448c8965165e0e2405e8393019a03444f482eb143a282417f816f016e011c4ea80371f163e4c515849906b614bc56c439d808e275463c80b70f42012c2ba8037145614e40a4814503c203a41c48393193a27a41178a091b0e1c621c8c05300b22d1c4dd800d063a055c6b6438b82ae00321c1c21705d6083450687a1052a1c643538261045e0e0c0ea83f1072e0f0c3e889d4870708bc5068bd102a6090c4ea86090ca600dc2184363860a0c0c1a3c9e9167a275217fc34d03de0bc41f842fd85d613442978a67053e01cc7b3863485cf0e9427e42b7818602dc1818609087e25b448c88cb12c60a5428182e71c0e00d417481c909463f1c34982b685d31dd429481e916762212173c5030606259459786090e4a258c5438069006a13cc4b688cb12c625dc14a89451f8e0ade2008842834f1e74023899107720c5467d8b7b20460bfc17b80e91496069c68681e507e108461088460852714a422742198a7a1da47ce859317c108461d28884836300340ab8180819f00545278621001e15e40d88a1d042217d43838777032627f442980cf048a2832067c67f019e2a72108c1b1143a00545278621001e15e410c8777032627f44048293141a0adc33f84030f52259453b8b2f09ca13b426384c90422138210cc1b1143a0054527800f0af21ff41498a0d0cfe100c11b8a2b0432167c2b08473090a179a0d8c775165a0e4400d89fc801f1c6c0d8800f10da270c17389fd03260e443ba42e785ce123c007880108e50b9e007871b10da188c4e183630d8e15e415b828387261dd2007c1b10b1a163c424800f101227f2007c00f036216342c788490aca27f414181ef07150a0e007858f0b1a188c1b186c70af20adc372839105d227f2007c58f0b1a188c1b186c70af2003c15b83930dc9003e2c68a1d001e264427b83630c4606c42bc858f018a12cc2b3856b0ad215943bb82e705961c2c16282830a62180c0da8f7710560e2409489e901d20e0c3b285208507031421e8a2b18a619c451e838908be0a0c4f442e786c606c42bc858f018a12cc23887111a52180c5158cff11de29f441583a913a906c63fe81b105ce184417e85650b1a0d1c1ce87fd05ce18440d882fd0aca0d1c2c68569096627f41e387f10c0628742bc8a2b13aa26441f3c4c514fa38ea17eccf705cf0b9c2c78e6f09ee06c2173c1b109661ff41f384cd0e8a0b9c17e8bdf0bbe16ec34842e78dbe06c425987fd05ce16ec34883d30cb1133635381b0878f34a41e385e087cf123c23941b183621b9438d886d0726163a0d8c62306c61b1c2bc81b1056f283451e8a1d0cfe100c71f89650f521d2c3a68e98846f1dec2628cad0f5108662db85490e1106c62c689c3147a123c37786b70d761ab43fe862306c61b1c38d8a0d036210ec304877910aa28ac1f38c29085e02d44f981f712c60adc382821911e224fc4398819046e133471648558b6e152438a48018d6e13da2f0c8090bc2200469443019322293c51e8a0d0f5203144b28a77060121260c983910dc9003e4c8800f13f91fd6694897c86c71fd400a86370fea0d341b145df87920f1c03943638c460d8c65c44f78d4e12cc4048af288cb152c025832b09ee11920d8c68f0b661c2437585df036237ba407c35913a9202e347902904c1200630886908feb38843fa47ff8ce22ad45ec47f5802a293c1b189fc8fe314441e286f2835f167c2b08472821706bc08547ef8eee1faa3f6c207133a198a0afc47100e209f40af47eb92ce1e9a3acc6a30eb22a023f2c2f90fb91f86238815b12c235b41c081e504fa37640c047dd83c20fea3e9c68d11511f3e17c8a7881a7034c31547c989a214a42a485b7099625d23e3c05303051f165358a770fc20c923d7c59d01d22eba3cfc05311090a4e34682928f2f150406e877509f51e5606e8ae48d0b1e34342887d04091e4e06c80e10019074611a81d08f131644595446181ba116e3ba85008093118422d80490981091e139824702b60e02285ca8719390a9e37b89af130625fc44b88d7054e2eea197c97711e20a5407985a3065e142c3788ea2889f13442278296865f23c454380f30b462ba41978c9c8f0b0b0442745238a461d660d785c68083010406d8148867331ec42283391bf11d0602484b500a6025a39fc15503650b9e1738f608e7b184437541f3818621220b4c16903e5039e0b480e680bf05a402f416582d205920b1c16902c505f60be89a88307060c4d44185830a26a20c0c1811351163e2c789a883ab07544d4405380a626a202cc0591351036e06d89a881c303844d4417582ea26a20f2c1e5135107860f089a881ab03544d440d981b226a202ec05d135116662cc89a882b7))) (q (q (ReplayFast.packedGroup 6 0x22121d2cd6d02aa01ca1adc35f0efa03cc3d48a8f066d0cc644881d503ca268471c432983ca01ca0f8c1f11d3d0bfe1ea834a857f2e6c1e982be828f2e6c1e88146857f05541be42bb8b66177c0d78174850716ec67441fb8b6e1bca0f5ca07149628ec33e8a0a83b310c446d41c58bea1baa0cfc6610d6e0e320bac5f50bc61baa071c05901b6221203bc295141a344c4b7882b00ee39bc4ea880f141a00041f081751322038c8124175852a344c4b588df12de20ac4b1892b0ae6070c0618d0d184216142be8739025e0e4c0758c81006a297c74982db15ba08cc15f86af15bd038e40789d5052a2834689896514ee258c543871b0f42038c310894118761aac1758a09143a013c38c82f1173626ec1f8800d0a320c740a3c26f06f5038e071880f147a0e4c38d87a105d6282438c8b9b077e0fc40da8519164e09bc2bc858306f6071450e40e3901e1c6c3d0839305d6282438c83bf00160fc42c190e280ef01dc7378087808e26441b283890c5e343203bc5110f3a2042038c2e11c861854809406f80123c3c15d8afa80db283451e86a100de01c40ec86a100d901c63098a0d0d4236f4515877b0002264403b8a1d0f02131418b89d506be03cc3d4807112c62a1c47888a519aa10b42198667118216cc43b833107621f5411c832903f6255203bc77b0c261a846f38bfd082e09645fd88d5041a3fd4006808b06ca1ea44fe896f062e0d8c44589d501fa2d341cb8393070e02dc4f48969063a055c7ce837c80df28f45068001045e40a44ea806f145601dc043902913aa1df411786a100020404025880f0f52258c5438c9d01d2076450e803b214e27f40f08146810f40a44ea877d047e090c1178001010e0404025854b143a00ec40789fd0f4e429c28c8963150e32740748175027d021e81489d5045e000403bc99101e601c64c8835f0efa01c2037d02913aa28f435080010e36067c4c880770a5614c450e878100de021a03bd02913aa067c4c8835f0c2608fc071877d045e2d7407480718f52142c4b140018cda19ec33a8681147a184c506807103d62644000822f047e40a44ea835f00ee0a0c515853101c62d74074856d1939038e26c80e285070d7c3be801080ef07ac4c880710186032c50e877507c900460798c9d112a215c4478a7714d60c0c5068a3d15c231e4094820d002201dc5a98039143a20c42628c2d1bf6261a0f5c681141a19ec51e867500e219b40ecc17b0275067e20d869682f7012c2a5819d03de15d44c0817b047e00341c980da82f72a847878732800319d433d8a3d0c2619b43408a0d1b7a28ac0388991011627f418b836313aa000450e841707ca0a0c46a400181e60d943bd8613098a032c53e8dfb16460ff407f842d0866199c45d85b30c8222dc198820d081e0ec44dc8001117d03fe06584c501e60f7466a83cd11f639b44458897081e31e419b88b5056a21bc55640718d02283433d8a3d0cea184c33680711b7a28ac03689910ef6022c1b28b8513fa258c4b7831711e220ac4ea8951006e03cc2d98127158610b431d8cd50a1a42dc50e84c317fa105c27f80d91f5101b63098dbd145604040258b5f143a27544078367007601b44b289fd14ee14646598995154233a47d480d501fd01c63408a0d0cf628f433a822f048608fc81489d500e20404025880f06ce00ec4b189fd150e14640ce8c9d01d204fc1c9817581b6059606a800c80e301c409dc08b13f901c64c886750d02283433d8a3d0cda1c6c0388087932240a44ea8a3712c62a1c1af823f048608bc3098c9d0fa203a407983971456320c04380e38c960032043c9d513220d7c11784d9175e021c07189e90b52170c2f6807303ca27aa071d08f014b0c740ab837c810f0e1c24689e902ae0de2038c6752052275433d8a3d00de28745fe83931fdd01be1af8921002501b630982431b7a28ac01b85b30c4e2b0a014c5c50a31007650e808d149e011c005880f13aa04641f082cf05d60b9467482f90a32062452583f501ee1c645068b9b0d02304c4b1896d12d62a1c48c88df01ea1bc415c839302aa256c0c0870d0af216741eb400b943a0374005839305d5002e50e83f105fe002c0f080d708f607ac28c81d9063609e41bc8e3d0f9a0592005c3f107e602dc1f0899100de007404381e50052038c00580a7015202944ad8b5706f22e6c7ce87cb13aa09f41ab806d149e1c6456386e712de302c154406d97361d9c00a8fe919322b2c8478a0d087228ac40884830cc100a60f2806d07c200240158029203a34ec0388a4f1fd23fcc3d68c991a161acc3d888111d9610a467985c680e319b40378991036a02dc3d08365183a03a403889d502762dec5ab85110f3a05ec38c84f902a61552038c7a10cda0c9c125868f0d1205d4525401d87e201bc4c883f3016e01cc0ea8b69033e27541bc807100520074134825f0cda2a6c34786b30d12292c52781758e320db451e407187e201bc039819f12b62da44ea81a1034a07541f980b707c2038c26a80a90ece2e6c3e58071149e3fa42148c99102210e41c690d680e326441ab87a1158e00dc38c896f1456222c265852718f2013421d820d0d1e09a2037c06f00e205a407080d902ea003413c837885ff0fcc1f88295016e287440388091a5207c40f781e90bd217c42fb8a4f14960f9409889d5148e0bfc5a783931456) (ReplayFast.packedGroup 6 0xc2c1068213064615d40e4812b98f604ac16e8c9c8617152421f843b094218241b282950f4e258c4958a5f12de222c1818c3112da24644b28b2f150e2c1463c8dcf01720c3464e82331f8a20641858692861b03a408d835280cb18241b282950f4e258c4958a5f12de222c1818c3112d6237c4b6891910562a1c4b2840d0426158405c82f50b8e0c2c2db403980ca00e2185c1c9037a0c2c18645c7823616da2b0c575039231ec2b3440d86ca0c0c618829513e62c142b086cf072a103445c889e891f04ec0c4848e8b771b1c15645b786ca0c0c14a87a912de222c618896b11be25b448c882b04260c8c2bac12901d631ec40c8803094e1a4c6f2456186ca0c0c618829513e62c1463c836b0d9e136e05c8f84886716cc30c863b0cc50dfe2d985610c3218ec335870d085a0dfa1ebc07b031204ec2858a4f011a26441eb85750386030c1758ae7145600f44ea83c507e500f6620803c80f7062409d850b147a10cc50e85b7132216ec1b2850b052a04ec51e807b13aa144404388ef12de30ec3d48a0d0ce22b5426a40879056021a03dc36d149601ec338867f034901ee1b28583060623441f381c301a20a543d48b15152a25bc4b2896d0806084c445882b14ee246426d812f036e1d3c03d45bb943a04ec4c88a4f1bba3ffc1eb87b48b6f16dc1758047101e16ec2e2c38913d20efc4d285190c4e1a2a2ddc58301a20a5433887a9162a258c4b28403125629dc4328a0d09ce083410987371b46292a2dbc3d70af728248124433831204ec2858a3d0af6287414a848f0bc6135452587a312de20ac254899106ca032c2aa89d5078a10cc4d244a9827606242bd848f052a178c26a87a312c62a1c0b2c1e1008e269440789d5072e177c3e88045045e12a44cd89b502c9133e1828971099d16a61cb8e330bbd0aee2fa82f3057515f617587dc8af704ec0c4857587ae123e175848e87af3fcc52741798eba293a0a4c0e901e61a8c51540f78a5e05e476f829f029233a431a851880531a5407b851905ca00a21e9c5e307a50b8e0ea832883130e4c0c441ad85c626420d2c5f50aea28320c4c1a5031206b41e6c365132106b60c48a3d042e0a540d281ad0276142c0d584d514961b4458f89911432258c4b7896512d60d8c4f48a8711162cbc46f825320ee30c4316864d13aa02e430682ad000a31ec43a8239193906ae0d5902e82eb17d42d9817507922f7c15d8a0c8313069409d818905c7011c40741898276078408c8a3d042e0a540d281ad07c2142c1e686d10cf62c7c50c896312de25944b6896b008e27a4543888b165e246446f836313aa0efc19282ef0c9a0ab41f8801719d200740c480c109c6102417183d6879b04ec1e68a4a8aeb0be415d4573808e27221d3cff318dd0c2e18583a700d1123e1fd83f303ca177a0d6c13b0a1628f40d681a484a70efc5cd851104a50c361db830d107106b60d6838713d20e4c13cca4b03570be42f183bf1736123c1fb876512b607941bd81ab074a09e44ce43d58b06031405f85f2834b04ec5278ff31ffe40bc5cd83bf07aa1bcc1fa83f3034a233a247c5e317360efc24783f70de6069419443d387a60fcc6c683f48adb3b7c0bc826887a70f241e985de8ad7037407b41ad8da2085c3ff407b9062242401c85af00f6175a0d1c233107d04fe0d681a3027d15a65da88ea8acf308441643d18ea6169213ecb9b02ae1dcc1be838107a21b0c13e45659042367a069ca7708060c845978e3f0b02034a1b6c67b01860db2084c109126115563fb896b11be259453b896f1056222c4b18a8701960d9433d8303169e308441945358816086c5a5436b8c120c0c109823310760dac1994533881238fa24dc2a90542014c02c8a9b2139073e24d8730831b0c0c15681cf031e063419a402f80b20894084802e838b16cc0e241058c760412283c15b03090f1e1a58cd706910a0e32483c70506141a286c7c71ba6221226ac4d51479142e09d86490a1638720fdc54903f512161758506878f19245cd84850de61d941e3450b827619240f885de8a0f07a41fb44f98b2637da08ac5290b6e1f2408a85fe89cb0cc44ea44b58c920efc4f542bf8de21c320f1c1e3057e051c500807300a612d43f942ff8a220bfa270c2171c95135633d8a4a8423078c10842ff84820bfa15ec53d057908de3bd87a912ca29dc2018c3d02e608da266cf831529034e201867f01a641aa24ccb9b048d123e5cd83d10e790aee2f1868d0fa641bc15d4465808e0ee44d281311a510776232864e822724441e28649008e14440ee8d2904822d141a5857b06321fc42db811284a70c5481183a503ca094a246c1e503aa2ddc039811304823daa1fcc5110c9207a41e283f905f233a42dd86f30d221dac2b08a45115912160f483bf08f9120e1df837a88c30e5c4d242118eea150406e8210889f1bcc1fb85bb134110ce0da81e503aa04a40748b7688370e5c6d5834088231ae435b8c82881f07840c0815519d21e2a123c31b048d0a6e0ad87c703062d1c14d837887cb10dc3cc86950cce198412186b70e1d0dd607983e7188e0dd21eec00904fe151a064c0cb052a251c4a4897714ee21943628a2109da0324107853287ab0efc37543d397be29ca1e6c5e303c20fd41fd83c917bd0f1e5cd869106f61bcc36085b283572e6c34886eb0a9206aa1e1c59900ba)) (q (ReplayFast.packedGroup 6 0x293c1b682170da228742a984031b663d4c49389230df61bd446588291232252c22383210c9a0d221bfc2d914190db651e867d14190d2621a88411176169c6fe88f8861b13c451542d9804601544fe82d91fc2293a16ecc83082236f4164870e85b30b740118a4f052a033c21f8a3d047a297437b8bcf05b2407a185c1e10ad50b7650e830b019e008c091830d06da032c21f8a3d042e01544fe82dd06910db60658a3d042e008c06786d118f222044448887150e25dc42b882914fe237c6e6862d10060ab46f487511fb90c3650e802300aa0c2c51e80cf0cde048c10b89fd01960c341a4c35316920a541b189d514560c94814834111023f0c1a4435396322752186c30b0196008c02a8a3d019e19bc527866d0246085c3688c79110222244438d8b150e25dc414891911be0f648178369061a1674515878d086e14dc4a1430d852a0c341a9871f094e1f643ef87bf07620ecc28a43539b9a1cb42ed86fb0dea0724704430d85ae1c9c39085db037a1bfa185c991087e0adc16eca3d042e0a5401180cf0da2297437b8fd9179e0b66253849d123e0b44478892b12ee3be43628ec905b210c42d18e4507a21bfa16cc8bb118223e441187bf0b4e375215bc8af149d0a1e40481e90eea20da128c0eb03a508c63e188f4844703140e1858305b22fe20fac43703b325dc54383ab11662eec3b687ae82a3207453a885f02a2028a0d1c3fb07e607945a340cf8726033a0b9c13105c5020e0e480350946020a0b7c5810daa14ca08bc30f102a29d445d86fd03b1037e3ac811f1501033e0458179149605cc0b780df132227f450781a3147a033c011808b13fa0d8c0f482170eee045c50e8703141a345c4b1896f08fa2a1c4458397169a42a405b82e91455045e011808b13fa28f410b87770196138454a8881111219fc4148a0d09d6045c1168955098a28aa06fc16f02e605e406f813b13aa073e59e902e81bf008c5258a3d042e1ddc1938359060600dc09d899114560be43478ac712c625bc4b2896d12d625dc25c888b165e232c48c84e1070e2d346188a1d13d202e40c48a0d0cfe158c0e786c70daa0a1c0fa87c10d8a037c37889550e86125c2af41f5947a1b54181821700461c4c4698a751c5222ec10e883f086a08c464a8ec2839f28f433f8023042e1ddc3a4862d0c3e100406f418989a21e6421b852b0eb2258462c416f82e6292c011808b02f21ddc51e816f132227f45078189034738844ea4189901207a4338821706062a5450e8775106e28341c38d17160a27a44b1840708fa2a1c42d416f82f205cc525813b02de275450c89e9077204c4171906682df008c51e86710c12022c10b877706b20c0c01b85ab169e0b4c3d286d5002e25ac143816f132228ac50e80b903463e1440a881b10320ada0b7c30306b228f4338821700461ddc54a816e82e7292c0458173031227f20b9c17902e6292c0118a3d042e04ec0f0804713aa203c01b82f90d1e28ac0d68a1d01ba15ac268852f0ad906b60118a3d170607344b1896f141a2a1c445839c82e704ec023817313a9062640487e482e70d6451e86710046085c05e416f947a085c01187770ce21e8c4b28b2f169614d4304896312da24644bb896b0ffe1b3436a8303169e0304271828704a2068c53a414791f2381a06fc977004628f4305860d1c52256440c80df0d8904b6403854d0f75047e2c88571030104762a4859f0b7a1bca077c1bd0392174c0e7407b8bbe0fd2032c3c5184500be714862c80470f5c09d802300530d940d64023805e0f5c51e81890276142c011806512de40941df89b30bc6292c1b6802880cb0f5c51e829502761ea468b8671034a1352014c9d50a22021a011c13b031200bc4c88029041a01942f1802305d61712011c3d700f60a542858a3d14962c7c4b18a870276011c4ea818905d600bc3d0846700ee08bc54d8545004501962bd8990805301ec09d804713aa00bc1eb8a3d052a0624285857b0bc6292c26a8b1f169e259405b8b2f071227a40b9816f077e2c9c4d28a0d0a3200a40a38b4b0ee22b5a017c3d7095226441b2818902760a54175848f0bc61e9c26a896f105601944ea8511078a308c4d281b503aa07940398b7705fe09040748319183a04b400680b7006200ba032ca3d00f60f5c28584a913220d9414a848f0f4e25b448c88cb12de20ac4458963150e04ec2f184d5149606241818c3100ca0b74250830b01720474109881510e203bc64e83ed108903be077811e823b128418580b906ca0a543d3896f11160c0c618896d1232232c4b28b2f1056258c4788a871b9e047464e884512f208bc15a839703ea2c9c76e869310fe072c56e41f5816e06f409081f51046112c1bf8dda823b128407780f3023a046c111869312ba100472a430b86ca0a543d3896f11160c0c618896d1232232c4158963150e2d34610811f193a21144bc82b508a9047e10980f301d60bd440a890b1176257421a811f08950b761b28a0d0d2a052464e8845045e0ad421982dd183a07242b342dd85d602dc05c81f51e1604b20fad013036a07240de83c3110a060441c847300b2056440a81f50019019603d8a3d07ae12a44c883650a160a5424787a712de222c1818c3112d6237c4b689191056258c4958a870276178c26a8a4b03120bac3d084dd07c2182452f8065087e00cc3558a2b09a2) (q (ReplayFast.packedGroup 6 0xf6409084c3145610ec36b879d0dfa14742ce8468827303ec0028023032601445258777147a045c4fe899101960d94563822312c625bc4b289d5150e24ac445882b14ee2cbc1d483d91b9a14d419886090ce20484267832512aa084c1c184c92145048600280230f7e1f0c282411793fa011c4ea40fb800a008c0c98b1300a2292c51e835906062e0c4b1896f12ca2264445882b14ee333c07d8403187607341908ca7041a084c06986c7022e0a8440c826b113a264425c809f072a205c71140d3947a19fc069411782320d6451e80231706258c54381cd041a259453b8403064230ec44c8037000a27f40f083f105520a841cb805304d621145a3814f13d21f0c71140fb86b20c0c51e8023170625bc4458ccf12c6259453b882b006e00140c9877701f6045c4c88a2b141a032c0c584b9086e2d341ec8dcd03b2084c1ca8151013e2274305830f05e9045e1ac8303147a008c5c1896f1116333c4b1896514ee20ac49580370eee182433889910196062c05883d91b9a084c04f811681f7008c0c980fb06b228f4506804b0d4e24940d640fb8046033e0c989fc80a30144011819313fa001451e82eb149e1d7406786b3143a26441b18123019603ec506836d0aa6100c2508b17024211342238031086a09a413388bb041a08bc814889b0f8a275418883948243032c4668145118903ee527875d00460014028819313fa033c4c88a1d05d628f410b878d0d6627541a990290682330c39a83c6819f293c011875d0326014451e8a1d1322033c0e18139162e2172067c0051322032c01181230dee28f433789fd05d6068421f840309422cc440886cf0d921e3c06789d5024203ec4f483cf20460c544d281e5204d03ee14a8023147a0c140b78ded075a03ea090c03503920622067c4a1147a008c37b8b310d8e10fc0658005064e0484067849b041a073a0d0c005047227543c882b713d20f3c8118b7b134a068419442b7941a032c01181230dee28f43378609052a1f0c18282b712f625fc0b7886311ae102426f866f11a22194109849e856f008c3e18e4503cd08e65068023147a085e24581e79e6e28aa0e7ca3d000a3d4c1ca86c91142367a0c4c12f1afe11320b7c0cb130625ec0a2c88b14ee2cbc75a8f96819f008c1d580ce824328f401186f709422cc436486cf080619bc304878309da38dc47288ef006a24ac4bb84b914be03ee3628adc818301cc137837880a328740288023032627f4060843f0b9a293a028ca1d018210fc21d8a3d0ce61824011819313fa011c527875d09421bdc59886cf0d922754408878f0a7629c4028858318762394474892b122e297c7028d890ba9014601186f7147a128459886c7000a0bac0f083f1072e033c4f48b4700a601444cf800c819f28f43048403052a19cc01186f709422cc436486cf0f86124c4d7823312f629dc5978313064217e2060ca0d056e2834060854f149d03060258023032627f400282eb149e1aa40278b29087a008c0c980cf0182012c011819313fa011c00282eb009e15a46598b7d153600340818145014e0e241bc89e8819f27f4023800505d607844d28a0d009615a4060c6a9149d01564f48a8713220d7c1d581e70e4500be41c881f102a21cc11c895e800b001451e80cf00aa085c04586d1005e03ec4c88365070e27cc06040fb8276011c4ea802f805e28f4067802300aa1ddc10b8445087e022c38d84d50da22d3c1ac80b70f4a258c4b288f1165e0e4c177862d1b9e1d5c30689fd143a02f41748991145602e407983a11f8900be51e80cf00aa085c04586d10ffe00bc1c380c1868e27f2017c0cf0e36015426a8a3d042e1b440118777198e259459782ef080212844b588df056219346e7896d1232232c4b18977150e1ffc01b8b4f06b20e4c2318d8910823b742258121031900160178005147a085c06780550da2275409d804713220d944f981ce802f0d942664005947a085c067802300aa1c6c26a8777169e0d6405b87a512ca2cbc1c982ef07fa00145068a1d0a7a116a002ca3d019e1c6c02a84d5042e1b44011877706b21e944b28b2f0c5a18345a782ef002e258c543896b11be0ab418189410196030425b8005103621d4425823901f500be506802f0276033c02a8a3d0da2085c3ff816f13aa2c64515416f947a015406786d10046085c3ff871b09aa1ddc2d18cb70e92258c4b2896b08d223c44bb8b2f11be1bec5cb862d0c9a1d5c28485a51b1d02c61b28a94805f283409d802f143a008c02a8037064e033c38d84d5147a1b4410b87ff06b20e1c51589e9017a0622017ca3d019e1b4402a871b09aa008c3bb87a312ca2cbc0b7896f1116085c1ac8303169a333c060807f005d0156527802300aa27f41a480b10a7e201c5278a3d042e0b6401180cf0da2283442c8ae71fb21fe451540b1949e0d2416c802300aa27f4067871b147a0c7c50689d509421e4452e8c6f0d6640a42528227016219a218fc023019e293c02a89fd0692023416c836d147a085c3688327060628344c88fe50942297486b86b30a5a28ac2d1832f01e62ba442788811226247c18f83b107660c94618862d103e02e47134349819e008c02a89fd05b2293c51e8349100e28745068db318de247c495802300aa27f45278807147a033c62d90c514561e3c3db434986fe28f406780230942297402a89fd05b2) (ReplayFast.packedGroup 6 0x283425984f7048a180416589c30b6a0f7a053c6c709020914506867f08063e1c58482130436131c2648ca8802f008c51e867b17ba259453b896f1116258c4bb801903d2001400b8047134a11944c889e908360c142588a0c802f008c51e867b17ba259453b896312ee2a1c00c81e9000a1ddc00b8119134a27541818397066a02f446c80e9041a0c8c2578139141a27a420183e31ef20ebc27684811099005e4c8801713aa28f4011867b17ba259453b896f1116053c71f84090816029c2638e3a802f26440118a3d0cf62f744b28a7712de222c4ea814f165e29dc00c80230eee28f40658017060613ac1f4414f86063ad205ac5731311006600c80a9805e2872051c5250fea0b2c27b4019816a264406280a9000a28f40a783cd0146006452588090966284400789c30bd628ac1f38c5313aa19c456a4019816a0f3400c40a7947a008c14e896514ee41d44b588df12c625dc33d87770102220a051c0b5029e0f3400c8a4b0152202400284b314221b1c3538579016a0f344c88a3d1c42275418180a30ce21b8c116840513d628ac2ce839705f5028e18185870afe03140118777147a1ea400b896312ca086c1098a77165e3e5c0b684df0c4a028c4aa87bf14e9006605a8991004628f414e896f105603144b28a7712d6237c597888b12c62a1c33d814f087e02a43bb8005204a029c00b84651f2e006410981f313a9053e05a8991018a008c3bb8a3d029e28341b28342829f02d44c880c50152008c3bb8a3d0f4200142bf8587029e292c50682f310120d9433f84031a2e0c047c38389046e2c244b1896f12ca3884363820d0436084c15089e90ea613244bb882b14ee2cbc4ea8a7510321eac0db820912160e5c6f987e2829f02d44c880c5147a008c14e896f12ca222c53b8a0d1ef21d6c1b284b0827b0d3452540b5815228f409e867f09aa02d4506413d800a02a402389d506b203440f780230eee1e945a789630712083454389e902730bac4d28397168e09543e84081947a084c01182f5102a29d46f286f511b2372c39480811c0d02a6011802f019d029e36786c91d6a1d6c18383091c7630b42bf865c80d70da45a3806b07ed019e7fa849480b3014c675403d9abe091c02c402f807a019c01782bd0156293c1858a3d0cf6029a017c02f057a019a017c0671fc200bc5274059910a060402c838a805f00f451e8023000a0bac03389910fee258c4bb802f015240944f4841b03d20fc2017c00508ca00ba054c991004614f451e83650fee258c54389d513d20eac6a187c30aa21c8a017c991007a28f433d802307c2019c29e843f09ba001440789d517ba0c0c4b1896f12d62a1c495888b11be30c401786090dee3be47ea8a5f10b610b4119812507660cec36386cf0152083416984db169d02a6175853d054209cc3d580a9126e015c0068043083211742f785008153271400682190151049648285c9145500be01e8023147a19ec5ee896f1056222c4b18a8700ce00143bb82eb0d2a05244f7884507660ec4017877503d21e4c0a5402f993a08bc1818c3101862d34106821304c600bc01881c10249019e09d80670156293c01e80670e3602ac0f58211014f011c4078023008e07bc00282eb0e362f744b18a87071226941a289e905e22752033c08b007a019c4fe81391fca001405389e9004628f45278a0d13aa201c63783ab15ce28ac4498722814f191c527406793fa26441b2800505d6264405380670eea07a40a5813d0f25052e44283c3028b3e741c8406780461ddc51e803d0cf61e8c4b18a87000a11944b7888b05d625ac46f882b0186019c2c68593141a27540a2847306062d3c13b8c31041a084c15085bb029d019e06180230eee28f401e867b0f46258c543800508ca25bc44582eb12d6237c4158977141a27541818b4f036e30c410981450296053c03386fb083e0ab41d88c350d9e203452184971456167429485fc829f06dc6bb8035005d052e0da8d29025e30741558458828b008c3bb8a3d0cf61e8c4b28b2f12de20ac4b1892b0f421c6c3558fd5045e18240618a0d13aa1c9411a8233169e35dc10681be814f00f40118a3d0cf61ddc3d18963204a1dd4053805513a9029e0f480230eee28f433d87a312c6226400289a513d20e5c67587c3060a28bc02987c7205222140a580a7136a0dbc006861b04d6087c4f0413d848e267c3e687cb00ba11ca09cca4f0f22201c6f041219d0e0d4476540b583de077201eca4b0eba022c4fe834d000a20241798023149e1ddc51e899106ca38844ea8303007a283433f8d1712c62a1c05a8121145603f41ad81f9072e08bc4f484150f560b32090c68f000a14a409c813d0242270c16341399012164c2568dc8824304f423940b5947a293c4c8836513aa008c3bb8a0d1a2e25bc445896311e22a1c33f83030c12048451580f3085e02d407e87d70a1d0486268852908762024090877503d20ba427c85ff0c0a061c7774121860628f41b28c311012001417980c3204a2d3442d820d0f560a840078292807b38844ea800510120bcc25982870a7a0914061800f138618142fd81b50b6200f451540d381a6287208bccf301f7148c28e40d380a2292c0118777147a1e840c98005162603ec09c843f0cfe100c663896f12ca20ac53b8c3b0642329c08b855713aa264406980cb06ca3afc59187871f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac50e80a7193227a41b68a0d0f86128405086f71022110472440a18f22034a00fca3d000a026c001806b149e007c011801702f20c9c272811909021b2447f87c10b42157405040ad87e207541e340a1947a008c3c8801500d6287400282eb014e27a418284790d6640a456d40038046005c00f8005013601ac50e8ac712da24644b1897712561ddc3d08119147a0bac054833113d21c643e180bf1a8228ac3ce80a1016a000c35686fd216e1f6c16f8397189e0d2c611879302120032001ca3d003e026c05a8609002e1e84011800506621c640508119015227a43e1806b143a2b1c4b1897712da246417580bf1a8228ac3ce8777015a1c6c4b28b2f06ca000c05c89f30c56083423b84010baa28342ce84cb021e054a05cc00505d6005c0118777147a1b1c59c847f0fd62d2c0da820d134a016415440b5802e1e84011800506621c640358a1d016a043480940a18ce219fc56a8a0c8007001404d80230eee005c00f806b158e258c4bb896d123202fc0568a3d06ca25bc4458119015227a41828c310f420cc438c871b0f860bac4b28b2f105624ac5438327102611ac46988f9127221d445e84ab0db2256400180b90f0e0c943048671070629ec315825d0142427a05fc01f147a001404d806b06ca008c00b8ac712de222c08c80a913d20c1461887c312ca2cbc4b1897712561ddc1938579016a18243388a7b0aba02fc2c588ff12061bf443986510fb6391432d8003043902fe240851e816b008c00b8ac712de20ac1b287a1000a0cc438c87cf075233ac1f780b70f3d02b600b8005004616844a285d9072e06d44d240a9877205cc4d2409b803e28f404d80ad13aa0d7c01180171c1a25bc4458303186225945978963006e1ddc00282eb0152182433880bf13d2006405a89bd04ee404a05fca3d0c1225dc543806b002e008c1d58bbb04620dac4a28250816b00141758a3d0032267c4de879304de0b8c0a540a9803e28f404d80ad13aa0d7c01180171c1a25bc4458303186200dc51584d112da232c4b28b2f12c625dc543877700d61e6405f80a913d21f0c1d589af1ace2eec45981f5128a0ae407480eb0b3a28346b985270cfe18340fb842d0c5a08740f680b4815300141758023002e28f4706896b11be0d7c4b1896f09722a1c01b8a2b07c200644f780a90f26404c06790bb04ee283433d84a1164e0a940e486c70d4902fe04d80ad003e28f44ea835f0046005c706896f11160c0c6188965165e258c4bb8a87006e28ac3bb806b000a15e405489e90f860eac4d78d67177607d44a282b901d628346b9867f0c1a07dc316821d10fe02d635788d2815300644f78793029606140ea81e502ae02a403940ad80d6287204dc01f0232005c0118a3d015a275452781791fca026c05389e9157228ac29684d10f1e0a9a053c00505d600640d1899f0f26029c0ea81e507de01cc137844907160de2053c00505d6267c1f8817d077a055c1b985470019026e5278023002e05e411e90d70d66283429684a5145610942d18ab9065e1e4c4f489130136029a054c9ef08920032053c0050032005c011814b078605f48098f9d02aa18644d083f1072e0dc45748d2d1455007e4c880471322007c05480230efe001400b8a3d03c20374053867113aa00dc1ac830314561e944d2852f12c60e5c16a8142815301ac4c480ad0f4202a2056c051002d007e05f879b000a005c01180b5008e037c3d082eb20520cc438c8a611016043434787cf003e087c8098cc319d60fbc006834f015a1f1a06fc79b0046263c069c015047a40a43598227094a199c33286190e1d02d605f832700d602d205fc0bf1321033e00b802301be1d64295869503aa07942c88b871a7e36f205fc0a713aa1e8405480dd002e008c01b8a2b0616134407b40a9802e001401180d30afa1c6c38c40a780d6027650e8991011a293a035c01709ba034c01184dd019e029c193809d004601ac3bb8a3d002e19ec3d1896b11be25b448c896514ee258c4bb84dd032601fc0548583038603146d88b0b1c0a31f452c875b0816064405f8f110fb60ed415a82af0566372c39583d50c5207f205fc02300d61ddc51e80170cf61e8c4b189771bda0eb403f896b11be13740c9800505b6372c56e40a9800a029c38d806b0f42005c01187190661029e00b806b147a02742aa89d4813b008c0358777147a005c33d87a312da246405385831c0a259453b80bf165e258c4bb892b09ba064c3a780d1132a0f642738c7d0eae064405483271e222eac3ed83ad0a2627a459e809d132102a60358a3d0cf6029c00b80230eee1e8c4b189770b0625b448c896514ee034463e819109da0ff4273875707b2265461d874f1c0a02fc597892b1e222eac3ed85130762261407689c6814f1c6c03587a1004613740c98017000a27f438c857d132101ae00b84dd00a100be03a8a8a802f0014011802f032627f403581e9002e201c3aa406ba04a008c017819313fa00143238017802e293a014c2ad0672347c1e0812e802f005c054401980ba051200bc023005e064c4fe8029003207a400280230eee28f400b8a4b05e620241a2891113222754065816d0af2029c0a783cb00d62834029817e82db032c1f383431456283429884b30d4e18143018cf8829f001400c880905e60d144c880cb03d224441fb80230eee28f42bc80a70796) (ReplayFast.packedGroup 6 0x28ac0128157019a24044d1800c8017293c52580010e3200dc515879900162834250826f02da0b3c0d1405592c6292c12380890eea07a402a824704aa09bc0a9825d026a042437686b70b961e4c0d84089941a000412a8037094228ac3cc826f00470974145813480370924011839313aa18dc0448387003627a2044c20d0d1e095402d8a4f09ba00dc5fc8a2b12c625bc26887990016222c3038b4d13d202dc7ce8d2d057a0c7449e8297216e1242011ca4f04920e4c3478255026a03dc157802313aa137485b831303d220241c389e9045624040ad8183023e35b404484f51b91047e269815b023e2d52189c0f709a6095401b8387145627a43cc822b11c1060e0ad81828493005c52782f113220924189838913d20954137815305c20b1c006822904560c7414889071a5a256c0668a2a8493091c1244313848e0954137815302b20032124c00904de0bac10c826f0b960d747a6870e82b30364163826f043207b4175825502a616440ac818103aa079402680730486098a037c79b04aa199c33082490d7e1c3a001c06f00050c4670c800280e31a14001406d80e2000a002c00500d90046002801081ff001407f417b82f6000a0efc1df0005016e02d8002861720bc001430990da000a183c3a3000505760ae8002860b1874001428b8516000a180ccdd00050406080800285fb0ddc00142f589d2000a178cfef000506760ce800285df26c400140218042000a174c63f00050b9e43c800283af075c00142e193ee000a16fc36100050b664ec800285ab001436d42d3867a000a102c20500050b365778002858f235400142bd88a2000a140c2810005096612c800284cb099400142b79bce000a15aca1700050ace7218002855f343c00142ab85c2000a153cb5f00050a7e3258002853b2bec00142998912000a14bcbf100050a4e6df8002850f173c001428395da000a13ac9ff000509be344800284d7339400142679586000a12ec3eb00050956309800284a32fd400140e581ca000a093c1270005004e0028012848f2ff4001423da172000a11ccc150005026604c8002846f328c0014235989a000a119cd27000508c625f8002845b214400141c7838e000a115c8b1000508a64e08002844308ac001421d93a6000a10dc4ef000508662218002842f16e400142138732000a108cccb00050826497800283fb18cc00141f9a202000a0facd6b000507ce5f6800283db3a9400141eba1a2000a0eed0bf00050766608800283a70cfc00141cf931a000a0e6d03f000506fe8298002835b09d400141a7908e000a0d0cb590005064e549800283232d4c001418b88be000a0c4d0030005061e54f800282ff26b400141739e3a000a0b7cbb3000505b6624800282d3228c001416792e6000a0a9cbfb0005053e6178002829b262c001414b925a000a0a4c6dd000505163708002826b1904001412f8442000a094c2290005044634c8002821f1084001410d8dd2000a084c41d000503e631c800281ef108c00140f18c7a000a076c645000503ae30b800281bf185400140d38dca000a067c69b000502fe46e8002817b1a7c00140b98826000a05ac4170005029e350800281431a74001409d950a000a003c003062e001a04dc60713d1023600181010c261a245fd879701021d8c7fa8439047e049a040c0030a5e03740f0829f0286355c67481030486304201ec1ef0a8203743ba8181155600f40b382990bf901ae00186131bce1a1c45582dc80a3167c048858d09a603e2011c0030d06336a00fc3bf0505005e32f80028017000c3ac859121a100163108003800a005c0288003000a293c3c8800b0eba005c0118c990876204429684d1022e03ec23682968017008c00285e50142293a001c005002e01444ea801f0016008c00285e500d602743ae8023000a1794046800314562b2c2148f370a360442001c023002e000c2d1895101e61e1200fc9d5000a008c2f2800b011a26441ab80230006005c3598f5b14562544197884e8017293c002c08b00d628740028e6f000500160028047003d00164fe880f003e275400b80230eee28f43d0800300d6001401b80810ce21e944b18a8714560bac268852f071202f44f4820d14c604e438c851907de368c4f1800b05cd02060118017006e28ac00282eb00461ddc001806b147a0534506867f198e258c1c480bd150e27a41068a6302720bf41f7800a803f01ac50e8003003e39bc1e680030046005c1c489e90772264451e87770f4e25bc4158d0d12da24644b1892b038600140d38b3d134a04d4515867116d205a416f85a301e201d437e870114ad007e0018e6f1a0e264400b80230eee28f4001800503862b1c061896312de25b44b589d512ee222c415891911be0c0c19281291f2630c417580eb003e19ec52c8080803f000c06180170386008c563896f105604a40758a3d11160c0c61883250426206c40a806b12da24647c9895103a62064106812f12ca2cbc4b18a870eee292c04d86090ce2255442187bf003d026e018868f0292098c506822f006a381c3e8401f803e161431584770fd5007e00b80030386008c5fc896d12323e4c002893b167212043f740038276026c0018a4f02f20a5400f8023002e1e440358a1d014e326405089e9141a204437b87c309424064214401f8136000c5278179003e0a5401180170f22)) (q (ReplayFast.packedGroup 6 0x69403d40858f4e258c4b28a7712de20ac5438a2b132a05944c880cb06e900f62d98627007901fe03f829507c21e9c4b1896b150e237c1818393010a292c00280010942026c18182ad0c9a1ca4378826b045e0ccc19b8197070e0eda04dc001011a2644817809583c20efc1f88ce9020e170c39f408d86060a3c058408584de17d42f182f920de06bc1358cbf038901fe14a83e10f4e258c4b7896b150e20ac46f807f0046005c3638a4b010a160c0028001164e128415681b8810b0f840b280051322000425080cb100a0ab43988c2105b501fe21f82bb00f70014525403b80162872015c02b005b002c01d89fc805721ac03d802b07c200b440786c70eee002c0428119143a27540df830907260d9c057800112c625b44b58a0d00fe2a1c4bb891911be1284231864d01190216363877700161e9c4b7896b143a26444ea81bf0612222c46f80cb015e283400084a118f20a24398402d901e01ec817802d00f627541c9836703c2258c543826f01021c6460c4081a0ce0e5c5a387d1045e23b2016c777001618dc3d3896f111628744c889d5019600b463c407b805608a4170402f872e00bc5a3402380160bc4175802305d100ae23684710056020403d86ed205e258417c808480f70204015886b04de0bac14e807a811b1ca40c68bd31e210206015886b08e2135c040846d001609541378210810b09bc14e873b03b1020612a85390d2a320c21b823916ba0b24083870f13263964039402b88e211b400583e10eee18dc3d3896312de25944b6896b150e20ac53b891911be00ac2bc8081143a26444ea80cb07ce220c0ca84ed041a0ff41408a2b0016287436380d303ba02bc0008a0d100a128435240818eee18dc3d3896304aa21ac3cc808104de026c4ea408185c221ac236896104de02040058255042102060e3825b001900ae3bb800b0c6e1e9c4b28a7712de222c4b1847108da0954040802b10d61bb43cc871b0d1e28744c889d506c6032c1118325041a026c238846d001609543e6808d02b62404140829f010900ae0408777001618dc3d3896301a621ac26b80af0056155c3e680948183056c14d80b383ca07545a380c0805702040698777001618dc3d3896309ae00ac0578557012902be12a83e480f7034c005825504de0bc416e81f48057135c3cc82550ee624043bb800b0c6e1e9c4b28a7704aa0b1c14f83fd004e00ac03d850681030204435409593aa1fec4f4408d8fc2056c2e840818eee18dc3d38963150e11b426b80810ade002c12a826f042208e45d7822f01d232744ea40818eee18dc3d3896312ee0202042c3fd004e00ac03d818481031e6412a84d70ee611b4005826f04ba09441088129001a320c48080b30de215dc2ce8e750fb101ee5f98b0b143901be2df810b0a4101460b48023804e0aa2005c023197a002a01ec24304cd006e0f7864903e201ea005c01b1f46006c0058051205e16cc1df8393007901461e98022807b09bc011810104aa078404083f10872049c330824d0079006e005801b13d20e1402889fc8037002c2d9825504de054c17889ef00360a44006406b8c922e6c1df844e80a316cc011825504de054c17882eb003609a413084d30b3e0114121823f0ee6177c0398519001a02cc05785c10365002e011800b060e0404011402d841a0972011c023027600b40288990805b1e34359801504aa371425287b91fe60bf4330838d00de11c435b8071043600b4727821c80a3008c09d83a7004604ec028878d0d66095463784a5033e1ee2028c023046a081401686b30f1a04ec101825518de1d741288f5b094a1ee40918ff5127a19841c684710d7e087418e89e913aa2ae451540238116008c00389fc806f03dc07084908047293c005808b13fa008c01b83870726007c4f4403785e2022c02889fc8047022c4fe89d50efa002c2d9825500d6283401b80850002344c250826f02a6008c0978ff5001a0e1c1c9808993d20c7413e402384de095401140858b66095452585e30bea1a3c16f81af012a1c2433083090b7a10e201bc08b13fa27543be85b3010a292c00080371a2502162f185f5056901ae21f82b7000a022c4fe8a4b0612167c0ba405b819e292a028c05b0c9216cc12a826f02a6006c2cf84d300a2163404889010de615dc1e480b302c5016e32482470b6609543ba8115087209bc0a981590e76199a01bc4a105c20a2c1634025810a05aa005c13b00162754527880f006e00941c9808c80ab00045ee402593aa203c01b81ef0a820a5412a8017004a292c00087a512de222c02a820d043e08945a68389001a3fd405b89e9063a253c18584fd111a24dc69689a108e603e44d38277168e1f9c15280850281015601b801714960a5400087a512c62a1c012854104aa137402a80d701ca11ec185838913d23e74139831b137627e41054055806e0954446826f003500de14a8055006e28ac1c9808080ab00dc515852f09a207cc3cc84dd00d628343d3896312da1fec46589e900aa292c00084a100b6035c23d81a71f3a0af202dc52f09a22b9427e8d97022d015612a868f00b6034c4f6815d142500f6137825504ba04d435b81090dd900962a080dd0eea08f401e401b826a08640f6400b8c6e09244ea801b0726293c525829500021e944b5899100aa08345a780b7070e27a4005877503d213cc44282310302) (q (ReplayFast.packedGroup 6 0x1722027c19d000d00b60f080050222012c83382f90ad1001e003802d205d001e0038009814e0bac17882611e42090467582e31349001e016902f149e18dc0168007014e0bc40178991001208642394009800a275417880a7001229dc53e8965145633345638a4b0bc602fc2ef811c801300142ac80cb13d2275417882eb014e0f8402780091496333433a8d4312c625bc4b58c21150e20ac46f806b000a167c15081a1055209b4360805300e6177c2e0870c8013001400482f1042e034c0eb83fd029e0a8415481cf164613b454d826d00a628ac2bc814b00e6115c037404f800a156423880cb13d2275417880a7009e292c66686751a86258c4b7896b18422a1c41588df00a201ae36382ad15be201416d4051800a167c23882a101da068413f86c107fa0b0c3868b230b7a28aa027c00505e2029c10b80d305422a6c13f814b058a114a016ca4f005a00e61dc825302620b8c48890670e3100b602780070c6e00b4106899113aa032c5368038805b001402880a7087e26444ea80cb007225bc4b2896b005a222c53b88df08e631e46e681df05120a3c525867518422b7a01cc005199a2b1c13c402d8d5a037c065836912c625bc4b2888b105629dc63c8dcd041e085401c802d09d900e62c08d9f14ea054441a8039017501464b08051025e04a40064051800a056c4b08471014e01440af800d19d2010c131824b040e41c2028c15b0f9a11c405380eb04760c6c1d282f71c16081c1c0404f8152006600c803d800a029c17582f1005e267c4f18f9d0496098c70580431c9a0032003c007143900ee54d8e0a805f0bc4053810d00fd008606f8472800f001412c8007149e1de44c8879306ca0bd4036800b145604a480985911fea003435681d30d760c2418c86c7199a19d40b3896312d6144449589770736237c2d186f717b6144c16086c5032e2322008c259014e0bac178818904c20644790800d04821d847e44007800a0964053800700221d843b2875f02de1e4c17a800b0e2e404c35e8483205d002e12c80b5001500460038259149e1e4c17a806d10d604a40068ff5070e0222005c2ab09fe04a47fa400784b2029c17882d9043211cc2c887930555001609d8007000a0e4c01740058022002c0108004802300140ff803b18de00447f9402f8276001c002813b007600bc4038c6e807700143c686b30016095463788af0f7241f41c682fd08de3aac038402f800a04ec1d38011007a00ec7f2899101962754002813b0d660054005802f0252061c13a8233046a090c013810f0dda0b8c2388085110900be002813b0aa628ac50687a102f2002c14a878d0d66095411b820d025e31e400688811112136454389770c0e20a448c846313d2373418e81570ee6093c3de8f9d0fda11d41bc839706aa00ba01ec011000a002c010813a802300ec21f8005139a3cdc4c880050d6604ec14a82550196275451583631f820f9c53e8d8b00222c8c1d88581064a07dc45f80fe800b001401e830700960a9a01ec00b0f02001c002402b80320aa2002c005149d005e4c080e6800b001400b802b072600f42d9838f071227f403589e8806b0b543df86b08047034c0284005802e0a5401589d5101e0e4c0058a1d011627f40028a0d05e2013c52586811b4e258c4b7896512d60e245438977105629dc46f802313d21b1c11482ad0ab200d44c881ef027100d634080d1036e0cec37a807b09da31f41ff8deb006a0704647407b8b0e05c456e8035191d013e137800b04aa20240bf400584de10fc0028a4b0726013a035cd2900d5013e40484b305e6034c3a34017805601ec00b804f01363e8c01e809304de0bc44fe838513d203042c7885304520412060c00b04aa038c0fa409b8182013e01580170c92007c027902f0af9013e0158017003e01ec817802b003e192401e8093001627ac01183c90bbe04340a2805307ba11cc2c7850c802f013c7d1800b143a005c60b89fc809f01ec04d80cf205e09bc005825505d60bc402781f4819f026c03d826f052a18dc4c889d513d228340678a4b070e005a067c3ab04aa369c482896314561e64303409b805607a403d826f0016095404d80cf069a292c50e89d5101e01544b7896b1116237c06b80d5081e076c2bc88530b2e28ac68087cb07fa04d4108812f02521af400687e710d2393206ac00104de02dc06a80db169a00346a886f10b95035e1dd8516819f00ac03d809b00160a5431b8a1d1322275450680af819607a41f08a3712c625bc4b2896b150e25dc445882b14ee237c5a684eb051e085410780af08fa292c3408028815f0e5c5a388450fb601d415c8c7a8137008c057822880f700ac03d809b21ca09540608fa30932078c18e80cd853e0032060c00b0f01026e03d843f013502e632482eb090a1d042ef407b827600ac060807b01722752060c1e90a96012c4c08041001a04bc60d40b986060d64137803b0172292c40484b3048a003c2028dc90b3a14c4515899113d20eac17d40b9887e001203dc02b03d209bc05c817b018210fc03d40c184de11f4404800f096637242988a2b019a264205cc02b087e091403d40af8b1e0302015c02b149d0216149859a805b0ff409a402b805600b203fc0b901d900ae4ea8359005600ec03f826f052a16cc12a87a712d6237c042809b087e10e433086f10bea292c00081608137) (ReplayFast.packedGroup 6 0x1433b8915129225ec002877f0dee1b142508f070e5e1be436986cb05ae3b2456e8d89031e3b72008ca4f000a000400c80110cea33c44b1896b12ee237c0108a0d008e00ac4ea402180221c6c38c8019000200ec2be40118032004402380050efe000450686790f46258c5438a4b13aa203c1c981e1070e27a402d80808023004400c804709ba00140008a4b00b60be4178821701a6098401382a28033001400080290cea33c44b588df00420064014871b0e32000401d8330805300640148393005d00a6011801080330014008877f00020f8431b87a712c625bc4b6896b150e25dc415891911be006437b8675005200b4250872f007a2754002877f08c6107c16d403d80fa01e46478990803300143bf80110c6e1e9c4b7882b12c62a1c5628001004628344ea89911496023c02d82f901960062011c4dd0002292c17c8022805b00045064011802200b450e4011800a00040088a4f0efe1c6c37b867519e21c644b1896d12d625dc48c88df0d8a00ec1988a0d01ea3c1c16882d70da61b2c6c488ff1f1d00ee03b8004805b000400880471496016c17c8227005a0e4c0088001008e292c02d82f9044e00b4017c039205d00b600282f1042e0534069830101ee013438890f0805700143bf86f70d8a1284783872f0df21b4c36582d7028e3b22008c0111439008e1788a4b00b6008a008c011005a016c52582f900220e4c0174011802200ac38d87190afa078406e87dd07ea33a417b813f035200fc0c0817d0b320182015c0110056293a017c00501a60bc41508a9b04c100ae00281e1000210ec02d80dd10d6134429787950f1213f408b814306120684081812f12790046008802b005b293c002800100ed00ae52780050c6e0004666896b11be00a417582f1141a27547838d430d8e00ac4f44029800a33344b588df0cea00866f88a0c802f0bc417180b302ee278a008c6371496016c0088a4f000a1dfc000839301a6085c17887a7141a27544c880f101ee258c4b7830303860e243b38311150e20ac39c89e910b6015a008c637149e264400289d50efe00043d38963150e25bc415808f158a292c02d801105f228341c389e90032031c00b885b216e0c0414b87cb04f6029449e4019800a19e45a7820d042a083c1468289010601a41d8812a802f00140008037016e031c24889010462216c084837b06fa2a6c0ab815b001a11cc0978e508023001417c800101a6085c17882a901ee0a840298a9b009a098a004cdff0c85001e002896b11be19d46a888828007001433a8d51169d00060008fe1000e000c0028299000f00144c88a4f0ef2000400383650022002452586750f520e244b7882b1322030c1c980138c9227a45cd83bf03f628ac4c88465096a27540da8e6a8023264452783650012292c02a896312de25ac543882b11be00140038a4f0cea0e2437b83650726001405389e9000e030c00083e1005e0bac23282f1007a27540db800f0d8e071c150803b00bd003e156833a8013001c00083930145000e0238005000207bc2a58007014e012c1958003002d00060008257000e26440048a1d018a160c0e1800101423cdc186800e8013000400280091e6e10f2004c543016a028400a8049193233bc64b40018002001c1c9819c80030024527899114560d940038011143a160c1f3899519be27544778001010e088c2884011800e004c4ea83930021004e002836512a2215c1c9896d042633345254009949e264400480050f3a0d94003808712de33345638a4b078a019417c81bb03120032004c0071322140c4ea800900262872004c1eb0af214ac26880071322030c1b281c300321524002877900121e9a00cc1eb0af214ac268899101860d940e18ac7072625b41788e650ec20aca004ce6512d9001e0028007002a0284004812d177207842a78f370cae012c41382008013001c0048fe0801f3ffc7f987b48013001c004800b9ffe3fcc1414009800a001c05087a1001205e44c881231e6e195c515800b143a04cc4ea8791026e1234002800700121e840bc899102463cdc51580a10cae002c50e813313aa04dc00280070f4205e479b8a2b1322028432b800b143a04cc4ea8791002a318c1f882e505ee3f2400681c70316121c260400b8142005405a854303f2012412c804308da11bc2cc80668013002400280070f4205e44c88123001628744ea813303cd002e0508015016a150c005802f0091002e00280b5014210f43f482f50b32164407080d900420b4c0064007949e002c003800f003e40ba005c0050ef2001c005854b03d2011c053804b101e27540208981060600340978b7d04ca0be45438a4b12c60152007c19d0017293c003800513220d943bc81e90032003c52586750016287406587a912c625944b5897714ee237c01489d507f21bdc27583870fb627a41cb831502620fc416782f70e560e943638767050e3e72014c00506ca1de433a87a912d6237c4b7882b12c62a1c06583e1060602c41078215011a00a2005c775001609643c9400f800a12cc404824509ee003c0df81490c02024438882cb08f9006600281e90012028c05c89d51496350c00c89e8800f293c0038047000a001c027880f03c2029c025802d149633c44b18051143227a406b88eb05ee2e6c72683a50ede0c6c0664051800a292c4ea800703c221ac38c853918a2)))) (q (q (ReplayFast.packedGroup 5 0x350c46f89e90006035c05b81da801300140f7804713aa203c1788d4300aa27a44b18a870271001e515801d002200341c9800f000a19d437b87790f4625944b58a7711be264450e80cb09d600240038469145e156c0cd85ad0b12238c484400f800a1bdc000852909a21dd427d8fab016e1654506899106ca30ac1c3896b13d2237c104800305da2752006c0050042004400e86750dee1de400083e1001a2fcc3d1896312de25944b58a87105629dc46f8a0d132228741b2838913d211944ea8303036e003c01180270ea61f046fd8034804f001433a87790f46259453b86f708d228bc6f983b11ab9008e0e08e1a801b001417582f10042004400e86750dee000421d83e10a5213441858a0d13220d9461580c312c625bc4b5882b11be0e244f48f9d08ca275409283b1036e0e5c19d89bb0d8e0aa402b800d039a3162010c011003a00140f4800105d6008c5068991143a0d9461580cb12ca29dc27580208047001421d852909a21dd41858fab0b2a06b423985b10e2a2ccc3af842a803b004409e8a2b00460e4c0118011149607a4404805b003a000450680050ef2264450e8365070e27a471080af13a9008e002801114961de401686790f4625b44658809042e08841fe8497089a00c40a6402188c228ba00ec52909a21dd47d585ff0b2a16c4075812f055d004652780050042000403b8005004200740238cf112da24640088039005a40bc00284a1008e14441e2800108760bc417583f1036a079417185dd1dba0bfc12080630af216743b880ad009a147401b8556803b00840088027000200ec0028023005a1de4689896312d6237c478838713d20efc00281e10cea00045cd809507e228ac1678ce9003a183c07a81550b3a1bc44ad870c804f00840088637000200ec0138a0d132227541c389e9077e001400086750ef21ea44b68033145615244b588df09421be448c896f1116258c54383e106d22e6c0148edd0d2616740e585af0e1a2434378883d05ae03d2014c005060606f40e483b7108a01a408d821518f1009e0168991000a128417582f10cea1de43d4896b11be25b448c896f10561c6c00083e10052177c03a81e500a60aa4363810d0e620ac401384bb05b6025c0de8199154d00a600284a105d60bc433a87790f5225b44b588df0e3627540198a2b0a9200a436382290e52167c2de82be805300142a482a90542014c02e86c1005206bc38640298b7a170c1388472804f001425086751dba03bc2ea4023800a0bac17881e1134a177c022805304be2a6c0b5402180420e4c5258021002206aa010c0231496004450e85e301a6000402d82f10442027416c84bc8033) (ReplayFast.packedGroup 4 0x1e4450e800f10c20e24317400f8006001c008802d001a000405e80a905d60bc4113809904320b8c13f89a500b205aa006c0050246000c33b86f7143a032c00681c30b0636746ee8427059e00c41788268801b001400189d50cee128400282e7001a1b1c31889e8800f001400180010876001c007881100231d74001400f8f223a0c268852d1eb603ec08b856f024207f2003c0050002000c00a843b000e2044525400d800a02f417582f1002e0bbc1f88269153600945a340078f1e134429681171dde13ea001ca4f0022000c00d8006801300145068acf1455001e0018011000e19240894007800e0e4c00280070c6e00444c880010006283461580c312de20ac1c48012800f000c00389e9070e00140088779000600044c88637141a2754003839f1856258c543896f105627a470980090c921212004c00507c20e5c2ef85a9066601d40e88738800f004400f40038022000c003813d000a011c33a8779000233c44b1800512561bdc50689d5085e2b3c1ed832d0ca9001e0018007000a1bdc4c88009000a000450688f313a900260028cf112c600040798acf1419001e0018a4b000a004400087791c4218dc4c88a0d13aa03cc33c842f18520c0c4b180fd11e22092001c011003a001c5158009000a07bc33a86f70ef2011c3d189d512d6)) (q (ReplayFast.packedGroup 2 0x244408c78800f26440068011005a001c1c980050246000c6d28a2b001e1e3c817902305c60ee418a83f11a4233a2007c0050cee1bdc14a8a1d13aa0064065830314d629dc1928dcd1be20a14106828f042a083c4a38953017a20ac0c9809f0d6a0c3c2b280c8801b26440018011005a12840038123001a) (q (ReplayFast.packedGroup 1 0xc00380ab00021e841168005102205e2003c991000a001c00886f70006201c3d08001017a0c140b982cd0f6608344ea8fe50a7e431450e80f30196) (ReplayFast.packedGroup 0 0x9d80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447149 : (runProg 6 (evenMask 217) (s2447149,get4 s2447149 0) p2447149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h62 h64 h84 h92 h122 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have good : Claims4 f s2447149 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3300,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4105,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1724,Z2485⟩,⟨⟨(R u7 Z344 7),Z3563,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1076,(R u37 Z1913 37),Z2664⟩,⟨⟨Z522,Z3743,Z522,Z522⟩,Z1235,(R Z2169 u122 122),Z2824⟩,⟨⟨(R Z701 u94 94),Z3885,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1498 u94 94),Z2340,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),Z4140,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1757,Z2541⟩,⟨⟨(R u1 Z402 1),Z3604,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1124 u94 94),Z2028,(R u84 Z2689 84)⟩,⟨⟨Z557,Z3776,Z557,Z557⟩,(R u26 Z1302 26),Z2219,Z2866⟩,⟨⟨(R u71 Z736 71),Z3973,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1560,Z2385,Z3052⟩⟩,⟨⟨⟨Z182,Z3390,Z182,Z182⟩,⟨(R u84 Z948 84),Z4158,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1822,(R Z2591 u122 122)⟩,⟨⟨(R u26 Z450 26),Z3651,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1167 71),(R Z2061 u103 103),(R u101 Z2742 101)⟩,⟨⟨Z594,Z3823,Z594,Z594⟩,Z1384,Z2262,Z2907⟩,⟨⟨Z769,Z4016,Z769,Z769⟩,Z1584,Z2424,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3449,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1018 84) u92 92),Z1868,Z2641⟩,⟨⟨Z484,Z3703,Z484,Z484⟩,Z1210,Z2126,Z2786⟩,⟨⟨Z644,Z3854,Z644,Z644⟩,(R u26 Z1406 26),(R u37 Z2290 37),(R u121 Z2936 121)⟩,⟨⟨Z796,Z4058,Z796,Z796⟩,Z1606,Z2465,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4110,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1729,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z364 71),Z3569,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 Z1087 30),(R u101 Z1936 101),(R u84 Z2677 84)⟩,⟨⟨Z529,Z3752,Z529,Z529⟩,(R u57 (R u26 Z1245 26) 57),(R Z2191 u44 44),Z2837⟩,⟨⟨Z705,Z3951,Z705,Z705⟩,(R u30 (R u26 Z1506 26) 30),(R Z2353 u62 62),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z4144,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z1761 u97 97),Z2560⟩,⟨⟨(R u65 Z421 65),Z3615,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1128 u94 94),(R Z2033 u39 39),(R u84 Z2693 84)⟩,⟨⟨(R Z569 u44 44),Z3783,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1352,Z2250,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z745 71),(R (R Z3978 u62 62) u126 126),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1565,Z2394,(R (R Z3076 u44 44) u58 58)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3425,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z961,Z4162,Z961,Z961⟩,(R Z1842 u44 44),Z2600⟩,⟨⟨Z455,Z3656,Z455,Z455⟩,(R u71 Z1174 71),(R u57 Z2074 57),Z2754⟩,⟨⟨(R Z598 u92 92),Z3827,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1388 u92 92),Z2266,(R u57 Z2919 57)⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1589,(R Z2434 u103 103),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3479,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1885 37),Z2645⟩,⟨⟨Z493,Z3710,Z493,Z493⟩,Z1217,(R (R Z2141 u44 44) u58 58),Z2798⟩,⟨⟨Z652,Z3861,Z652,Z652⟩,Z1447,(R u101 Z2310 101),(R u121 Z2940 121)⟩,⟨⟨Z800,(R (R Z4063 u62 62) u126 126),Z800,Z800⟩,(R u30 Z1620 30),Z2471,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3317,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,Z4132,Z871,Z871⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z368 71),Z3575,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R u101 Z1940 101),Z2681⟩,⟨⟨(R Z540 u67 67),Z3757,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1253 57),Z2197,Z2850⟩,⟨⟨(R u7 Z714 7),(R (R Z3958 u62 62) u126 126),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1514 30),Z2362,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z928,Z4148,Z928,Z928⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z428 65),Z3619,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1139 7),Z2053,(R u37 Z2706 37)⟩,⟨⟨Z573,Z3789,Z573,Z573⟩,Z1362,Z2254,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z751 71),Z4005,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1571,Z2409,Z3095⟩⟩,⟨⟨⟨Z285,Z3433,Z285,Z285⟩,⟨(R u84 Z1000 84),Z4166,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1856,Z2616⟩,⟨⟨(R u26 Z459 26),Z3663,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1186,(R u121 Z2093 121),Z2766⟩,⟨⟨(R Z623 u5 5),Z3831,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1392 u92 92),Z2270,(R u57 Z2923 57)⟩,⟨⟨Z782,Z4045,Z782,Z782⟩,Z1594,Z2444,Z3225⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3500,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1053,(R u101 Z1901 101),Z2649⟩,⟨⟨Z500,Z3716,Z500,Z500⟩,Z1222,Z2152,Z2806⟩,⟨⟨(R u30 Z668 30),Z3866,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1485,(R u101 Z2317 101),(R u121 Z2944 121)⟩,⟨⟨Z804,Z4071,Z804,Z804⟩,(R (R Z1653 u92 92) u94 94),Z2477,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z4136,Z883,Z883⟩,Z1753,(R u121 Z2525 121)⟩,⟨⟨Z387,Z3589,Z387,Z387⟩,Z1109,Z2022,Z2685⟩,⟨⟨Z546,Z3762,Z546,Z546⟩,(R u121 Z1277 121),Z2205,(R Z2858 u103 103)⟩,⟨⟨(R u7 Z723 7),Z3965,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1554,Z2373,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3384,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R Z940 u3 3) u20 20),Z4154,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2586⟩,⟨⟨(R u26 Z443 26),Z3639,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1149 7),Z2057,(R u101 Z2732 101)⟩,⟨⟨Z579,Z3810,Z579,Z579⟩,Z1366,Z2258,Z2894⟩,⟨⟨Z762,Z4012,Z762,Z762⟩,Z1580,Z2415,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨Z290,Z3439,Z290,Z290⟩,(R u84 Z1008 84),Z1861,Z2626⟩,⟨⟨Z473,Z3670,Z473,Z473⟩,Z1202,(R u121 Z2106 121),(R Z2777 u62 62)⟩,⟨⟨Z632,Z3837,Z632,Z632⟩,(R u26 Z1398 26),Z2276,(R u57 Z2927 57)⟩,⟨⟨Z790,Z4050,Z790,Z790⟩,Z1600,(R (R Z2458 u44 44) u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3545,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,(R u37 Z1907 37),Z2655⟩,⟨⟨(R Z514 u3 3),Z3722,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1226 84),(R Z2164 u122 122),Z2813⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,(R Z1494 u94 94),Z2329,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z821 1),Z4075,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1657 u92 92),Z2481,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3307,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4106,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1726,Z2486⟩,⟨⟨Z360,Z3564,Z360,Z360⟩,(R u30 Z1078 30),(R u101 Z1932 101),Z2674⟩,⟨⟨Z523,Z3745,Z523,Z523⟩,(R u57 (R u26 Z1239 26) 57),Z2170,(R Z2829 u39 39)⟩,⟨⟨(R Z702 u94 94),Z3886,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1499,Z2342,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4141,Z897,Z897⟩,Z1758,Z2544⟩,⟨⟨Z410,Z3610,Z410,Z410⟩,Z1125,Z2029,Z2690⟩,⟨⟨Z560,Z3778,Z560,Z560⟩,(R u30 (R u26 Z1305 26) 30),Z2220,Z2869⟩,⟨⟨(R u71 Z739 71),Z3975,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1562,Z2388,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3394,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),Z4159,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1828,(R Z2592 u122 122)⟩,⟨⟨(R u26 Z452 26),Z3652,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1169 71),Z2064,(R u101 Z2745 101)⟩,⟨⟨(R Z595 u92 92),Z3824,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1385,Z2263,Z2908⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,Z1585,Z2427,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3467,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1019 84),Z1869,Z2642⟩,⟨⟨(R Z487 u90 90),Z3706,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1212,Z2135,Z2791⟩,⟨⟨(R Z646 u69 69),Z3858,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u26 Z1407 26),Z2299,(R u121 Z2937 121)⟩,⟨⟨Z797,Z4059,Z797,Z797⟩,(R u30 Z1607 30),Z2466,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3311 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z4111,Z859,Z859⟩,Z1732,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z365 71),Z3570,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1091 30),(R u101 Z1937 101),Z2678⟩,⟨⟨Z531,Z3753,Z531,Z531⟩,(R u57 Z1248 57),(R Z2193 u44 44),Z2839⟩,⟨⟨(R u7 Z707 7),Z3952,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 Z1508 30),(R Z2354 u62 62),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R (R Z4145 u62 62) u126 126),Z909,Z909⟩,(R Z1763 u97 97),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z422 65),Z3616,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1129,(R Z2034 u39 39),Z2694⟩,⟨⟨(R Z570 u44 44),Z3784,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1353,Z2251,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z746 71),Z3979,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1566,Z2401,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3427,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z969 u67 67),(R (R Z4163 u62 62) u126 126),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z1843 u44 44),Z2606⟩,⟨⟨(R u26 Z456 26),Z3658,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z2757⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,(R Z1389 u92 92),Z2267,(R u57 Z2920 57)⟩,⟨⟨Z777,Z4042,Z777,Z777⟩,Z1590,Z2435,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3483,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2646⟩,⟨⟨Z496,Z3712,Z496,Z496⟩,(R u84 Z1219 84),(R Z2142 u58 58),(R Z2800 u126 126)⟩,⟨⟨Z653,Z3862,Z653,Z653⟩,(R u30 Z1449 30),(R u101 Z2311 101),(R u121 Z2941 121)⟩,⟨⟨Z801,Z4064,Z801,Z801⟩,(R Z1631 u64 64),Z2472,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z873 26),Z4133,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1750,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z369 71),Z3577,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1105,(R u101 Z1941 101),(R u84 Z2682 84)⟩,⟨⟨(R Z541 u67 67),Z3758,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1254 57),Z2198,(R Z2853 u103 103)⟩,⟨⟨(R u7 Z716 7),Z3959,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 (R u26 Z1517 26) 30),Z2366,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z156,Z3357,Z156,Z156⟩,⟨Z932,Z4149,Z932,Z932⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2570⟩,⟨⟨(R u65 Z430 65),Z3620,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1143 7),Z2054,(R u37 Z2712 37)⟩,⟨⟨Z574,Z3791,Z574,Z574⟩,Z1363,Z2255,Z2887⟩,⟨⟨Z754,Z4008,Z754,Z754⟩,Z1572,Z2411,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z287,Z3434,Z287,Z287⟩,⟨(R u84 Z1002 84),(R (R Z4167 u62 62) u126 126),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1857,Z2618⟩,⟨⟨(R u26 Z460 26),Z3665,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1191,(R u121 Z2096 121),Z2769⟩,⟨⟨Z626,Z3832,Z626,Z626⟩,Z1393,Z2271,(R u57 Z2924 57)⟩,⟨⟨Z785,Z4047,Z785,Z785⟩,Z1595,Z2450,Z3226⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3501,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1054,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2650⟩,⟨⟨Z503,Z3718,Z503,Z503⟩,Z1223,Z2154,Z2807⟩,⟨⟨(R u30 Z671 30),Z3868,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1487,(R u101 Z2320 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z806,Z4072,Z806,Z806⟩,(R (R Z1654 u92 92) u94 94),Z2478,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3323,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z884 26),Z4137,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1754,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z389 1),Z3599,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,Z2023,(R u84 Z2686 84)⟩,⟨⟨Z547,Z3763,Z547,Z547⟩,(R u121 Z1279 121),Z2214,Z2859⟩,⟨⟨(R u7 Z725 7),Z3968,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1557,(R Z2376 u126 126),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z178,Z3385,Z178,Z178⟩,⟨(R u84 Z944 84),Z4155,(R u84 Z944 84),(R u84 Z944 84)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2588 u122 122)⟩,⟨⟨Z444,Z3644,Z444,Z444⟩,(R u71 Z1161 71),(R Z2058 u103 103),(R u101 Z2734 101)⟩,⟨⟨Z581,Z3816,Z581,Z581⟩,Z1378,Z2259,Z2896⟩,⟨⟨Z764,Z4013,Z764,Z764⟩,Z1581,Z2418,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨Z291,Z3443,Z291,Z291⟩,(R u84 Z1009 84),Z1865,Z2627⟩,⟨⟨Z477,Z3689,Z477,Z477⟩,(R Z1203 u20 20),(R u121 Z2109 121),(R Z2778 u62 62)⟩,⟨⟨Z635,Z3839,Z635,Z635⟩,Z1400,(R u37 Z2278 37),(R u57 Z2928 57)⟩,⟨⟨Z791,Z4053,Z791,Z791⟩,Z1603,(R (R Z2460 u44 44) u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3547,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,(R u37 Z1908 37),Z2658⟩,⟨⟨(R Z515 u3 3),Z3724,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u84 Z1227 84),(R Z2166 u122 122),Z2815⟩,⟨⟨Z685,Z3882,Z685,Z685⟩,(R Z1495 u94 94),Z2330,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z827 1),Z4076,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z1658 u92 92) u94 94),Z2482,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3308,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u65 Z847 65),Z4107,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1727,Z2487⟩,⟨⟨(R u71 Z361 71),Z3566,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1081 30),(R u101 Z1933 101),Z2675⟩,⟨⟨Z525,Z3746,Z525,Z525⟩,(R u57 (R u26 Z1242 26) 57),Z2185,(R Z2830 u39 39)⟩,⟨⟨(R Z703 u94 94),Z3943,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 (R u26 Z1501 26) 30),Z2344,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z4142,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1759 u97 97),Z2551⟩,⟨⟨(R u65 Z415 65),Z3613,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1126 u94 94),Z2030,(R u84 Z2691 84)⟩,⟨⟨Z567,Z3780,Z567,Z567⟩,(R (R u26 Z1312 26) u58 58),Z2221,Z2875⟩,⟨⟨(R u71 Z740 71),Z3976,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1563,Z2389,(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3401,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),(R (R Z4160 u62 62) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1831,(R Z2593 u122 122)⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,(R u71 Z1171 71),(R u57 Z2067 57),Z2748⟩,⟨⟨(R Z596 u92 92),Z3825,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1386,Z2264,Z2910⟩,⟨⟨Z773,Z4035,Z773,Z773⟩,Z1586,(R Z2430 u103 103),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3469,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u84 Z1020 84) u92 92),Z1870,Z2643⟩,⟨⟨(R Z490 u90 90),Z3707,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u84 Z1213 84),(R (R Z2138 u44 44) u58 58),Z2792⟩,⟨⟨(R Z647 u69 69),Z3859,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u26 Z1410 26),(R u101 Z2304 101),(R u121 Z2938 121)⟩,⟨⟨Z798,Z4060,Z798,Z798⟩,(R u30 Z1608 30),Z2468,Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z3314 u126 126),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z864,(R (R Z4112 u62 62) u126 126),Z864,Z864⟩,(R Z1734 u33 33),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z366 71),Z3572,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1093 30),(R u101 Z1938 101),Z2679⟩,⟨⟨Z535,Z3754,Z535,Z535⟩,(R u57 Z1250 57),(R Z2194 u44 44),Z2841⟩,⟨⟨(R u7 Z710 7),Z3955,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u26 Z1511 26) 30),Z2356,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3341,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),Z4146,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1765,(R Z2563 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3617,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),Z2051,Z2700⟩,⟨⟨(R Z571 u44 44),Z3786,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1358,Z2252,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z748 71),Z4001,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1568,(R Z2404 u39 39),Z3083⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3430,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z997 84),Z4164,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1844 u44 44),Z2613⟩,⟨⟨(R u26 Z457 26),Z3660,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1177,(R u57 Z2080 57),Z2760⟩,⟨⟨(R Z620 u5 5),Z3829,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1390 u92 92),Z2268,(R u57 Z2921 57)⟩,⟨⟨Z778,Z4043,Z778,Z778⟩,Z1591,Z2437,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3491,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,(R u101 Z1891 101),Z2647⟩,⟨⟨Z497,Z3713,Z497,Z497⟩,(R u84 Z1220 84),(R (R Z2143 u44 44) u58 58),(R Z2803 u126 126)⟩,⟨⟨(R u30 Z662 30),Z3863,(R u30 Z662 30),(R u30 Z662 30)⟩,(R u30 Z1457 30),(R u101 Z2313 101),(R u121 Z2942 121)⟩,⟨⟨Z802,Z4067,Z802,Z802⟩,Z1641,Z2473,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z881 26),Z4134,(R u26 Z881 26),(R u26 Z881 26)⟩,Z1751,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z370 71),Z3578,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1106,Z1957,(R u84 Z2683 84)⟩,⟨⟨(R Z544 u67 67),Z3759,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1274 121),Z2201,(R Z2855 u103 103)⟩,⟨⟨(R u7 Z720 7),Z3961,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u30 Z1524 30) u62 62),Z2368,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z159,Z3359,Z159,Z159⟩,⟨Z935,(R (R Z4151 u62 62) u126 126),Z935,Z935⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2573⟩,⟨⟨Z436,Z3632,Z436,Z436⟩,(R u7 Z1146 7),Z2055,Z2722⟩,⟨⟨Z576,Z3792,Z576,Z576⟩,Z1364,Z2256,Z2888⟩,⟨⟨Z758,Z4009,Z758,Z758⟩,Z1574,Z2412,(R (R Z3100 u92 92) u122 122)⟩⟩,⟨⟨⟨Z288,Z3436,Z288,Z288⟩,(R u84 Z1003 84),Z1858,Z2619⟩,⟨⟨Z467,Z3666,Z467,Z467⟩,Z1197,(R u121 Z2100 121),Z2772⟩,⟨⟨Z628,Z3833,Z628,Z628⟩,(R u26 Z1395 26),Z2274,(R u57 Z2925 57)⟩,⟨⟨Z787,(R (R Z4048 u62 62) u126 126),Z787,Z787⟩,Z1597,(R (R Z2456 u44 44) u64 64),Z3227⟩⟩,⟨⟨⟨Z334,Z3505,Z334,Z334⟩,Z1056,Z1905,Z2652⟩,⟨⟨Z509,Z3719,Z509,Z509⟩,Z1224,Z2158,Z2808⟩,⟨⟨Z679,Z3875,Z679,Z679⟩,Z1489,(R u101 Z2322 101),Z2999⟩,⟨⟨Z811,Z4073,Z811,Z811⟩,(R (R Z1655 u92 92) u94 94),Z2479,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R (R Z4138 u62 62) u126 126),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1755,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z392 1),Z3601,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1121,Z2025,Z2687⟩,⟨⟨Z548,Z3764,Z548,Z548⟩,(R u121 Z1280 121),Z2217,Z2862⟩,⟨⟨Z728,Z3971,Z728,Z728⟩,Z1558,Z2382,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3386,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z945 84),(R (R Z4156 u62 62) u126 126),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2589 u122 122)⟩,⟨⟨(R u26 Z446 26),Z3645,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1163 71),(R Z2059 u103 103),(R u101 Z2736 101)⟩,⟨⟨Z590,Z3820,Z590,Z590⟩,Z1379,Z2260,Z2902⟩,⟨⟨Z765,Z4014,Z765,Z765⟩,Z1582,Z2420,Z3105⟩⟩,⟨⟨⟨Z293,Z3445,Z293,Z293⟩,(R u84 Z1012 84),Z1866,Z2632⟩,⟨⟨Z479,Z3696,Z479,Z479⟩,(R Z1205 u20 20),Z2117,Z2780⟩,⟨⟨Z637,Z3840,Z637,Z637⟩,Z1401,(R u37 Z2281 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z794,Z4056,Z794,Z794⟩,Z1604,(R (R Z2461 u44 44) u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3550,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1072 u69 69),(R u37 Z1910 37),Z2659⟩,⟨⟨(R Z519 u3 3),Z3733,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1228,(R Z2167 u122 122),Z2817⟩,⟨⟨(R Z699 u94 94),Z3883,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1496 u94 94),Z2333,(R u57 Z3003 57)⟩,⟨⟨Z833,(R (R Z4077 u62 62) u126 126),Z833,Z833⟩,Z1712,Z2483,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3309,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4108,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1728,Z2488⟩,⟨⟨(R u71 Z362 71),Z3568,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1085 30),(R u101 Z1934 101),Z2676⟩,⟨⟨Z526,Z3750,Z526,Z526⟩,(R u57 (R u26 Z1244 26) 57),Z2188,Z2833⟩,⟨⟨(R Z704 u94 94),Z3945,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 (R u26 Z1505 26) 30),Z2347,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z4143,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1760 u97 97),Z2557⟩,⟨⟨(R u65 Z418 65),Z3614,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1127 u94 94),Z2031,(R u84 Z2692 84)⟩,⟨⟨(R Z568 u44 44),Z3782,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1341,Z2222,Z2878⟩,⟨⟨(R u71 Z742 71),Z3977,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1564,Z2392,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z185,Z3424,Z185,Z185⟩,⟨Z958,Z4161,Z958,Z958⟩,(R Z1839 u44 44),Z2594⟩,⟨⟨(R u26 Z454 26),Z3654,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1172 71),(R u57 Z2070 57),Z2753⟩,⟨⟨(R Z597 u92 92),Z3826,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1387,Z2265,Z2911⟩,⟨⟨Z775,Z4038,Z775,Z775⟩,Z1588,(R Z2432 u103 103),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3477,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1875 37),Z2644⟩,⟨⟨(R Z491 u90 90),Z3708,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u84 Z1215 84),(R (R Z2140 u44 44) u58 58),Z2795⟩,⟨⟨(R Z651 u69 69),Z3860,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1413,(R u101 Z2307 101),(R u121 Z2939 121)⟩,⟨⟨Z799,Z4061,Z799,Z799⟩,(R u30 Z1609 30),Z2469,Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3316 u126 126),Z35,Z35⟩,⟨(R u26 Z869 26),Z4113,(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z1735 u33 33),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z367 71),Z3574,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1094 30),(R u101 Z1939 101),(R u84 Z2680 84)⟩,⟨⟨Z538,Z3756,Z538,Z538⟩,(R u57 Z1251 57),(R Z2195 u44 44),Z2843⟩,⟨⟨(R u7 Z713 7),Z3957,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 (R u26 Z1512 26) 30),Z2359,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z87,Z3351,Z87,Z87⟩,⟨Z917,Z4147,Z917,Z917⟩,Z1773,(R Z2565 u58 58)⟩,⟨⟨(R u65 Z427 65),Z3618,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1137 7),Z2052,(R u37 Z2703 37)⟩,⟨⟨(R Z572 u44 44),Z3787,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1359,Z2253,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z749 71),Z4002,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1569,(R Z2408 u39 39),Z3084⟩⟩,⟨⟨⟨Z284,Z3432,Z284,Z284⟩,⟨(R u84 Z999 84),(R (R Z4165 u62 62) u126 126),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1853,Z2615⟩,⟨⟨Z458,Z3661,Z458,Z458⟩,Z1182,(R Z2086 u33 33),Z2765⟩,⟨⟨(R Z621 u5 5),Z3830,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1391 u92 92),Z2269,(R u57 Z2922 57)⟩,⟨⟨Z779,Z4044,Z779,Z779⟩,Z1592,Z2439,Z3211⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3498,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u101 Z1892 101),Z2648⟩,⟨⟨Z499,Z3715,Z499,Z499⟩,(R u84 Z1221 84),Z2145,(R Z2804 u126 126)⟩,⟨⟨(R u30 Z664 30),Z3864,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1473,(R u101 Z2316 101),(R u121 Z2943 121)⟩,⟨⟨Z803,Z4070,Z803,Z803⟩,Z1642,Z2475,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z882 26),Z4135,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1752,(R u121 Z2523 121)⟩,⟨⟨Z386,Z3579,Z386,Z386⟩,Z1108,Z2011,Z2684⟩,⟨⟨(R Z545 u67 67),Z3760,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1276 121),Z2203,(R Z2856 u103 103)⟩,⟨⟨(R u7 Z722 7),Z3964,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1553,Z2370,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3382,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R Z938 u3 3) u20 20),Z4153,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z1799,Z2579⟩,⟨⟨Z440,Z3633,Z440,Z440⟩,(R u7 Z1148 7),Z2056,(R u101 Z2729 101)⟩,⟨⟨Z577,Z3801,Z577,Z577⟩,Z1365,Z2257,Z2890⟩,⟨⟨Z759,Z4010,Z759,Z759⟩,Z1577,Z2414,(R (R Z3101 u92 92) u122 122)⟩⟩,⟨⟨⟨Z289,Z3437,Z289,Z289⟩,(R u84 Z1006 84),Z1859,Z2620⟩,⟨⟨Z470,Z3668,Z470,Z470⟩,Z1198,(R u121 Z2102 121),Z2776⟩,⟨⟨Z631,Z3835,Z631,Z631⟩,(R u26 Z1397 26),Z2275,(R u57 Z2926 57)⟩,⟨⟨Z788,Z4049,Z788,Z788⟩,Z1598,(R Z2457 u44 44),Z3231⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3506,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u37 Z1906 37),Z2653⟩,⟨⟨Z512,Z3721,Z512,Z512⟩,(R u84 Z1225 84),Z2161,Z2811⟩,⟨⟨Z680,Z3880,Z680,Z680⟩,Z1490,Z2325,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z814 1),Z4074,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1656 u94 94),Z2480,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z4139,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1756,(R Z2537 u97 97)⟩,⟨⟨(R u1 Z398 1),Z3603,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1123 u94 94),Z2026,(R u84 Z2688 84)⟩,⟨⟨Z551,Z3775,Z551,Z551⟩,(R u30 (R u26 Z1293 26) 30),Z2218,Z2865⟩,⟨⟨(R u71 Z733 71),Z3972,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1559,Z2383,Z3050⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3388,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z947 84),Z4157,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1818,Z2590⟩,⟨⟨Z447,Z3649,Z447,Z447⟩,(R u71 Z1165 71),(R Z2060 u103 103),(R u101 Z2740 101)⟩,⟨⟨(R Z593 u92 92),Z3821,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1381,Z2261,Z2906⟩,⟨⟨Z768,(R (R Z4015 u62 62) u126 126),Z768,Z768⟩,Z1583,Z2421,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3446,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1017 84) u92 92),Z1867,Z2639⟩,⟨⟨Z481,Z3701,Z481,Z481⟩,(R u84 Z1209 84),Z2122,Z2783⟩,⟨⟨Z641,Z3841,Z641,Z641⟩,Z1404,(R u37 Z2287 37),(R u121 Z2935 121)⟩,⟨⟨Z795,Z4057,Z795,Z795⟩,Z1605,Z2463,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3551,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),(R u37 Z1911 37),Z2661⟩,⟨⟨Z520,Z3742,Z520,Z520⟩,Z1232,(R Z2168 u122 122),Z2821⟩,⟨⟨Z700,Z3884,Z700,Z700⟩,(R Z1497 u94 94),Z2336,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z840 65),Z4078,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1723,Z2484,Z3299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447149 ok2447149)
