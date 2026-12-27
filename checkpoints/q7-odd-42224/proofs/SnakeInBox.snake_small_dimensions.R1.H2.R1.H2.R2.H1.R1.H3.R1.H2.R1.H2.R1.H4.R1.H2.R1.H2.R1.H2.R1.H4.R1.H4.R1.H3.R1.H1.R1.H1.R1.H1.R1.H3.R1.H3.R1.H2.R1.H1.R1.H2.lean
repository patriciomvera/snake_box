import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3375485) (lf 141839281831940) (lf 141839281831940)) (lf 6912548903) (lf 181426532859980) (lf 13429720636300764741676)) (node (lf 5436219409) (lf 3288719399) (lf 990910679573217428) (lf 1007675)) (node (lf 10404368998033204142098) (lf 12148170917) (lf 123709890928797) (lf 3244315)) (node (lf 53330676293649) (lf 516155) (lf 13134568224772871192612) (lf 3457353))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 15906513101) (lf 9298226494919463764140)) (node (lf 10134659219) (lf 8781505959783715651750) (lf 6510288969) (lf 139104127525053)) (node (lf 85837127537679366701088780) (lf 1573032) (lf 6510338079) (lf 3326247)) (node (lf 2886000675) (lf 12953575585) (lf 128108608413863) (lf 3375445))) (node (node (lf 110512261177481) (lf 10994736874783114616866) (lf 15101206729) (lf 130857723298000)) (node (lf 5704687637) (lf 106114751766697) (lf 16846151899) (lf 3293443)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 123710025113761) (lf 3391797)) (node (lf 29139809902597) (lf 125907840344261) (lf 128108608659625) (lf 3514795))) (node (node (lf 918828892453707908) (lf 59926403915789) (lf 48933972369477) (lf 2023603)) (node (lf 253975) (lf 417811) (lf 53332555702301) (lf 3162383)) (node (lf 14966579351) (lf 139100905971885) (lf 15504023779) (lf 3350935)) (node (lf 125905692598437) (lf 40136939708425) (lf 16040960235) (lf 3359083)))) (node (node (node (node (lf 10872832132) (lf 3473789) (lf 10872832132) (lf 10872832132)) (lf 127004935774371) (lf 15705260236) (lf 139104127639781)) (node (lf 14026940557) (lf 4228243495) (lf 16577716441) (lf 16980598971)) (node (lf 102815008792731) (lf 846776247694688404) (lf 139103053717709) (lf 3391773)) (node (lf 123708011454623) (lf 516127) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 15906611405) (lf 7449927727)) (node (lf 7748434236364146507923) (lf 35737416622121) (lf 123709622493385) (lf 1139548160517701820)) (node (lf 88521223397525) (lf 94905178124557991190806554) (lf 15101321375) (lf 3457321)) (node (lf 12013838499) (lf 12953460897) (lf 8781695141208057757862) (lf 3490133))) (node (node (lf 1155085) (lf 102815948431523) (lf 1008921229187940496) (lf 130857454665904)) (node (lf 99516339626131) (lf 12953460909) (lf 9224371956933029675162) (lf 3416479)) (node (lf 2080595991) (lf 103916399665309) (lf 1013431976714764496) (lf 3522869)) (node (lf 55528894341157) (lf 125908377247941) (lf 15638241481) (lf 3391845))) (node (node (lf 1433745) (lf 11068532859376786243596) (lf 12544200349672429731908) (lf 1859795)) (node (lf 1543675913) (lf 12148170915) (lf 68725718556701) (lf 3293455)) (node (lf 2214846493) (lf 9298010295745849426076) (lf 15504007331) (lf 3506497)) (node (lf 99517413499013) (lf 57729259970569) (lf 16846282987) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 126455515512999) (lf 7315529805) (lf 15906676941)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 1108007568621060246) (lf 2072701)) (node (lf 120409073885339) (lf 170428463464486) (lf 9298167940976811344076) (lf 3178785)) (node (lf 123708011454609) (lf 105015844126878) (lf 1892455) (lf 3342667))) (node (node (node (lf 2751537157) (lf 1572928) (lf 2751537157) (lf 2751537157)) (lf 11342749833) (lf 53331750395977) (lf 16040911023)) (node (lf 5704425491) (lf 35737416572945) (lf 6241869851) (lf 210014908956734)) (node (lf 103914654638229) (lf 138001260044443) (lf 12986944728738600517712) (lf 3375405)) (node (lf 1351717) (lf 55530505183301) (lf 1908841) (lf 3211615))) (node (node (lf 24740957888517) (lf 1053937981860438178) (lf 1522266157712302098) (lf 1007667)) (node (lf 117108525670533) (lf 12953460881) (lf 53332555816989) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 139100906021021) (lf 1013431976446263456) (lf 3473719)) (node (lf 95119098552483) (lf 1026932878649892996) (lf 1049465172316979368) (lf 3539301))) (node (node (lf 1140957193) (lf 130303739076749) (lf 12544200349672429617172) (lf 2023655)) (node (lf 1261056276323024916) (lf 1482805) (lf 123709890978005) (lf 3490067)) (node (lf 2214830097) (lf 4362592315) (lf 59930162520133) (lf 3227973)) (node (lf 6641602578041397330052) (lf 99135754527527676485877768) (lf 1941613) (lf 3359091)))) (node (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 57727112241189) (lf 7315496973) (lf 15906480301)) (node (lf 5570207763) (lf 16040452267) (lf 1777753) (lf 1711436586065690716)) (node (lf 981886983952621714) (lf 12953493673) (lf 9298154428528259072156) (lf 3457315)) (node (lf 1008911880453062800) (lf 175926223028256) (lf 13208364209916567371814) (lf 3342673))) (node (node (node (lf 4899086345) (lf 1867876) (lf 4899086345) (lf 4899086345)) (lf 32438747504683) (lf 1513262256791060496) (lf 16040960177)) (node (lf 3557007381) (lf 106114751783085) (lf 14832853203) (lf 3195139)) (node (lf 8117288054694580748428) (lf 9224227824150619963546) (lf 12986944727638820388896) (lf 3359023)) (node (lf 55528894275619) (lf 55531042086981) (lf 57731139051561) (lf 3375457))) (node (node (lf 95118293049477) (lf 59926672416811) (lf 1794259) (lf 1666398938913718322)) (node (lf 954862087049461892) (lf 3557187619) (lf 53332555767885) (lf 3383707)) (node (lf 10671579287) (lf 106115557073053) (lf 7181475939) (lf 3391803)) (node (lf 125905692565667) (lf 21878325319) (lf 7315742763) (lf 3457383))) (node (node (lf 3288473609) (lf 8707709974640019669132) (lf 121510599237781) (lf 8389615707)) (node (lf 1269787) (lf 1387137825643986964) (lf 121510733455517) (lf 3490073)) (node (lf 53330676293661) (lf 4362592303) (lf 59930162274341) (lf 3227975)) (node (lf 2751782947) (lf 8560226109437932765320) (lf 68726792429645) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (lf 6912532515) (lf 1794253) (lf 15906726117)) (node (lf 82209907429036952849055752) (lf 7449485359) (lf 972894631594852500) (lf 8255135803)) (node (lf 10404369013426501156891) (lf 103915996995733) (lf 139103322218701) (lf 3277083)) (node (lf 87046201075363972919820304) (lf 4228341807) (lf 13134568226422339960868) (lf 3490121))) (node (node (node (lf 11074183301) (lf 1376296) (lf 11074183301) (lf 11074183301)) (lf 57727649128457) (lf 14832738501) (lf 1957999)) (node (lf 10403094675) (lf 1450033) (lf 15101272277) (lf 139105000063196)) (node (lf 10478164982626875818004) (lf 11585104751532957909034) (lf 1576312652513886238) (lf 3375401)) (node (lf 87650737709102135901454371) (lf 12953559217) (lf 131407143526567) (lf 3391829))) (node (node (lf 92368641532036) (lf 96218878664867) (lf 123709085524113) (lf 130857723297968)) (node (lf 46731190509573) (lf 97318390276241) (lf 14967070875) (lf 3326211)) (node (lf 2214846487) (lf 106115557187741) (lf 123709890961617) (lf 3424565)) (node (lf 55528894308389) (lf 125908377215173) (lf 15638257865) (lf 3539297))) (node (node (lf 385041) (lf 11068262641749675245580) (lf 51132995625029) (lf 2056419)) (node (lf 10671546515) (lf 3959840803) (lf 68725987057693) (lf 3211535)) (node (lf 14966841503) (lf 139100905971869) (lf 15772459235) (lf 3375425)) (node (lf 99517145063557) (lf 44535120453641) (lf 15906726115) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1679437) (lf 130307900350637)) (node (lf 10805715081) (lf 7449468967) (lf 14564253847) (lf 16846250171)) (node (lf 120407194837147) (lf 4228276263) (lf 121510330736797) (lf 3490077)) (node (lf 106113677893777) (lf 106115691405487) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 1140924421) (lf 1474612) (lf 1140924421) (lf 1140924421)) (lf 10920940892388331929608) (lf 14832738445) (lf 1648378493627318318)) (node (lf 1220629) (lf 35737416605737) (lf 123159866671304) (lf 139104060407996)) (node (lf 88521223397517) (lf 105015911211163) (lf 14967070879) (lf 3506473)) (node (lf 11476983971) (lf 869299194305052832) (lf 9076843046387410583718) (lf 3539285))) (node (node (lf 15944059559941) (lf 129205167038635) (lf 1728595) (lf 129757943038128)) (node (lf 117108525670547) (lf 11879686289) (lf 1810525) (lf 3424517)) (node (lf 6375596059) (lf 139100906021045) (lf 8302034753247350751392) (lf 3359031)) (node (lf 55528357404677) (lf 117111747289221) (lf 15638241449) (lf 3424613))) (node (node (lf 1433759) (lf 97318390292645) (lf 12544200349672429731860) (lf 1859763)) (node (lf 2214780937) (lf 12148170899) (lf 68725718491165) (lf 3326223)) (node (lf 4362346527) (lf 1564735) (lf 15772442787) (lf 3522881)) (node (lf 125906229502117) (lf 99135754527527676485877828) (lf 16040943787) (lf 3309935)))) (node (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 126455515504802) (lf 5436448781) (lf 15906676909)) (node (lf 1204243) (lf 16040468655) (lf 1108004269683425430) (lf 1711436586065690716)) (node (lf 102815008776339) (lf 170428463464470) (lf 8265136760400524181660) (lf 3359011)) (node (lf 1008894837821505680) (lf 1581121) (lf 61029942616103) (lf 3457357))) (node (node (node (lf 4899020805) (lf 1638472) (lf 4899020805) (lf 4899020805)) (lf 15637749925) (lf 53331750395921) (lf 131407344877742)) (node (lf 46731190509587) (lf 11215841098488869093392) (lf 6376087579) (lf 1720442135247568958)) (node (lf 121506840682645) (lf 7010609527555859234970) (lf 106389051217826615441096736) (lf 3391789)) (node (lf 24741763391523) (lf 55531042054213) (lf 57731273498697) (lf 3277151))) (node (node (lf 42334217805837) (lf 1053944579064422562) (lf 1745107) (lf 811091)) (node (lf 117110136348821) (lf 1466419) (lf 68725718605909) (lf 3514795)) (node (lf 10805829783) (lf 106115557138605) (lf 1013430876934635680) (lf 3506487)) (node (lf 99517145063587) (lf 1026937276964839556) (lf 1925227) (lf 3359079))) (node (node (lf 3288473613) (lf 6936768500368374268044) (lf 121510599237843) (lf 2056315)) (node (lf 1261056275651919880) (lf 1387137825643986964) (lf 139103322218715) (lf 3375385)) (node (lf 4362346525) (lf 4362592303) (lf 59930162520101) (lf 3342661)) (node (lf 8412490009117514285188) (lf 99135754527527676485861384) (lf 68726792478821) (lf 3391859)))) (node (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 100344827939109294114897932) (lf 139104127590605)) (node (lf 1812127763) (lf 12819226791) (lf 53332287332425) (lf 208915598770268)) (node (lf 1286173) (lf 12886376616) (lf 9298167940976408625308) (lf 3178789)) (node (lf 1335331) (lf 1441187619047604256) (lf 13208337187768711561254) (lf 3227987))) (node (node (node (lf 4899282953) (lf 1884262) (lf 4899282953) (lf 4899282953)) (lf 32438613270563) (lf 14027432137) (lf 15906709713)) (node (lf 5704491029) (lf 11879702701) (lf 16846135515) (lf 3227907)) (node (lf 8117414157133615939732) (lf 9224218816401005428890) (lf 123710025212113) (lf 3408175)) (node (lf 29140078370853) (lf 55531042021381) (lf 1621353597059760200) (lf 3408225))) (node (node (lf 112711552966797) (lf 59926403964965) (lf 1728659) (lf 2056439)) (node (lf 1237015) (lf 3557187603) (lf 68725987057749) (lf 3178761)) (node (lf 12819095707) (lf 139101174472877) (lf 6778806307) (lf 3440955)) (node (lf 125906229436579) (lf 15503794375) (lf 7449960547) (lf 3539303))) (node (node (lf 5435957257) (lf 8707709976289488437388) (lf 119311307415701) (lf 8389615675)) (node (lf 32437673631771) (lf 1387137825643986964) (lf 139103053766813) (lf 3522841)) (node (lf 4362346513) (lf 4362592287) (lf 13134568226422340206660) (lf 3342663)) (node (lf 56627600613411) (lf 8560262142083443769480) (lf 68726792429613) (lf 3449251))))) (node (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (lf 6912598055) (lf 1925325) (lf 16980484331)) (node (lf 9731940489) (lf 3154468903) (lf 990909030104334484) (lf 16980599019)) (node (lf 10404369013426501148690) (lf 12148056213) (lf 123709890863261) (lf 3326235)) (node (lf 106113677910173) (lf 4228341791) (lf 130307497435301) (lf 3539273))) (node (node (node (lf 13221666949) (lf 116559775957036) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 15906480325) (lf 7449960551)) (node (lf 10403111059) (lf 26941189365801) (lf 14564368585) (lf 139105000063164)) (node (lf 10478164982626875817996) (lf 11585104751532957909018) (lf 15101321435) (lf 3408169)) (node (lf 11208532131) (lf 12953559201) (lf 9076870068535266394310) (lf 3424597))) (node (node (lf 109960827576452) (lf 102816082665643) (lf 14027399313) (lf 1071986469257216176)) (node (lf 46732801187861) (lf 11879686313) (lf 14698569883) (lf 3350935)) (node (lf 4228128799) (lf 139101174472891) (lf 123709890896033) (lf 3473717)) (node (lf 55528088969221) (lf 117111478853765) (lf 15638257833) (lf 3195235))) (node (node (lf 148437157003280) (lf 11068532859376786292772) (lf 51132995624981) (lf 2056403)) (node (lf 10604437650) (lf 3959840787) (lf 68725718556749) (lf 3244303)) (node (lf 8191210140627843104918) (lf 139100905906333) (lf 15369789603) (lf 3408193)) (node (lf 125906229469349) (lf 44535120437257) (lf 16846266603) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 127005338427555) (lf 5436448837) (lf 139104127639725)) (node (lf 11879456905) (lf 7449600047) (lf 1108007568621060294) (lf 16846119099)) (node (lf 102814874558611) (lf 3422871575) (lf 139103053717661) (lf 3522845)) (node (lf 123705863938193) (lf 106115691405471) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 22541129293829) (lf 1523770) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331913224) (lf 8707854109071898083468) (lf 16040943847)) (node (lf 1946329107) (lf 26941055115281) (lf 1794139) (lf 210014909087838)) (node (lf 121506840682651) (lf 138001528610971) (lf 123160269373598) (lf 3522857)) (node (lf 12013854883) (lf 1613893) (lf 9076870068535266164902) (lf 3359067))) (node (node (lf 24740152582149) (lf 129205167055019) (lf 6107603027) (lf 1007715)) (node (lf 117110136283283) (lf 12953460905) (lf 53332555817045) (lf 3449251)) (node (lf 4228112407) (lf 103916399599773) (lf 1013431976714764448) (lf 3408183)) (node (lf 55528894275589) (lf 125908377182341) (lf 128108474212521) (lf 3457381))) (node (node (lf 11678236816) (lf 103915460059301) (lf 12544182333624451366932) (lf 1728691)) (node (lf 5972959255) (lf 12550824099) (lf 105180088500219139439820828) (lf 3490065)) (node (lf 6509830175) (lf 4362592315) (lf 1876069) (lf 3547567)) (node (lf 125905692565637) (lf 99135164195684672269221896) (lf 16846250155) (lf 3342703)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3441023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 5167947789) (lf 16980484301)) (node (lf 1543675923) (lf 11745452199) (lf 1108007568620961942) (lf 208915598884972)) (node (lf 120409073868947) (lf 170427658059798) (lf 9298167940976811344028) (lf 3391779)) (node (lf 1008911880453079196) (lf 1441187619047604256) (lf 61029808365607) (lf 3178833))) (node (node (node (lf 40134925950981) (lf 1736788) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 53331750363153) (lf 16040960233)) (node (lf 46732801122323) (lf 11215908654132681342992) (lf 104576584825608357357961242) (lf 3162371)) (node (lf 121506840682637) (lf 9224227824150620029098) (lf 12986944728738600517664) (lf 3457325)) (node (lf 55528088969251) (lf 46734143692805) (lf 57731273498665) (lf 3318163))) (node (node (lf 95117487743109) (lf 1417261) (lf 14698586323) (lf 811059)) (node (lf 117110136283269) (lf 434227) (lf 51133398294557) (lf 3522821)) (node (lf 12819112095) (lf 106115557138589) (lf 1859683) (lf 3522871)) (node (lf 125905424130211) (lf 1630279) (lf 7449976939) (lf 3408231))) (node (node (lf 5435957261) (lf 8707709976289488486564) (lf 119311307530437) (lf 1024123)) (node (lf 1261056276323024904) (lf 169328347856932) (lf 123709890977949) (lf 3408153)) (node (lf 6509830173) (lf 4362592287) (lf 55531981545509) (lf 3162439)) (node (lf 8412526037914533249156) (lf 119311039013063) (lf 59930565189677) (lf 3424627)))) (node (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 57727649128487) (lf 14027432133) (lf 139104127590573)) (node (lf 5570224147) (lf 16040452263) (lf 6510288981) (lf 139105067180221)) (node (lf 51129237069837) (lf 1573044) (lf 1826911) (lf 3211559)) (node (lf 2617548835) (lf 175926222913568) (lf 13208364209366475784230) (lf 3277139))) (node (node (node (lf 9740205152083120300036) (lf 2064508) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 58826892337187) (lf 15101206733) (lf 15906709681)) (node (lf 3556941829) (lf 11879702697) (lf 14832853147) (lf 3252619)) (node (lf 8117414157133615939724) (lf 9224227823600260169882) (lf 123710025212065) (lf 3309873)) (node (lf 24741763391493) (lf 11953940561512800755716) (lf 15638257893) (lf 3440993))) (node (node (lf 918820095555379332) (lf 59926403964941) (lf 14698569875) (lf 2023651)) (node (lf 2080563219) (lf 483379) (lf 53332555767837) (lf 3211529)) (node (lf 14966579355) (lf 139101174472861) (lf 6913024035) (lf 3473723)) (node (lf 99517413531813) (lf 15436677319) (lf 7449960491) (lf 3211625))) (node (node (lf 3288604689) (lf 1433647) (lf 121510330671253) (lf 1007723)) (node (lf 32437539397651) (lf 169328347742228) (lf 123709890928845) (lf 3162395)) (node (lf 6509830161) (lf 4228341807) (lf 13134568226422340206628) (lf 3408201)) (node (lf 3154452519) (lf 8560262142083443753096) (lf 59930162339885) (lf 3187075))))) (node (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 10847144907794660253730) (lf 1925339) (lf 15906726061)) (node (lf 10805715085) (lf 7449468971) (lf 990910679573102740) (lf 16980599003)) (node (lf 87421711769747) (lf 103915996881045) (lf 139103322218653) (lf 3375389)) (node (lf 123705863954589) (lf 516143) (lf 1062977070778040516) (lf 3162443))) (node (node (node (lf 13221798021) (lf 1409068) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 13758931085) (lf 7449960495)) (node (lf 14161240211) (lf 35737416622125) (lf 15101272265) (lf 139104999932092)) (node (lf 10478164982626875768844) (lf 11585104749883086422042) (lf 123710025195679) (lf 3424553)) (node (lf 11476967587) (lf 106115557105825) (lf 9076870068535266394278) (lf 3473749))) (node (node (lf 109962438189188) (lf 129204361732267) (lf 15101206673) (lf 130857723101360)) (node (lf 46732801122309) (lf 106114751766673) (lf 16846119067) (lf 3391749)) (node (lf 6375612447) (lf 103916399665325) (lf 123709622460577) (lf 3506485)) (node (lf 29140078338053) (lf 125907571875973) (lf 128108608430249) (lf 3375461))) (node (node (lf 1302673) (lf 11068532857727317475340) (lf 46734814781461) (lf 2056371)) (node (lf 2214780949) (lf 12550840499) (lf 51132995575837) (lf 3260687)) (node (lf 1318945) (lf 7084401006900703232156) (lf 15772475619) (lf 3440961)) (node (lf 125905424130181) (lf 48933166948361) (lf 15906726059) (lf 3244399)))) (node (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (lf 95668787273890) (lf 6241787981) (lf 16980484325)) (node (lf 14027202705) (lf 91277957943850287122169894) (lf 999917878626533526) (lf 1135045110511911098)) (node (lf 120407060603027) (lf 4228177943) (lf 139103053652125) (lf 3522847)) (node (lf 123708011454621) (lf 105565935485086) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 40133315338245) (lf 116561118134336) (lf 40133315338245) (lf 40133315338245)) (lf 11879653541) (lf 1712209) (lf 16040943791)) (node (lf 3556941843) (lf 35737416605713) (lf 6376104027) (lf 210014909087806)) (node (lf 121506572230797) (lf 102816351084699) (lf 1843297) (lf 3309867)) (node (lf 8338730055520019054755) (lf 46734412161093) (lf 9076870067985174806694) (lf 3277149))) (node (node (lf 24740957921293) (lf 129205167022243) (lf 5704933395) (lf 1007699)) (node (lf 99516339626117) (lf 11879653521) (lf 68725987057755) (lf 3457285)) (node (lf 6375596055) (lf 139100906021037) (lf 1013431976714698912) (lf 3424567)) (node (lf 88255274378863047984037892) (lf 954875284611965060) (lf 15638012073) (lf 3506533))) (node (node (lf 1187857) (lf 130303739125925) (lf 12544200348022960848916) (lf 1126035161941164210)) (node (lf 10330573015638220111880) (lf 12550824083) (lf 105181121531399715726917660) (lf 3358995)) (node (lf 53330676293663) (lf 35738356244511) (lf 57731139264581) (lf 3178821)) (node (lf 125906229436549) (lf 99135754527523827993837576) (lf 9224444023324234498218) (lf 3482023)))) (node (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 7315628109) (lf 16980484269)) (node (lf 1812111379) (lf 12819226795) (lf 1108007568218308758) (lf 208915598884956)) (node (lf 981871590655615122) (lf 170428463366166) (lf 9298167940976811278492) (lf 3424547)) (node (lf 1008911880453079184) (lf 175926223028272) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 2751602697) (lf 1835104) (lf 2751602697) (lf 2751602697)) (lf 1400875) (lf 1513254010118275088) (lf 16040960209)) (node (lf 1946329093) (lf 97318524526761) (lf 14967087323) (lf 3187075)) (node (lf 6936696433977169445004) (lf 9224227824150620029082) (lf 12986944728738332016672) (lf 3522861)) (node (lf 29140078338083) (lf 55530236715013) (lf 57731273269289) (lf 3342687))) (node (node (lf 95118293082253) (lf 26941055131685) (lf 14295916691) (lf 679987)) (node (lf 810733704834072708) (lf 3959857203) (lf 68725718605853) (lf 3547567)) (node (lf 14966595743) (lf 139101174472885) (lf 6913040483) (lf 3359035)) (node (lf 99517413499043) (lf 21878079559) (lf 7315742819) (lf 3424615))) (node (node (lf 2214731785) (lf 8707709976289488486540) (lf 121510599237829) (lf 8389615723)) (node (lf 1261056276323008520) (lf 169328347856916) (lf 139103053766869) (lf 3424537)) (node (lf 53328528777233) (lf 532543) (lf 59930430971973) (lf 3211591)) (node (lf 1368103) (lf 8560262142083443769540) (lf 68726792478765) (lf 3539315)))) (node (node (node (node (lf 11074117765) (lf 1277980) (lf 11074117765) (lf 11074117765)) (lf 57727112241161) (lf 14832771277) (lf 139104127393965)) (node (lf 82814444134824463330082835) (lf 16040583343) (lf 5973385289) (lf 139105067049149)) (node (lf 10477894764999764770828) (lf 1474728) (lf 6510338139) (lf 3309863)) (node (lf 2885984291) (lf 12953575601) (lf 131407277777095) (lf 3342675))) (node (node (lf 110510650499205) (lf 58827831877675) (lf 14027432081) (lf 15906513073)) (node (lf 5704425477) (lf 12953460911) (lf 14967070931) (lf 3285391)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 123710025179345) (lf 3375413)) (node (lf 55528357437477) (lf 117111747322053) (lf 128108608659657) (lf 3490145))) (node (node (lf 918828891648401540) (lf 59926672416805) (lf 1744981) (lf 2023635)) (node (lf 188435) (lf 417827) (lf 68725987057741) (lf 3326217)) (node (lf 12819095703) (lf 103915996946589) (lf 13060772241828668530722) (lf 3522875)) (node (lf 95119098552453) (lf 1646665) (lf 109412288176133265261609002) (lf 3228009))) (node (node (lf 5436088337) (lf 3288719403) (lf 990910679573217476) (lf 1007707)) (node (lf 50031738724379) (lf 12685058227) (lf 139103322218709) (lf 3195163)) (node (lf 6510092321) (lf 4228341791) (lf 13134550210374361710628) (lf 3424585)) (node (lf 56628003282983) (lf 876635) (lf 68726792233005) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123e247865f09291fa633a86968dcf19c41ed849486731fa437343338672199c19948818592062c44049d7897a275409b805911e9275625d84bd066d220622288808e931db416a874905ed274e08d85188e530be4394822693a30dac19a49cf8ca6119c2bf49cd8c4619223a1c6750e85272e324864b085227262f08408938f188c35749c5897212dc24649c38846107c1fb49c185aa220a425c4051095146e2e485868a2b146c2018514937f1d0c17b490381b612423a1c74312061a5a4dec5610ac618ca4ddc5eb04a126e60e8824904e526de12481ae936b0b5c17d49b38cea1ac235ac7fd0d6a00023b8c7f90ee126c606f80f29287199435386a50972250a4d7c65b135b185435149ab85ee26a6446846a934f19ec27186968f231e4420049a5893a03044d1489385ce0d1c1844741893a030426d80f711261d024bbc5570b6a252c4bb857c934703dc44a82f693430b5418a499f88a626762528480933713dc26449998a0212a424349978bd619124cac483132719b418449918ca2195434c87cd0af9263e26d846a931b193c235498b85aa0bd24c4c0e101be21724bac1c311f51e8e1d989748e831d043d1898785f2233e32b846a8e53233c39449858d32246e48d846a92cb0b1c15c806c91b705d429c48d18d261f3646d87cc8df712844b246f991a21be237bc7fb0ded1b5e36b86fa8dc71b8c0324983912a03da08cc15d02311b463688728930308ec42844218842107c35547278ff61c9a4bfc1eb061125f62de858892f702ec4b2478b8f1610024bcc173073125de3e4872492eb155c2bd4973818a25c626e896c92df15fc329846c92db126c1d9847092cb05d44b2496b83c216224b4c3ad08e1259e24f8965807603da4b1c0c108d925860ba80f692bf0b34325495d8b9e192a3c6c7af0d7f100435f878c92b7016c13d49598f821be2429c6630ac6214c3514957878e162a430c8610ded255634c864d0af9254e1a7824b04f1254616b8882929f158433883db0b7e16aa4a6c201062124064808694929716d41008226929308042db8228928f066435284231209251606082fc928710a42f38408928312f408b493f879211fa49ec3570d4d24ee2b083c30b7e162a49cc5250a9124de3028640926b18b42b385a49267149422c848c92630ddc1cb488f911e1d5a497c86310010af615e806c925b180c2b185868f0f0b4415f806c8d6f1adc3c3840092570b5c17a49298cea1a52493c2d705f621dc34a49038ff6201a0ccc6ab0d4e181430a8902832b0654033819880f301e403b839a924b0574261852c9247030424f82f70cae11b2490c6810645247e32886b0923b20ac0e188389237201c3d2c7fb0f4924661c08312922f194434b49158786161a489c44d09a611ba488c6630d51243e1ed8496921b15942c4490b8f121002385c347066d1b4e369870a9213092419d48d58716235215bc2b700d9241e1a886a6920b1a14481c6870811240635888ff914e200247ec88d08d923ee16a82f891f3092413a48f7911a0bea47ac2ef05da0022479c5610b0d23c60eb83088e13201438448ef8be21912476c60f0b1123ae16286170c9523a621284230d45239e1ce86c98eca0b5436448e587b619c424948e38cea17ec34a48e18cf61a5a46fc65d0b11237632d833691b71fbc40448d98786162a46bc85b0afd23561c6806c91a71f343f787a691a31f0440548cf8da21d12386c6d70e191cd63f787348f9320143e448cd88aa1202465c4e90d311bfe3ff86fe8e67201439948c1819a230230ec61d0d490bce1ca82f31193211c3b248c78cce1aa2462c2e70675230e22085529183115c05447cb8ff61f2a45fc2cd0c8522f616686488b2b165435748658b261aba1b6c36d10c922ee35688b9914e1ee245bc8630e4522d61c086b0916703c43a5c74b10221bca458c06508021b8c457c7ff0f111b6636c874a88eb19a423a858a8db31b643b18398915b140424048ab89fe12023dfc7c10f7d200e29a8803100a1eea44dc4530925203e44d880e8faf1fec3eb47558dae1d52454c4dd02f214d2453c811101d22963eb87fb102917062b085c10b4d228e0ac80a501c91b26364874105e5228628e86ac913f20543a7c7fb0e9d22761008598913720443b148998dae1d2244bc453091922563a08893900a1bd2448c5f10d291fc632c86970fe2223e4088800911b1ea43a3488b89d21a5a444c7f10cb11b6e032803d0dc21ff436d488781a60c22375c77b0d8b019436286ea910b138c29a416581f20592441c1bb05e9220602b809090ff072417a42138356084a43ec61303d6162243dc1c305e921e616b869905ee21de36688068f531b4c3d4487585ae0bda439c27b04ee069c129486f82fe21ba438c86d073121be1cc869710db1d94435c805100521a622e866e90cf155c0df82010afa16643e387d390221f4a432c2ab04020e54188876310c720443a548618ff61d9a42fc1270246014407e80fb10bb000403286b90ffe1b8a35ec0010d771af435d485b8e8a21663f787cc90af0b5417b476b8dae1daa42ac8050f45214e27985030811214600084010d761fe43c5484f89fe1a8a426c3570d49212e20385188d9b1b343a148498cf61a52423c8050e8106361a6832b04ed061e0c6818700d921161d98468908708042cc88418caa0c4241fc3c308fd) (ReplayFast.packedGroup 6 0x2ab43494ab78e2e1e9a55ac2eb05d20022559c0fb02d2048a558c0ab08d921be24e898e86ff136c437437d86fe0df43674aaf88ba0bac3374aad900e1e942384aab900e1e942344aa98ac221f2553c44f08d92a962ac8a309547015c0a04aa18a3a26ca317c62f0c8d2a7e0a1814f0a691f963f2862a85cb0b942278712953b0a2c1418226911719ec4454a9b828603ca54cc2830f112a5e2ac857a94e30b740708a70952b1e2c2ad86bc9527036c1ea849695230aa41bc8396951f1f2442a83bb038a25ba546c2dd06511f8e1c086ae86530e0419442b58e7a0ad2300c60108021f8a545c44d08d12a2631386ae950f0ac40bd839c8f1b05b407080f489db1e342764a8582920c9251cc55b14712a0e2b085bf0b112a0601c80f6921f19c44874a7f82020c9253ec31113360c4a53dc17b0d9d29e62b2858c94ef17241e74a7587be0f3a539c031038a08b2538c37f062529be058885094db05fc1cc4a6b8c1e1a8a534c2ad0459299e01b817101ed299615183aa94c70e241c386e2947306d42be41c185b20b6c0e086bd14711ed60bc83988f5f133429a440d881e103423846b78f221adc361876f05c61ed41de44ef8d7e1ebc27744d58d721c7225ac44d01fe135452d84b494c3296c2914a5f889a22221b7c16b06de0e6252ec16b029e03c252dc44d095e11aa52cc0c110e9292e340814f1495051e0a281470d61276e4ed818294af1a042908a4a94ab06d42ad89cf11112446488858c94a7188c2d34a5181822902527c6811111036605180d8949b1134266846a94970e14358451b8782146a524c3c10b7e161a0f9c141003e07ca523c0f90a3a1322522c6850c121aa2521c37112f11b862bf87d10f9e22643d482f90cae258a06ec1bb128a1d1439a8747143209a4132805300a2030416b823b047208fc3c587910d7a1b1422780fd01ba1b82520c875108e1d9451fc371073128f6464839894771c643a248e78376239a51cc37906f61b3a51bc4370d6e1e5251ac0bb09ba25ec37a885512d928ce30d8609081128c60df857c903b05fc0b9881c945f127405d84dd08d528b61d6857e94570ecc2bf4a29899a13643c84a27886a10c450f4a25840216d42ab859a944716e41d9896e92a3211c4a84a218d0e1a9a50fc51f0a4222c250ec03702fa03da2aec23b0aba068a50dc0310451027e22780df013d2866156804f04d1285e1ad89fc942b113c2354a1387260c82508c0cf01920022507c765108e220a506c0c105ed282e0328a098fd618aa4f7c5b913dd281e1ea848e940b1774000c0010e5e0902501c66909192806155839693ff0e0416e891913360c424fec6a70d561a14343861f081127ee0618051076a00d40de86c0933707f44cd49e98076242a3ffc37d0ffd275e11c885c933707e44c44927837e25da485c0f30de6218c48c41b383f206cc11446eb8dd60f6246ec58b0b1210941e7481184762482041c04f086a020a402c1bf04591ffe16e81fd06211ff633284808ff709244f484088ff30b543cd82f70fef211c3a647f58d1a13223f9c68d022a149426447ef891e124433883dc8fc3158c33747df85b20b6c35e47d98852109424246b58d1a1ad419b47ad86820ae416387ac8f8b198446e47c18a3e1e4435f86f10d861ed62ad88888f5b2354036810906651e7e176833a8f3b19b4242479b85aa0c4a38dc2d5062116a62d4865d0b591ad608a8008839f1ad435e871b0f1617e40e7479384ee1e3e30384088f070d344eb47818cf6249a1b6c2dd06d91d86343899a8d871d8436147218ec21c82382c7610e091b7e3b086de88031ed420040658f6a0192000c7b5000111463fc84508eff1fe43ef47798ff21de22afc7ff0abd1dd63ff890a8d731ffc35c46d58ffa1b5237ec7fd0df91db63fe877482a31db40a840158eda0052396c76d0e591cde3b687368e2b1fec38a46ed8ff61bb2365c7fb0d951d663fd877e8e27201438946e5900a1b92360c8050d811cee40287588dc31f0437040838f82020a39cc7c10f05106e3f7841a8dd31fbc37446c78fde1b1a38cc7ef0fb11c5e3f787808bbf20442ef44b5902212d2377c8110ddd068e40881a2813f204404f46598fee196238ac7f50cb11c4e3f986588bbf1f842ef455f8f8a157a25ac7ad096911463cd84508e1f1e7c22846f18f3a114220dc793083510063c78400851f1cec14746ef8e720a3a0d1c71303451bb638b81a28dd31c640d146e58e2a068a0a8c70f02a1027e377809e8dc31bc404f40838dda020a032c6e900c91b5637080648d9f1b9403240158daa0052365c6cb00291b1e36780148d831b1c00a40018d820002361c6c3000125ee24d897a90cf16d4433499b88aa266a4a9c60d12a5246616e891884270a5410949bb853226ea4fcc5570b3127de4c6869693eb19c41ed85a486730ce4032449589d212524f9c65d0b1922be2918401115e1ec235cc6b9000127c63ac8805102527be1d983ee8ebf1db43af475790221d5a4f6c565035d27ae32a82f89113204444442bb85960aec03649e98d160cd235dc10100021aec3804789880218ac3c487ff0fc9279e24886690b4d233e46782f693cb10a4215827693c71a5c4f0c87705f9246e48d869693bf107c214864693bb184c2c741ad835a19ba4edc0650dc21ff438849d98ce217024dfc61303c2163a24ac0c5137d)) (q (ReplayFast.packedGroup 6 0x1c9c57d4be9923e2532402c5b9100928ee2da8557040225d451d859a94a707dc529478f8c321e3a5f3c24b0c0e18b42f74bd782221fd25e6c4f70d451a0e32d8682813f02c404f48ab88a622aa56cc56b15b12bb63298aec95ab0b5456a46838cc22f5a25ac683096925ae3348bcc82ef16f44b5408382ee020a3fdc2ed0ff52dbe30c8b6e96d316fc5b44aab8cf22aaa2aec2e30ab9027e170809e8d6b1a3435a47a38b661e8a4bec56112f92b661768ad894931584524451b8c22146a3f9c45b0fe52dce2e18b7296ef183c5bb4be58cb6197414b829f0bdd25a632d865d14d6183c26589690b0d2d6e01b803116b52c3e16a80c1161d19663aa865897c71cb411349a9818a13744d482fa97c3092c19d4bdf8786120a5eec60d0d491b6636c871a97b721dc34d4bd9876e07342bf442d88a620d2136c5570b6615f2135c0550006009c00c826d04d609bc19b8091085a04b408b4ba587160cec0d382508d6b045417780070006101c35a8ba506752f5e3e2833b071609425eac0d100112f4e1d9846c95cf147c5734bd18b9a161a412ca1710492f3e1d685f115752f3623f8481004a02840044ab7956e11a25e5c35d0a1e1aaa5e4c66d09192f1e05d8970978b21ac34d4bc38c4a177e11f85de886b10d40c0853897832ccc5a14bbf87620edc4284bbd82c6125a492c925092d2eee33a86ac9743192c5d0864895871a6440387a50f962b0a5dcc1c905f52ede241848108460f425dac92f0d252ece217802907f12ec61bc86290d5d2ebe212864a975b02ec274891a97571a24173834b066d23b60f288ec975312045d3c0cd00112e9614b82509747298c37186f98a421ac2077c6f901dd2e862f08632973f02ac55d4b9d8bb224a25cdc34b06ae20b41b888309733183c4a386a50cc616325cbc0bd006603da455c4a311552e562b3862d0b5d2e4e49786969723136c34b4b8f80360f4a370c49f0b721b825c6c003000e07d2385c2e70e152e2e22984a309fe2b825c4c61b0811171e30a8605081116b633885c707b616b25c3c297053606ba5c2c45d01461322461c4a9118526561e2899497070c241a98320970326343494b7f86be221a5bec46d0ca615ea268c4d10a3e14d254ac559152927ae4f5857e96f70a0c140859896f306e435e4b778b7a23ca554c5bd15512dd628786150d51094e13d82730c0e094a5b6c18b16d92dce316856713e92dc631685670b4d2dbe162895a8edb1db43ca4b6d830a01b25b5c13b026e10ac02f4b698ac2253c56489f492d71584309896a947b109c1e740eb82ce03da074c0e901d628f417b4b67858a190a5b2c6770bee1a525b1c4db093a2cda407c80f14d92d860fe81f910b92d7e0b080e4967b0bdc59e869696bb0b2430985870b12192c0f6841d079d2d6e56b86e291731ac445c853496b317cc0da885096af1abc44f831696ab036c3f74b5381a622b25a8c0ab01ed2d3e0798b4d816202fc35c4b4b89a622c24c9c35f01a6264c4564b4995ae0c52441c20106ee19d416a871b042e1d34406881b108e1a5434b86af136621ec44184170c4a2d1e2578600842f0b543b588990eaa085c1cb4b45899e19e434b4b438d2e1a5420b84cf0f15085e188821705e92d061bb871a967f02e40b9898393060bf259ec0ab0996120259dc2fd05ea02f43ef4b398dc61b3c35c87df015e0bda59bc0c1166e203440388990f4a233a59bc0c1122e1a5c506864f13511b861d986e09007200c34b4b35914e26ca442c17511092cce2f98928956f2adc1f94b3189c61fa2597c92906ee21c2596c6a90cc61622459c8b30f352cae249848d02c202840724b15962a29b258bcb170b0d2ca633e867f11612c9e06d848e964b159c3374b2389ee1202590c67f0d592c7e32985808527192c32082930c652c7605c86fa937b192c320829313792c6e32b8a7c963323a458bc027079d1dce3618772962b232417b487b85aa21ea589c88d12d92c4634286a48e970c543a580f2961f0bf43fb8314961b03043fc48d391a611a2585c1c905f92c26229847e8dc303043704b079132262a582c1c304020b5418887f705e92c0e444873e960315940ed88d895ff183c3528afd928e198c2c34afb8ece0e5257cc0db0a3a1fba57bc76b14d92bd6336848095e7172c47647158e2a201a4c7c49d05aa03044c78af1911a0bda577c86306212bb6227859b0d721ddc1eb4aeb887610b2574c3b30b7225b44698582859f0a5416742f9839a0be2491c2ef021a0cda167c1ab04a10af616782bc91fb211c42a89228dc3070c37086550ca623f417c4ae787ae1de43c546e183861b82572c15301c92b8e38c875095c311fc2408adf804a0f4256ec031016e03da56dc6510d5d2a962fa8aa495b3093c0d74ad785be0b8435c43758786162c334848286e71dd41ba83730dc52b5644181bb0e8a1b444a44ad385920d641d54ad18d2a2ab643b82f494ab126c26d8697100e1f2c3d28801076616e44b68ac5155611a42fc85f30cae113c4e7879114aa0714361488b817613a4556888a959f00ec2db8201129206cc18a822b037a2b361568988959717ec5184ac9853a083a563c1eb13b92b161d985b9158715ec32984689583159443e4abf864a026c2ecc323064a176408087050f212af605d817312cd2aae22684d315561a5a45dc8bb0a612aee24e84db1573) (q (ReplayFast.packedGroup 6 0x14e407b807b081a0f9421b803d0dbe1e62483c907106121c62748870999b19d439f86cd114e1d9c40386af07322a4454389290fd205ac37184170baa134c3ba4ccb806203da664c44f1111331e646891e998b108c09f4cc38172215a644ca6b19122dda660c44d089e0402605ca0d1816251265fc0c110ad302627d8c0899730ee42384c9b8e6a1d725faccb90ec929464238bf4920f20d4483883716c620f2483c837106a05fc528882d1936132c26e8907103d30f633e8863114e0c443578625040d241e34489068dbb195c16c82db187a1ae436e803c993720dc41a849d0182233c3b2837714d91cf60b7873c8cff19fc28f86b0986f17543574bdb8bf62f6a578c6650d1a1a2c64d4aa7878624ec61b8482816b02d45788aa6997b17ec59749f193e224822cac2d506ee218c45388890b2a2d0265dc37710c6229c4328b408c13158c3044b2388aa2c8a387c6c30e1d0b0e306834f0496254c13a82c300b922362e2888c963f201c476c7cb0f4a2c7c234488d8ac223b239ec39b197614e20b7c52102dd0be61cd853905061cf2063c0c707760be4446847099770a0439e418183020e6c040853885f3031c17c4aa7816a2a9a65cc847131532de3e4857e95f32be43584cb590021a5a08bc335022e0cea659c62b0f121fb421986c49963218c453831315f226ca0bcc17909c621c2501c8e507b6280a657c4f718cd32b61e3858e93cf1d34409879b0e361abc06d81f70c46279a655c73f10ad2116225884482b70d944fe411782b6045a654c86b0fd1329e3408c15113e1ac2434c2ef10d13296177810d17c210224fcc20113f1328e1008c1495b70a041418adb06211cf604082b380ca1cf415948f983ae23e213cc2790731240e3308902992b071464a46e7914e218c373490385a619b448183128dcf0f6c3738a0381b6280a507c82b104e0b545074a038ce20c5c18981f70ca2247c357851d0c46280a650c07b0a71327e1ed86710b7e15842d28c8a979319845e44c9d818a215a438c8710fd129163538a450cca1a1c64dcc670909326601083d0941f283c500415582aa0e3a564c5b7106516962d585a5034a2b2264bc78904fa083a64ac3bb0afd2fa643188a717d1324e0f781db0011249622d8925015131fe22d8c7e99231df41f74c8f8aae16d456547af8a3e1eba464c8c9147d32363578bb10c4a287a469c5570766234c2bf4c718d1231c2467c84710aa233a645c60f0b921622207c535081e13343ba4c898846321a0b7c16f0a69321e5bb860f079e009c4be48c9919224aa5ebc45517ad3216086813691cf209c15588e69907199422c8abf8b8e1aa20e9c1d303c60022542ca85157d2c963428b249903006401383f8982330442044c7f821a02a263ec0250b1518761ad861c98f70b443254c79879a07b42c6401b8906006c5db4b678b8a2d9a3c7c78f104d31de3088603081131d6287881e98e7079c0ea800898e30d3c352485d84762172047c08f0c8531be27e840897ab032c5ea450f89f6143c20446098c12163242dc85b0b01065e633858a810f04ec09f8153010e065a636c45b0cdd31ae0d8822898d310dc2984c6787921022632c5650cdd318e168844513951e7e27c879e98c31a9c60c84f70811317e05080d698bb185421d864098b7053407a4c59834a083a62bc49f18791ba60fd86e896bf2d7c2464c558cd217c42c44c4988a63122629c8071121314602d827313ca008c0a04c4f8bf213b2626c47f004a120256fc47f090223a456f4c4b96e6170c1ed8897138612dc20444c1898219ba3a1c74305e92f9e2b3868b17cd3126252883e988f11645eb4c45893e20ca621c83b1066253c41c4c41906a207c286883c881f14d42078536987f13dc2848408987b0ecc4b14c3b868a1a9261cc02707a12e965d28336986f076c0f78c3588ae00220d5c1ab041d30ce0f28af2986306ec17e4c2f8cba06ba501ca030b5d30b61008316982b0b7460a4ad183760b545684c2b838608a2614c7d10e5a309e01d8948929706fc155894a90db24c44368928984b005c0214b8785c2037c18a4987872e21b44714909829a03c213cc8c910ad09c63d4872a83a309c4124800512120d345c387930d16102430c81d104f1225606084db093a1a4c406880711321e944c3431b912a03c20e8c2490f5a07440eb831a8ff722344ba4271800a24241a6805b04e21fea15bc2c3056d308e13b82730be206c42be4c21842a0c7a2a5c5010a952c1e583880c970f0bb4124834d066a0cec0ad8271000a242415d87928f3f142c204427184920014484834d05da016c02b840911aa15ac3cf868b02b60e3c5c3829f04e217ba60fc61f0c1a10223c9c2770c321e4a60ec3c501a2120a60dc397119221ea60cc6a508521a9a463c8c70611305e09d813f010e017a60ac3810621304e423886b122e0bda608c6870d5124261a681110d1a23d44844a8f817e2a3a50ac0b11429303e1c58332981b0f343ce4c0b838e1f7a604c1110279301e26d8470980b076c1844c038c0a1aaa600c29906651ab6358828d0d592ffe0be803701e92ff63458bfb8716093419a4bf98bf60ecc5614bf790aa21ac5c04bf590aa261a53bc58d0b12108c53b479f8d161e7a5f9c5fb0cea1a625f8c6030b112fbe3468111066d2fb630286a4966b29b459a876297d717e426f869a95f7) (ReplayFast.packedGroup 6 0xb6c0e681ce8f6f05ec15941c1838625143668ccd0ece201c1bc837b03822a1c59984e516951ebe2f889288f3307a444947978dea03ca3cac16b14f51de619181a1040d175e0868741027508ae01d822a8027030426989e30182134c34b880d100e22643d28a0d1226004c3ef41c1818219d434b8c13101a1d9444c8a87141a07044a2459d84020ddc33a800d0a5e1de45488399150e05ac362877b0f6e1e543cb880112521a5c27288b10baa175c357881b102e1d5438c88430b3a16dc1eb47978a462fa23cac4d3089a1a5c4008863185a03b4073891a8ef319d43b1876510c6229c5f4886b185a1abc34b80e10c4a139426988ae8e8313d4282873d994a1a2c204473382e621c236ac1e50869096e1d985570e761f2412d83228cfb066428184f30812171c588425b8f46096c2bf464d91c617ec40387cb0f45189e2e5860f10a6161a2edc1e903ae0022266c6730d0220b41a581990d4a13cc2e344358c1e214c57940a381460cf2089c11300d910ce2ab85b51461103e33a873b10d6248412c8694801b003441b418185060aca090c17b0dc501ee43188a7182a294c35740798ec6218c3ab8a851231018e0ed890c801b0e4c22f8907105606041bb883d0bb6018c0d8800d06ee0c2417382d302fe127455a882d00161a0403d840f14da1d8c3b488630eae1efc1898311064a1ebc0ce80df0d7500360c08377107a00342198363105a01ec40f400d824202ac031818106ee10dc41e817f093a207c508819b14da1d8c3b38079114e1bdc26584cd09b203c407b80df001a1ae435e871d0f1619f435886af0a3a189c61e843505ba20b203cc49d02fe01e2090c3770241176e1b18121103d10de1c98215064110ce1a583490242208220ac021079d104e508881e8447209c111881e80c70e4c22f806283030ddc0c0441185020a0c5ab440f94e2227c52b43e592fe19ac43e439b817e332a17cc6130c950aa633a87630eca229c43586af0d26188c477422383a22842031c06306ee088a133c3b304c72c7c3494223907a060633a837e82df279421589df053221ca031c063106d01ee26e80bb06e201ea031c79900c60d8c40f8b9b0243137405d807b82fe12743da807982421da43df817f093a01ec03c415585020aca090c7670ed21bdc3df8ca101ed01ee290816f11721eec42a898c80f3127429c87af0ec61d943b388a710aa1bdc24e80f7024211c2031c37700c6207c26e80bb02fe127403c87b50ec61d943b38769114e1c2442a86f70f7e049c23880f70f5e05bc29c8415009e055203cc063103e137405d817f093a01e440d881310321dac36b88550f7e0e6c07b847102de14e40c0800f081a0f9421b803d0f2a0aa436a407980c6207c26e80bb02fe127403c87650ece1da442a86f70f7e11c407b87af02de14e403d8121881a055203cc82700c6207c26e80bb02fe12743cc839b148620b434486a702421f0c3dd86d710aa1f2407b847100f20eb44c688b90d5e148414182b30076088c1318833077220e42e48ac684c7147c3578c8d10762a6455485d50bb615f441c4121903e290c0bf839b09ba02ec24e87af115205bc29c81810a3a098c20584310826103428988330f421eac25c87d30dae1c34078812101b6026c082890f0e021c0c41d877906722ec41eb8283050219342ce4263893a05fc26e8539085e06040b788a90f5e290c41682e70736209c30b8a8904c6208c17c873d0d5e19443cb8aef0f41098e15182a9146a2ca4634883882ab0f945444063901e1e6419082630996099c0aa88270e8220e426684d902fe046c24e84110d621abc28e852114da1d8c3b287670ed21d5c39986f70f7e103c03182af086a20b421985d50f12155c17282dd0bb110ce1348265009a01c411f823b14de03da0aac6730d022dd4354882d0b8e0b9c35a811103a62eac19d8309052e033c1c7815500ce017c604441189961d0441c817f093a0f7c1d984ab08221ac428e8c830fde10cc3b38a6c886b1a245968abe8867036c26586f701e202ac04344118e8220e4339864d0c9e1a04354882d0be2171c17385810d6a1f3c0e987a915620c22133c1dd0d4e2dbc4824263901e0c843cc8435108a05fc24e87af02de14d429c851d085e29b43b287670e66215437b88330b9e23b44138263081610cc2098411081a02ac05f80b1130220b434086af04d2099c141885c93031a241738b2d111a0c24204822f132e228c19d426382fe1274544807b010201d407b80f5015602fc05880db111a20b434086af04d2098c2ea8980911b0b9c63f888c91db0774162861716de09d44cb850f182122360e98308886b10d4422caf70f8510d60bf8321023612743cc87af02de14d429c8435086229b43b187650ece1d5c42a8845105a1a04646883b111a20e450a83b308d223b432b85d8908b147434482e7165a2dd42048797191a20ec4468671164a211441c47978c9e11ac23480ab07660c240f28838881f20cc20786a70cc619cc3578c8d0c4614de667883a881f14dc35884370cfa103c3cb4a89886e1e5c3ca87750daa19f45444ccf8b8627d2634c6af0c4619142de8c8d1075311e14c8632932f18144cb4b2d89f6311a3ccc9071055021e45180868e83183c0f285cb16591b7e060849d09b629443dd817d19421d022ccc6c5143e1e6463442898512166201ec49d08e2)))) (q (q (ReplayFast.packedGroup 6 0x8e412c806504da28221f5ca27177e0faa10bc6650d0a1a1c10b424f838624aa0e7c2ab15f620120c0c0b9130501e6419883d0cea01e41bb8a13042a093c413841710560b5413c8181103e20d421685d5106e05fc5368b350a3e2c5452d8b2f0db21d8c05780bd033a229c61b81ce8bab0b5425188ad196202ac655441786ee20f433a80791426093c4138595106a10b42598763114e1abc4d9876510d615b449487e90baa105c5a34595907a1ccc40f85cb158221f41af8a110cd625fa127ca1306ee20f403c88330b2a20d4216864d10560b542e5824f094620dc0bf8b350a3e2c5452d8b2f015e02f40db86c30505093e16a83771962093a326c377107a01e44198a130b2a20d421684b30ec6229c4d9851d0eca21ac0f289290fd217c426585cb0b1225f42c788df109e198c1ee8c670b3b125c45184c8896729b41cc883702e612ca2cac377107a127c1bf882b05aa2cdc50684d30d9a1d9c19c437f8b960ddc399881f0cea0dfc0f2884f0b2a0ce43b1876510c6229c43589b312522d942f885ff0d7e162403187b30cd62844291830914e223ba19cc67506fe0e641cb816b02f60a9c19c86c50f660a0c29189008b2b12b45558409075a13b6308858e8967207c2518b5288c70ddc41e8675104628043b188a70d5e188c3b2886b04aa167450789290fd22d9441d85bd0be217fc26985610ce2169c0318c968303078410a86750b9627741d688fd0eca204c1cc83970d5e05ac0bd8180882303545d3437b97620aca16dc9290fd22d9420b84ec850717fc2fb879085031a2c3f040e789a6113448d4079907a20e4073883702fe284c1bb8cbd02f20034074882b0b2a20b403c851f166903a61bb817f0cea0b541cc8a5b165e2cd458a8763039a17e42f980af0f81039e41c883d0a5e039c4168371142608541408835050620ac21684a313c603a216cc3710cea1d34431874f0e7621ac3b18815064a2ccc49487e9148626cc2598c4e85070dc433a81cb05ae0abc51f836f072e05ec159828304fe27c43574281842a20f41b886751066127c1d9888b155601e40b5817b050221b449885f90be61d8c45888a717620e3a140c3710cea0b641c7880111c6118c59982b30d7e0a043d985230bad01e616e83710cea2cbc1cc85f900f10b6633a85570b6619341598bb1114a2dea074cb530ec6290c40f40e78a5e20f441c86751066284c10a837705b620ac16a80e9106a10b42518cb10e7e1d8c4c5885707320e5c0e681b901ce05ac0bd8411167103a61bb849f076603a458680c10e4223f405a8aab01c207340dc88130d720b644d987b114c10b6e297883d10720b9c1bd882703ba0d1c1ce883505b60c2406a80cd165e00242f882c510e50e761bb883d0e6616521bdc2e706ee19d44718cbd130e20040b9816b02f60a9c453881f00ca0ce44d986af06921fac3d9837b0c560ffc291437b91c6201c3e585fb0c9a09b441a81b1110d0abe47181c9130e203415382af0ed605ac1cc437986f20dec47181c9101a0abc3b58899073a2cec3ca41878e82061a16dc82702ce05cc40f822305b62dfa537c6110b0d072e52081ca94bb1a346334a4182e602e452041cb85ae0dc433a87630eca1d5c453884710d60c944d98875125223840a584b3015e072a52dc37717ea29b2529c0b90ff109e60b980b904f1248e4918480941703440a042af91c60abc40686cf11322cea4fcc6190c95279e26587428d9305cc05c86c90731278e45388630d022be448c49df852a121a4c0cc4d1751248e62680cb001123be1a4882c910719d439f8847114e2a84477414f9106053a427c56317e11e6e2788c6e8ef313fc56f884f08aa171a39ec02700111c8633a837705aa262c3a1873f0d9a134c2728863114e1d9c403871b0d5e24c459982810f111c7e20486850d451c76332868b0d1a085e633847e829f19d41bb887b042e1cfc406881b10c62ccc0a7879a849f0b5433a873f1002262c59e892903623152108c24f15b217bc14e82108d972c8c27f85c70ffa213a32cc5570cb225322ecc50b09f21cf20e5c4170bb100ae16e8921047608e43b1876710c61de438e871f0d720194061805103960eec01586ca871f0b744318757114e305449086af051617743bc862b0e421fb216dc2db0bb50a5e2fc857a830f0bbc086892306760a5c1258187071e04f416d816300b62e1420448e79056239c41145958b2a209a4a9c30918fa23720a1c143028e1944189477985ba1a043bc8c14923f19c42b08c6d1925243645388630296052448f831291f31ad464942c392a60074161426b880609aa469c5b311a523b625288ec91df19c44f3425b8b66096a135c06704d523b63388c4a8587101416145d78702329a16dc34d0bad02d616d80b4915316d44fc4741869a1d02439c34711f11cf61a6873c90e31a2461d4295884e32620d5c29503552186329846e90bb0b6c17b484582e602ec078484394ba296c458459583ba088c449446389ca17e434940e9893e0b541bb80c10cea2cdc42b8b0d0e7e1d1c0748863114e165465d873916821abc231859707dd208630b8c70902f00e44d1480f91c607244f0471182021bf4388412182d60482158cabd10c2290a0a7c87b0e7e218c5a081fd06ee306c35886af0562053c5054139822204e216cc7ab0f4a22644038a0d128a24a44718b3305b2) (q (ReplayFast.packedGroup 6 0x209c2ca832081db048441e883506ee1ccc33a81c1105a0b74117882301da1d8c3b288630eae21ac48c83250fd224a425884e5150903b60e0882d05ba0ddc4988399081e1d3448c80ed06fd08be41a8121042a118a0e0c3770e66207c01585c90cea0e4c1738349064207941848a1100c607042f884ad0d2a20343b5833882d7018c6498cad0011004e06080130eca211c4358c1318162d9426984e50f15004e33a8399072e0ce40b5817b054e004c36741c18b9215940ed851b109e1022090c835001a20e441a883d0cea00ac090882b0182070440788230b9e129c1bb87f910ae038439f86cd1106229c3b3883b176224c43db8398824320d40158441107220f425383770e66207c21b88230242209c1ce81dd06be20b45b7822f107619c41ed8b7312661022117c2dd1046209c162802b0b9e1ccc33a8557045e1d8c3b282a910c61d5c43582e509a613945388b9c845f0b7433a893107320dbc0bd837b0566206c13f875f0645048633a8cbd11c6261c153816b02f60484400880d100e1b14453876b0f4a1fb4357833907fe134c226862b0aae1fc416f8ad7169a0eec489421786ee2cd4536851d0ec61d94248886310d6036c48b831283c711fc0e7c3bf081101ce0398126832b19a42b48980810f2cc405c89e080f3238c0e48b06805720cc015882b032a20b41b8868105ae01e441b817f094229b43b187650ece1da43ab88a7108e1bdc3df83251242295c35786b1172e073c2ee82870a3e289c29c8087033e24aa043c6bb0d7a13843c5407980f2021c33e419580f2021c0ca81e3104e1a243538c3f0c1a31c20f1c079010e065434481e30d4e13dc51986a483c700ac4158079010e06540f188371072072452d41e38d12114c27f84a311561aa423f8c4d084a2e2c51985250fe62cb406b4195810e00ac4158079072619f44834087805620ac41980790726065441683710d020b5c043883702fe128453687630ece1d5c45386f7064a248452b86af0d622e5c2ee82870a3e073c0f1882700020d940cf86c9103d078e12a823b06ce046c35d41cf815e026c078408780f2073c04384ff0946085c53541cf805620ac0ca882d04da20e20cac079010e00ac415883306a2207c0b980b9032a073c0f1883709420ddc53686c90ece06c437b80f101b6172c3078af311be163c4be866b0aca0f341ee8009113611ec49241e3839e01e4344808709fe29aa0e7c02b105601e41a788270d12021c41c81c9039e296c41b41cf89461de20cac02b105601e41a8881f017205cc1a788e6810f00ac415883300f20e4c41a8907093e03040438823032a20b41b8868105ae296439f87470e8a1b343ab87a910b21d9c1928323039e209c1b2881f02e603ec4d18395007209fc15941cf905a14bc4158835018220cc24f869104aa08fc1b3811b039e20e43138435075a009c4b18471079e113420584ee839f030424f81c90766315c2388653089a16042fe84ee832b021c4118079005620ac1c98907106a20cc344834f06a2209c40f81951072189c58c8434832b05cc060849f03920ecc59f82fd11fa00cc01c87470e8a1bd440987a910b2315c23886dd12de193c329844d09ce16cc2c085f506e60bcc1538a9910861aca043c02b105620d40608833093e01e401d86e1010e20b41b8868105ae29644d1873f0e8a05cc0b588630eae1b4440f8323064a0d94413823f047208ec0908acf0dfe157c6608888810f0d3c1a88827103e06ec59f402b906601e4015883702fe12840e78a130562114c1bb808710720e3c0f28195105a1a0416e8a430ec61da44318757114e278c3df8c1506460c9435886af050a03e428e85dd144e1d8429c8a330996231c23d8910832b1a2417386a7061230fc23e8608810f021c416868114260ac41bb8453042a00ac41b883309661d8c3b388a70eb21ac428f825a810f0ac450981cf005601e434883930d12021c08d8195104e07743538893058630fa043c45f103e310406980871119065612a8a13039e0ac417380790d120ddc419802b106e12840bf839302361ed40ca87670ed21bdc3df83eb0996142461f85350a72174c28e842f144e09f420b830903c6074c119822f046201844cb809102260cea20bc453015611e45aa80f087d701e40e78198871f117c348881f1882105a0e7c833005620dc03c834b17360d841b1882d104e207c34081cf0562114c3da876310c6229c1c78823182a246435886af03ee036c28e862313b20f7424b865d18650e3e3da87630ece1bdc4318769094205fc01d82ab15ba020c4ff42b18056003441a41cf80f20d8c40f8361104e0d2c4168b9b106600ac41b84a102fe20e43da81cf0ec61d9c3b487590f7e134412dc681114e1abc358886309420e3c60a89190b662ec42cb86250406037c1f5402b80f200ac33e41cf8076073a015c07906c6207c1a5882d173625e43b1802b106a10b425189e2805700ac03c8363103e0d2c416883305621b54411402b80f20d8c40f8361104e0d2c4168b9b0056114c251807906c6207c1a5882d173625e44f18762805725e43b386f70eca21543b188a70eae20e43408833106a127c1d980bb056221142368657089e096c525802a882f034c522426d85ae1a041b8883300f2290440f8365104e0724464892b02d605ec39f87450d9a1d5c45388590ece0c8c3578397047e) (ReplayFast.packedGroup 6 0x2f409845958a1a183c1ae86aa8303128401d81808abf0bac460454b8cf2133c34945198d0222d2277c62b0fda147c2908cb30f12137c29c817d0d8905a6070816901e113b601786c689b3137446d436d837e0db2266c325111e1a52259c059141512c633a8ad088f305d40c044638f9221ac4aa43e58b920f92040c17d006e14e4040822c887f02bc42e411989860462010c021084e0f4a21bc2d7149d025e04b8c8e85cb06641728685187d0d2e3408325124203ec07e89d6833f0d2c04bc5fb11a100462f8817280030dc40088921064a1abc2ee819f012e00020cec37100220e0448c8c1512421abc04a819d140902860508ae4886b0e044f144198d021f8a20bc4e90d26202c05d87a908e110562e48afe845716dc115440f811a01a42228ba087ff235c17d43eb90ae0e563668394877f0ba4478439d875a2aea1ccc68b14b90e5e33b85f30d250e564038b30871f215443589f686ff1114324437b8d1619ba1bcc67108a619bc174898086ef0d54069814084cf17ec1334373869a2db41228c0e86e30e0c19182870d5d0dbe34486a686db05d427185fb0cf61a64406870d0e6e286442f8239054a09921b3c403080e18821b2c66508fd0d8e16a849486a32d945a1434b8b722b2a1a4cb31101a22646614339819a224a17cc5cb05f10c861af8aa2863b324c49d431b828a316a183c6110c95028e17780a286070c6c42b42f798ce29ba179c8e110ee21d2172cbed18c10b663ef82f7015e04920e6c1cd16f10b2e0d888fa85870fd432542b3824e106434c42b189b232e2157c2390ddd010602083f882ab19ec0aa42ab929a2b8c51242a98b020eec35d42a785ae26aa145c8e90c3623ca13fcc1913921a9213cc44d08d509b626e812284b710fc16589f884630514484422f8812102c45842178b6a323c0df8be30fa106be15e81ae83bb033c0f7830883a72a542bf41cb85c620420e0c60f0d4906be0208090830f0a2c357417f81d22a542bf8b590af505ee3458be082f3109c20a4173962e16220aac2d7160621d2098c1c705f9049635e87df036e0bd2090c3c109d903a62698a8a8057173c324401388521462006c00d005603a441c801302aa13dc61f8a330ac6172448a40e9802600340aa80e90a12241461f812117ba209a090c00d00560ddc009815509fe20dc252845f085a143440e86911882132c07487b50ec61d943b38863114e1c243e48727024220ec4a5882302e6049c09280ab01f2120c1d683c5026202e441541318aae2ad418481b103a602a406d81310afd05ce015800d08be0ddc00984ff106e12943488c410f6a1d8c43188a7024220ec027805100a6056c3288cc682b70c441898205040626220aac02b001a129400980e916120efc48286a682630c4c18b865110c904862168a0281d30ddc006845f00261a44090882b01d209e462040e9824220ac16a8377001a117c01580e9106e2c5421680ab133903a6090882b06ee03a413c881e82430ddc006845f002600ac1a5882d0d020b740908c3f09fe1a7c350883714da10b43b184a510c61d5c453891912421abc35880db046e188c28e81310bdd0486009834b105a0b743408377001a117c0158121106e29b42168763094a12044c088630eae229c18383031232305449086b101b607dc11b851d035e04c632e8490824300ac00684a900260d2c41682dd0d020d8c40f837708be290c3b188630eae229c48c8c1512421ac406d81f7085a08dc28e88ab1302240c2488307185d03b632a858081d300ac00684a900261b2c09888c2801b004c015883501d2183c2e48377001a110442981210c96322c40f82a3036205cc1ca8765108e2514076882a8243183c42985070a36241453540e9906a004c0158377001a11040aa881f0a0e056c4138179105603a44c586cd094e1d9c2a9854902ce14941ca85c7024105e61b1867c82ab0e4c18e80ed82e600ac006844100260ddc266867d06960d844168827094e03b40aa8121072a1d8c45386b30c4619042e785c310460db441d41558b8e1a8449c40ed888205cc28e80ed0a921d94350839502430a8c155864b0b9e208a076c7090a5e02ec28e85490996140c2798ab30246049c20480ff00a6174c45740e9905620e448e81c91046209c2e788ea802700ac41e801308be03b441b80e907860ddc5368b35085a1d8c3b2851d094a3124431886b0dce132c41d82170d36245c32e85f1129a2f4441140e981da20dc009845f107a20e409080e91055048641e80ed106e05fc009845f00560e4c0908377197a05e4413881f085a307455a8b7f03ba0c820a7c8ed1075048600984a5005503b6015801301da04842e489151892180c3cd4121895219a42b1879b107d03b6297801308be20f40158393107203b44158121104e0ddc16a8279029e207c0c3882d03960b641cc839706de2d040bd8154830f140425481d1069a2f544cc87fd078a061c004412186f20aba076c83d107200ac00984a90cea03b44138377086e208c0ee8993103e05cc59783990be21d8c22085cf058a229c4e3864481db20f401580130952238c40088a706ee32f44d9816702e6147440f84410a95004e41a800d107a048401588350b9215b433a837701da20ac060801310ae1cfc36684a7114e201c44186af0fd224a441d862509a6139430040ed906a04841bb839301da))) (q (ReplayFast.packedGroup 6 0x183c358822f07821d740d8868910ba20b441984c10bab2f2c40f44c18baa24aa117c3c109820794307875d03621a1c34286890ce60d741ad8409081620b441a88271056207c16b80c505f61cfc3a288630eae328c1c086b1064a20cc07e822e914b14a42a74595887a154a1e0c82303ca24142ca835b06ba102c260860f0eba06c434386850d1219cc33181e703aa002404983c1105a20d4413882b103e20cc16b80c505f61cfc3a28757070208be1928323039603ec07f8239047e08bc428804f076a13b21e0c3c117a116563ae88230466183c33185950b0d079645288ad11561d740f581db03ca06c46498823104e22bc61385bc915f1a24416838105ba19cc33286670e46218c3ab831301b622bc05480f9064922be39589590e461d5c392849f0156104c53389fb0695229645288aa915b130441a48ab86ae183c57e47f390c6328a3aec689105a0e043f947178e2e1d723f9c9050cc61a1c519858d078220cc1d6840b0fe613044558823106a1a2441686731732003441882d706ba0d6c40f8827018a06ec17d873f0e8a1d5c1928323039603fc07e823f10a2014401a86c69157198c57947f390561a1c33187fd06ae28cc482858d0b2b108c35544c18d0e1a143318c670b2a1a143438c670cca22ac4828509090a13040ed8ba689831fcc415800d098220c2455c6870d0a199401184090a1212123f9c6850d0e319c33187f31466161a06bc11b01ad1fce342868718ce198c119859597121632260c5950d0a1a1c633845f0cca198c178860f0b1a13042428a1700461fcc0f848a58b9220ca260c9050a1220d2186c655061a166a25fc4bf0981131e42a886e898b1314263866e8887110c0c88550911f0f6c25383f6911b12940ca867107b61b644e281ce91171104254852507b61b640e783f69107114c570486d89520c72432c5bf0ac2245242fc3db0f61078e0f1883b0c0a1a8a42ec5030d55214e220864a82af15242a9815703221ca603687870c621922266c5b50e510dc633d84cc828b1a041b84143828a050a17bc40305ed078e25481e2835f019c0d7483b895220ea41bc4f917ad14be2e589be895714bc25541938a5e064a28bc52f0a2d144e29785128a2314bc28844498a5e1122296c52f0a59145629785148aa3154441b454f8a9e20da2a6c54d106d15262a488368aa7154c41b4191832220da0c4c189106d1496292883689eb13d441b44f389e620da278c4f1106d128e2518836894f129c41b453f8a7e20da2a2c545106d150e2a188368a8f151c41b4447888e20da2a0c541106d110e22188368883110441b453d8a7a20da29dc53b106d14a629488368a4f149c41b443d887a20da27ec4fd106d141628288368a07140c41b45018a0220da283c507106d13fe27f8836831f063c41b44a9895220da422c62d126d186e30d86b090870b341d5483b8cca1a1434381e2903b19c41ed85aa9023226465f480f90e220b23fec00d10611be621884df0a7108c611886f880f70e0403d47f3800e001406b479981aa1e623d6c3410f5a09ca3f8c73f10c630522cbc67107b62caa179c10d0b2d067616b867b11c20bcc3a1880110c61d5c453819c823f012408f47ed90d621542748b808fd7172446c45af8c4616ba3f1c5cd12ad0a461488c58849b093403647e1818a13a44d547df8aca002223ac3c306ea11d424247658ac219ba18ec31d019a1d923dbc60f0d951ed6252867c83c730fc0f145ef8d0a159c31685ee89ab171416686050c5a190a1a5c1cb0695081e60a8919040e037c26a415381ca057c0a983aa8ef7235419b47298402155c16a80c1161e23ec51d872901c21cfc3a283d70fa61b443bd8b7b185600dc362441f800e09240e881168663114c338866e830f061c38d432f88a61212135c291041d06361a6841f08520164084812d12ca314413d818d048a0cc4197826b00d9051e29081470a691ec6252848c8083173c22280408f372d7c24947958a3a1aca098c675026118263288657130916462c886088ef31644623440f8b22103a1bcc37910750c7618e883a85170a2c41d476b93b220ea03dc07b107506560ca883a8ed324d441d4767923e20ea108c59104211d96553883a8ec7322441d45a58b4a20ea3accc9f10751d26643883a8b83170441d474196ce20ea399cbe710751c9e487883a8b5b16b441d4721972a20ea384caa910750a4e2c8829282ef05dc41d46ef93ea20ea373c8f310751b765b4883a8db32dcc41d46d596e220ea365c97d10751b265bb883a8d63292441d46a9950620ea350c93b10751a7e4a7883a8cfb239441d420d841a20ea105c20b107516862d0883a8413082441d43db87b620ea318c631107518b6316883a8ad315a441d459f8b3e20ea338c671107517162e2883a8ba316442e845bf8b7e20ea2e1c5c31075084e2c882128b5f16bc41d45a98b5220ea2d3c5a7107516ae2d5883a8b47168c41d45678ace20ea2b0c561107518ce2c8863287bb16441ee45bd8b7a20ea326c6030c81189e16685cb0c95134e1d582c1063d09e626982788c1b06c45164609853e18ca000c2f50d0200021f8c07707e118061ad8bdc8bbb136c470412982520dca073c67901cd17663a4880c8bab1d1c4ac8b1c872b0e5417a418182ea06022cbc5d902750d465b68373048a04ac13b42d983621d0a098c35105b2) (q (ReplayFast.packedGroup 6 0xe561c0800d106225741ca84c1831e207a0a5c5930cea0b741c082010ac216c443e8827064a03e4490823f02920c2c256800d1062087410c81f903fa052c13483950a8e1ca20a5c4990cea16c42f882830bfe244c382878919261acc049814b02021b0c48386c4872b0e0400688310092257440f835509ea04f21bbc4030ac2036c338869f08b214942d384910c62128c46081730be218dc47686988293164c33a830b095a101c20182010ac215b40068831043e087410c85b103fa07dc1ca887d104e1a3c4168149103e0d54260875f0e62200413282690d3608dc02484cb09b620d41bb83a1075219e45b6475f8ce201ea260c81f0ac216c443e88270ada17c42fb85ff00c61b9c489878b0826009c649877f098229d42dd414987020b7433a84e311c20a0c2fb85ff0f161e243bf86af103620643aa875f0b76020c48c832502921b12470c3810d362126400880d0eae1cdc41bc95d04d11a3e2b0833f05ce1ad464989130b160c242f883ad01562aec41a80d30d42207c41986fb09c62f1437a43958ac2003441885b103ee20ac16a8395103e28ac17a84ad0e7e229c36a882d06861a3a36ac6cd100e1cfc3ab886305aa19d41c088e11092246426f8a848d1f20dc088851d13662eec1b586230f8a169a2c9c30b080e100c10085610b6207dc41e88b50c1e30fc34f8172861716c410081f7143631dc1008219144e20d44fb830b09b619d434885610b6207dc338869f0b26169c36a8a2b10fa018c373891313761cf422d89090d1e12ac65a88a717761abc28e836b0fde228c1994a2b906a136c41582d50e850c2e26d86750ac2003441885b10d2e20043388593114e01ec357882d06160cfc3a1882a93ef289c00688310b62080441e83c1116a2bfc14589f6944f0804513800d106216c463b8a2b0812229621e864b0f0e1ca43738423114928ae2b084050c9a11040b94a278b6208040fb8a1b98ee1b9c6338a138ce21b520ecc1d9104d284643e8826941f15a400441e183c2209a1f8c07f07e122de16e83811241078e22088b703c514c635685310dc527764ee882694170a0c58d83870d8928263408b9100f620023b1c3c10ec5227e34083811946227c3594a0389b61a4a500c38914c62d845a449f196c20c5c4f8831493f316e424f83b310aa1f2454789f8852f00ec2dc849f07662adc1f9877d10aa1f24547829693f30a5c23449f786ba144a4d6c2c9104d142628489ac93eb0d0441349f195ae298a4f1c201062a30b416f83870712298c5ad8b4e84cf19d424d84db037e099a4f0cbf7102527661ad8826937f114c4df49d781722c2a4e4c5f50bfa1dd24e3c51f16410a36226885085130a3414449bf894610d24d5c681064a072c46b43cf88820f3a047c08f089123660ea88d8932712944c9499f8d0201ea4a1ca4d10a11b6e36d838702b5045e344866d08b2116c4a18116933b05b41c4885e93330b741c08681064a291c28c48db89c6236a4cbc4530b2e0f6c33e8671138a267a4c9c4530b2e2c8c33e43c5878a0354241467d8ce219f24bec6b912f9263622984a309011ec625487b090bf0384486852102a105760ae885e930f0e5c34985f90f211f6624287d918720c224c2c8a30fdd260e64983088cf318c415046778cee19e43c542978ca6113c14b817e85c30b84664497d94c629f24bcc787075519f622984a50cf923ce2518b08890f23cc24348d98aca236244bc1cd0f1519f61ed867d12c6225a1bdc56706f5258e0b0852c88a313dc343845515bd027604e845092bb014402782dd0695255618c882287fb12941fe41af888a06ba4a8c4a31135253e6268c5f090105660ac84c892971d1c3a287a910b22df24a2c6230b4d250607f80fb116124ee223809092730ebc45849378aae16cc515493589c61a6a499c4e9071d11d62e6847492631bfc08248f388ae0f14004459383ee16c431185930ce223ca492c4a9123f11042a949178e52153a3f1c4410c8114d609d801d0279079e0f387e28a6314c429a49138ac21622298c07f0a61244631185a8921f06fc6148c8e879f10f41e7476b83220624036863104161daa484c2eb18d9241e05b8a6682270bbc089877a8187030c1dd886119290cd619a833b071a2502481c12d06e5240647a877a912b1d3453e4651893a136c06088950ca223dc4c648fd838a286a479c5610b4d23c633682eb0f3523662e688d891df13fc35148ed8996153a475c8d5066923a60c485290aa1239e2e782cd13952396037815a91af03f407f885091a30b144ae48c98ce20f6c4e248c7894e1522461c4d1146d0aee15d8646918306240c8806c905f003441745a38b4619ba45bc5250a9122d61e08a6a83830d5c1e081c0915f080401d8c27045606cc0de82a5159922b60348448915725443a6488f8686063c1d5488b888e191a43cc20105ba309c45b831090a719ec43c47e78b9e214a315c7e70c550c860c5832090bf130c296483f8882170c25383db0e52223c2a983fb13862e3a394c19103121ca20cbc84f032d1ec622a84f1107d1d76229867107b61ec42e1888a8d6303f405681228c9b18b4326467383220b441d544c185ee102408784f9182d0de6338845310bd06560ca8378878307943fe422f818220d20f2c1e5045e0f043ae81b10d1220b4651874d108e24aa0f2c1e5105508be48281e51056) (ReplayFast.packedGroup 6 0x94612a825084ef09dc413405b80b6209a13ac275104d09ee13d882686d309541b446078c0e209a2d7c619104d0d7e30b8826869f0d3c4134347868e209a0efc1df104d075e0eb882683d307a441341ed83da209a162c2c5104d0b1e163882686b30d64413434d869a209a1a9c35f104d0c361a98826855f253461680db140e0c32144c8550f9211ac3298a30806f00dc53441ff8fa62a7415281ff05120aba18dc2010076309c457822b036606f461682ad054a1af418d86ce8b272ffc4f8454794020c5a29ac0b1136112ce439882687cb0dac47288d4872b20443d5438f878218721c4c7d10f5603145114245848a209a139c273104d0ad622085c90c95019603282b483c713fc22981e286b70f9441342c985d230120b7c61f06b60b240b78a1686e7218c4538c150d5e07dc2d7436186c2209a1a0c18b07550cd6292854c84df194c230844f089a225c1ff425b8882170c39442538b9605ca0f5c1eb104d087e0f785bf12ad054630988268293196c330865d066104a60e8890303162db41b98129048a043409587ad0e7a1e74242866511d5050e45388630a420e2454f890d02860542096c2c906820eaa012c6c9116a32bc3b140138aa2154c47485250f0e223c009864a803b021c0a54015842a0c7c00a8839001a20c40968827059216e4419821f0b6208040fb8353004a20b400e8671103a0f6c22d81490b5220d441f86230c62127412983ab0722038c5de42538d020e04006883102ce2db440f80bb121603dc06d86f3092e229c3ca401d840216c410f8015107216e4419812d004a209c0fb801d0cd6207200ec5db001a20c400e8a0f103900761a982c9000a0f6c2d483090c6200741294025904e00344188353059207dc12d82e70bb609bc1ed85a906120cd401280170c6e0fe2137c009141e26da12dc827001a20c4173873306a60b2412d84410c961864204868d022a0cec1378339107d096e41381f7071e209c006883105ce1ccc1a982c906d62354222825b0c96192420486170c461a3408a883d067619d413786af0672224c40d88350156088c36b849d12c10e3e40e845b0cc61c2c451815d0e4d0cd62ed887304f60074004418d86820b2402d895b031a2e340648c84831b0b241a0895b00b60744004873d00462bac0c6813685e707445ea84b305e600220f9c49908e1052e495819d099e1b52096c015107216e4419821f0b6208040fb8215029604b4415800d106207cc40f838f06ae0cd441e438f829e0cd60068831103a052441a883f0176127426d8175071e1bd407b41f39056003441883550236095440e83db0cd615a42d484130c620c245b681f2829f066441e412d829620ac00a88390b7220cc00688310b6208040a7881f06aa04b441e850f05eb1a145f6412d83ee0bd41b58381105a0b9c006883106aa04b419a8336825b04b4084897885eb20e42fd867509961a4c40088a707b6244435742198c5a10220a7c4cb002a20e410e8219029e20b41c082f5107a17ec4248bf285eb052c4158015107216e4419800d106216c410081f706ae0bd435283358cc6207217ac0151072053c416868107020b742dc8833043a086410081fd0be2171c25684f3097212dc17a823f066a2864134805312ba1e2450f873b10261aca19ac73110c62464185c0db0e4d0bd64908c9b04c9053e0a58255002a20e42dc88330b6208040fb82f5029e20d217ac82b05ce0034418833f0236117c0d3c81d07b620fc33185690b5214544dd827f0d6a0cd20a5c255002a20e42dc8833001a20c410e82190b6208040fb82d5027220f440e83db0cc619ac2b485a90c4626ec0a5887f0e7e229c20c882d068a0cec25e827e8297003441881990d460d741a285f110f6207c416873f0e8a0e043ab8735106d05262b48669094a1ed40a7896a827301e441c402786821a340c784f5022204f429a8057120100562c9830b0402158410e82190b6207dc10a8149002a009c413887d063d009e416868d0cea003441885b1072a052c01384cb097a1a6440688990e6e262c132882b046e0cfc4624027906a15842b68027027220ac19f82e712a60f7c621413985aa0bd42a386cd031e201c465881e804f009c12a81390cf220ac0f88547034e1ca446086370c7e0e2c1504679867e23e22a3c2d505ea1d143668735100e09a4465804908b904e60018c930046007c41582d505ea1b3440388cb103e063c09c414b8ac213c422a814b079a162c011848482971a341bb402784aa1a342b0814b10560b5417a86cd100e1a6426586e71226009c47a854706620f3a2a3c7290c96153c293878688bb207c088834302790e5641684ad0ada16c42f885f70bfe1e2c3bf85bb07be1a3420185610dce244c0b9802706ef23d4198414b867e23e448940158292164c33a830b095a08042b0821f043a08642d881f905ba0e040a58801101a218c3ab88990e6e246449580db105621f4413832501f2026c1ca82690be20a0c37389130d860eb4649801505d6117405580a8829705242c9830b040216c40fb814b10c6246433a800d06ee20c20a5c38105ba05242c98675061612b420182010ac215b40068831043a08642d881f70de61cc439f892b105621f4413837712321d343a7873b102a2484192823f01f2052c1ca82690be217fc03189130f16324c3bf845d0b760f7c0b984f11301))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c05a874501f204040d0813d0e021af402481cd00661b1a016c02d0d0e13cc45a87fd127a028441c882b106a0e144168a590e7e1d1c3ab88a70f520ffc4198c57089626621ffc02d09e60f9e22081e4874f129c2a94385805a0c9e27987fd068a2882137c94b0e8e1d143d488590e5e1602129c6310c8507ee32586470ba218c20f2c525118d078e05d80b91051028601684f3116a100c25181e3110500b601687fc80ef02844c64051870a1aca016c02d0b62171c03b82cd03fe192c419843d0812241426a88ef0b66014441c40778b8e00b42d8882300ee079441c85b9106611041ff864b08120e8c42e41e5805a16c445a81e5051613fc20483ff0e9101de2d885b5159220e42208415056a21c40e088b505e60a4c4de835d0f0e20b441584cb09fe24b41d3881f05ae20d41d680c505f61d1c3d48471093223a2016c26f00ee00b440f411d9182151431740778a0e0d74601402d84de181434288ef106a07ec016882303fe3112028c605080a158c129402d8c0a1a14426882b005a20e43008051075a24b436485c910660f9c56a40518c0a1a14426882b11de20d40628601037621c441689b50e8a1b443a386d30e7e1a8c2658051023a06ec156804f024e01dc116411d8eae20ac16b83810695014602880310d8d00b63028685109a20ac4778835018a174c0e184b5105a1a0416b89b50e7e1d1c3a287570f52216423086530aae156c2f7823706460c9c1c1838501fe03f4281846f09ce047446b88b1005a1b1a281c3b307720eec35b4461886e11842bf44b58c0a21c20fdc26f0c0a07ec40743ff8882170c42241ff859a1f9a0fdc26f0c0a1a14426882b05ae23bc41a80c50ba61a8c30084cb03fe20e40e482fb07fe1cfc3a3874510661ea442c844110fa12d44b780b307722a54428883f0476068c47381fb104507fe16b80c50ba6158c1d382fb0e7e1d1c3a286d30f521b4455984b508e211ac1d68653125a1b242e585c9104620cc01b81ff12710e9e0d881bb15e6208a137c5c70812140c45a883910ba0d5c4158345105a0b5c39881c91796207c20580b905f61cfc3a387450eae1ea442c8945074e20d4137887d070226aa137c5030e6222d441c81c905ae0bec3a28859128a1cfc2058499093e09bc2ca8833086e155c12d43a790ba0d144168bcb103e0d5c2818731135e10f420588ef107619944198817093216544a783a71136192c32383dd0b3d205e41580b905ae25040b88816928322d441c882b03920b5c05c82fb0e8a21644a2873f0eae1a041c08940928b15642fa857c92830c8c19282391281241e1ae890710ad24ae15b81df04e5248e069881e865319d416e8381065219fc0808705130d221e443881e92432354199491f88a612945ef491187b60fe4612804319020c22397c6530ade11b21ffc3b305f60ffc3a386530f522f4a356c04100d918ae356862a88031004397490d818a2c2a485c81f186a248a484c359103d0a7614e82348a03140440f49078172207a481c4a904b6247a410c82106c1093e127882c920307dc4a248f9918204b2456c2e918c90d1e22a83468cef073433b47b582a21b2a30ec4530f6914d62e58afe863700ec29a831a85df0bbc086817b026e015c02d88d50c3a10221b0c35f06c21a940068685106205bc4824645915a1912476c1bf0bf6118a0bfc7c910aa2a3c29a817e91d7153c2948786887314942a7407f80fe10e2472c62d117d238606a88490cd62042468c2eb019a20422e0c63104161702183c43d060d223e3c3888e918b091413a4897894613c4441485b87022c1238cc1bb0e851bfe08086ff0dc50e5606084e9072a11c2372c381105903b62fd83b3018207240768c570cae194c42d8bb881db07242fd87ab0f4e226442c80ed177106060dd81808cb306fc34085b50aae0804651838105ba1d343a88659151e1c64576823b0dc919de5e08beb0ced224e1c086810cb11bc622289cc899b070c266409981321bc2440c5cb109d02ce22780b308d521f61dd80bf12dd1e763ce847f0909209e06a81e913290d1e33283470f32107c61a447f877e11fc1844487890e120223fc1e9186903a61d9803b093e1c9439588550f9227e4547895901d228e454b84e50a6a2142212c6850c010e3e212842908fd0bce1c7882682df05bc41341298252209a096c12d104d06360c6882684ab0bcc41341a784aa069a013c027104d19e612a867885770aec413487391a2209a424cc79104d0c8619088269043208441348379706209a3ccc799104d107e20f8826856f0adc41346018c02209a1a8c351104d1cce39988268e131c2441347418e82209a269c4d3104d0d9e12a8366903709545b542f985f2209a19cc339104d0efe1df88269033307c413452f8a5e209a0bdc17b104d176e2ed882682ef05dc41341d183a2209a408c97f104d1e4e3c988268f5b308c413478984aa2e92341c2550d051ad612a86b48e171c2c413478396ba209a167c255059d1dfe56988268ebf25944134731942e209a34fc9fd104d1a3e4f288268c4326e4413461f84aa26ea30ec783104d186644088268c2f224c413405780ae209a02ac055104d091e12388268487090c41342b98572209a030c25500c1092e12588268c17182c413461384aa188202cc059104d0926124882685830b0441341f184aa07c202fc25500bd) (q (ReplayFast.packedGroup 6 0x1074325414d8cea20d438483631055008e01185610f05008e40f8aff107a19d42b08835002620ac011882d07020b7460a874d0e7621ac19280f90bba063c0a680cf0192324c46e414d8276141427a8c7702e5008e2b082e712a6077464986790192043463b86e702e628f46624013842a0bc418f4011802a003441880111056004c40f834306b2008c4164013802220ac00b8015106a001c0068831159220cc2d880c5014a3274416873f0e8e1d14366834513ea218c3d486d1100e20f40dd89a10e362cc433a84e9029a0dac1c388cb0be217dc2ff80130076089415182ad0c8622c431684ad0811004e2d8843d060e1ca41518013044a12641f484708023001c5648561002e20d400688310b6207041aa833f107a207c416867509d204544068b310d3210040084115802a0452083cc15020e0c5a0aecb870a8d04563aa8c1480eb2ad46498074820f274441640a5982a1fdc64e402391563052003c3df004615b42dd87dd002e20d400688310b62158410a867107b61b743ac85a5000e00140cd883d07fe2d3433a8b63105605ac5e7858a80eb27b40044023801a20c41ef80170b6220d461081c1107a045401180a50be2054463b84ad02ba324c03a8017106a003441881c1107a19d4501880110c600546518459105a0b9c3468309115a2e1c083841282bb19d4501880110c612b403a86b5081d01d624e86751406202c3df88070f4a2034386880109b60d5419f881f105a05d405d8bad09b2049c206865300ea2f0c51b41078cea136c34b880b0f7e2004406899d0e1a1b5c431849d02ea02ec5d684d115ba299c1368b1b014f24c453140a5984216c40b5800d1062070441e8017022a008c41a80a50752059c26d86750c96190c311842f0126127429c88bb0f721f0c28e852110c61b5c22d839b0b26036c24883f5092d02960a5816b0006018c0b2881f08260d541ad881b02ba029c08380a50922125c3c382c282cb070441e86751662200440688071016218c45386d70e1a1e943df82930f0e038c24e8a2f017605d465188850736195c136882d0a3a0f940b242938c86188c357836b07560cfc3724023906a0dd40118441103e12d41aa816b056a052c00180c90f0e26b4083881a804720d41ba8441038220f408d84e909ce05ac15a89bd0b12161c0a582930c820bac4d6851b075a212c2f485530046126441680bb08e21fcc3d044e7888212d663b83fd894e14942a843758882070441e867502ce06240c78787103e02ec15a864909d217c430187790b221a64400880d10c61c346518123105a03e419f8332822b00344188c21038220f433a85b10cc2196c08a8441094e23a43c382b50c9217c43018c770ef216442928549099612f419e82fd905a0bf434c4115801a20c461081c1107a16c432e8a110cc219d400b883507fa17c43018c771406200443181151926162c1d68375081f328c4164375867e2e7c1844115800e0dd4416833f022a1a0a1fec65d0a36284432d8661038220f446f816b06ea20b40a5802286eb177417ec7f31001008e33c833f08122fec0894019894e1104474888f0f0e207c32584e90be2054434c88771861005e2d88023096a16d441c83c3125a0bf400b883d187e22d200bc3c307fa31242798215081e010c1e18017003227741ba84a910560f0c49681bb09ce10242858087103d13e63cf881e85fb12d42da88390b62008c17e84f39602104448f42fd878624b421d84090882134c41e84e713ba06c417e44e7905606ec17ec82b08aa0f0c043881f09f212140558bd505fa15943668915100e1eba269c4f7116913164eb882a896b008c25a875c897f31dc43244b5804612944cb4291905a20ac3f8887a8297111463d412990d62cc2077c81f06b220ac48e814b01de04a441642558c162122077c087103e052c1ac82551059008e10a831f099216c45648023122608540ed841101de06a60d481f189e226320d4c6e71226319c50d862d0522190a077c4c9159216c4011891303b6104437383cd186a2ad46498561042a03bc0a4866f098a169425d855f09161202077c9130dce0f246338a1b01a718b4148864518b101ee22a88330ce20cc425f84bb094200ec0694023959205242648c7708aa05442f88ac90ac220cc0068831096a19d42d880230cde12fc34684bb105a06a42c581f1007611bc25080d308f60c241aa807b103e200449a40d389021fbc05580d301b6207c271817501de1a6a237c917094618dc4c0854d0b4e083446041f182a219d441581bb05ae2ab423041a9905a17c40d88585090a02ac23784d2804713245648561096a16c410a82d30cce139c279858b0352008c5578c928047115441581f10046279c24244f385a613241e68ab511ea20ac4168015070227043fb831089cf06c40dd858b10560f3455a44d38f0220aa264c8330b7220e225ac5b1159220f401686c90c1e00941e4862d011e1932237c1db0821118644886ca8803184445243ff8882096c1ed84a707f6154c02188c918c50e1627d881e86e713e440f43238cbe19a43408372848314944c284c881db13f449f40b5848a230426940a186460c9412080ff080101260628834804f117c013822f1955009e419875710c60ecc256802d107a03b400680c1093e20c416a8395103e063c013877f09ea0d64416836b0cf621d453883250e36) (ReplayFast.packedGroup 6 0x13b2047c4d5187e009422885c708120d3c351841d06c900be0248025107200bc41940838cca115423985c70d4500be1728345105a0b5c4ec81c906ba00b443f83810d021cfc3a387450eae216445b83250396251411c80fd01f603fc5df85830bfa09640e984b5005e020a044c3810eae229c0a288b70396106411f86b90fc9009601683c1004a183c2de828b0c5a023a024c16f106601241a884030ec600b441c883510460b3416a826f069e139c22480c512e2108404487ab13b209ec44c82ca84df00b441a849b076608bc1af81c90be209bc47d44218392031447b897086a301240a7c95510550126419816f0d0e1d8c2648049106a053c05d8350829f1a441ae8385029d0d46016883509ba00b4415883906ae20840df823b15d10126016842109ce012441a849b107213641a8404988420124273c35d070a1aaa210c22f0be200b441c88350766126c4a589748513208449e884d099617c4144416f906605bc302802d0d0a213426a8763105620e441a8823099a10843fd896c89b322644ba44218c0a1a14062835d0d4905be0b78409106a0d5c3b1802d0c2a10842ea883310720d3c51a8822869f17144af416f906620ac41a8763107210241d9802d0c2a17544b980c50f561e9c44c885909b205bc1a78731135a1084215864b04f616c40d889ea89b300b430a85d512e61eac44c890c899b132c26e835d0d5512d637188b113922a5a1bfc5c306fd124e02b813c8617147418544818b861f8a23fc5d90d3511be27888cc840b08144ed4225844a092417c81110675119626588ec871f114c1c78882883f258c2494417893e00ec54d8966857b04340bd419382be1fba015c2bd0055046e08d8192881f046c289440d8236145a1b4c11b06d1101608d851480c3046c030405d8236017209bc137103d04f609e881e827f04fc40f413b8276207a1a9c353103d1006283881e8737141440f438989ea207a0c2c185103d015e02b881e826b04d440f405980b2207a068c0d1103d033e067881e826704cc40f418b8316207a1c1c50d103d0d0e1a1881e86bb0d7440f435586aa207a065c0cb103d0326064881e80b7016c40f43758a16207a088c111103d04be097881e8217042c40f41098212207a095c12b103d043e087881e821b043440f431b893e0c6a1b7c1470a6105b60b6885e86c316dc457435b85ba224a1acc38715b508462b5821086a3070c1c4422789ba089a1a6c75d107d0d2e37084cc868f19b44c143418cc223c2194c825105d0c86346886882df10140b742f985da107a10fc561043d0bde2de864c85df0b1417c42e3986a2ea212ac56304a904862e4812085870b9c1a342b78cbe14ec29f8ae0850f0a1c50242b389d60aca149c42f0a650a3e329865513b20d740e489a9103d06a641183ad051e06a406a83cd0992263441c802d107a132c27884090c5a190c2f8878f037e160c3e68bf283530a3c1e885610352104423e806318ee19c4292846e83530a3c1e881a90ac207c40cb41a98b0a06a2147c43d175d09c64c88463112909960e48bdb131508ee2f885fb0d4a20f2000c8a70eae0b5c0008874844f02ec0ba812683bf101417b405580ce0adc02a81df04f508961a6881e844306c41108b51061108763d884a907861724496840905ee19a407641d18e2a1a520d1c1450dfe0c920c6c857105505060df855b04760b8c51c81a3043a0992047c08f0c81045e336847e811b120457a847e807f2d8411340238cce0c2200bc141103d0046318829b0b51001e10a8007107216d400688310992004c415801105ce0cfc08b80170e6600fc346811100461dea01fc9ad0f1e10241a8818c8047046c11181d1067e062c190861905de00fc0044017801a20c410a80071072004c08b80230cea16c400b84c90b6a004441588350bf606fc41f849d031e098c34983ad1002229c36c83db067e0b9c0ee8bef081210ec1fc8911011a0d020eec36b11aa0e7c37886ae822f001c41c85b5001a20c4264801707b620fc0068831000e20e400980110b62005c26485b5022e053433a8835103e02ec1ef849d031e05d40b285f30bf2069e2bb8c070f561e9436b87bd14ce230c46d416582ea127405d841717ee0eb437a87bb01ee2ecc46d414d90560cfc173883d06de21c44ea85c6822f20d440f80bb10560cfc173836b11aa0e7c222864b0c9217c43118671107e12740c7814d107a053c4108689022e168c0d3414d8cea27843574011801a20c400b8835000e20e4009814d031e127441685b5002a0b741c08c150e9a1d4c3a7873b10aa21ac4ac87bf102a059450e8010831f137426d8023103d0046416882b08e215dc1dd8b81107a008c008836082cb21ac42a873b07020b7424e8681017602fc058881f02ca1c4c23280231366295c20c839706520a1c2774023804620f20b2c6530ab615642b786c3145211a20a6c007107216d400b800d106220fc2644051914e1a040a681651162287c0284165854a08e41c1828e829b17d42ef402380460d7417a402386ba143c0cc40118696207a003c007001a20c456480170b6200540088aff107a008c0a6883509d219d42b081650be231dc34c8801101a218c44c8c15138220b441582e70cf2254a0b2c02302ca0a8c57f883d106a13a441986cb0dce06c41d6803b093e02ec112827108e105962b086e702e6))) (q (ReplayFast.packedGroup 6 0xb441e883910661e8c1d987cf0f5211c405d83890f1e243c4aa401b8be2132c016801b106a009401085b10b7a171404786070ce2311441e8823107220cc0df80e913f200ec114877d03ee27bc1ea8720811f10a4204801b106a009401085bd005a311426585c50b6212dc25c83890ce220f403a83d5104620e44198497017627e401d80db0f2d01d641e8823107220cc4fc83b300763242035c823105a20cc05d89e8804b0d342e1802f0ac21bba010c319005e10a401286030ac219c42d38409097612e40478020804b0c6400d8835005e132c016806b0c9210bc012406b805a006c41a8319135a20f431f8787099623a424c8675104620e441984c917f1006e03a85e500360bac2f18330803719c403a85e30bca00bc214801b0b4e114c0478319004309ac010401b80d601d42f385e30c0e1794301802f0be2132c01685b10c7a18ec2e185c50b42128c229833111d203943f782e90a7a002400580d50906006c14a809100da0a841b5883d104620e423281bf04e21c9401b406b80ea178c2f287690e421714035820f05d20cc2035c06b01ca254203ac42900e900be21485e1005e01d62788408805f17842148409106a020c3fe83190c6e18e42f086350852132c01684b7097612e41c488230176037431887290aa20ff43388499106600ec07883ab06d600bc0a884c9107227e41d986f50efa0fbc54980f2805f02ec41185f10c261fb42b088ad0c121d3437a8aaf005e083c188831314ce01d4005899a81e30bfc186866f0ac2184a06ec7fd0632208c25e84b7010618dc2f884cb01ba12642a883a50742230414c867506660bf206ec389106a1ff405d8319104612f404186370c7217842f884cb0c6609f414f829901ba0e94199882d19462fdc3a640dd87fa0eac419830d17ee18243a68725159d020e016883c80d3173c22088bc80a30e2420440498c661922020c06900ce0e4433940218c92190c0088021096e12e40208545088e150c02483ab061a0bfc3b283668093235414d839102be1242020c041004212e43248049089201a4047820e809300442028355097212dc32181ab06fe01441d5804902660d9c2b082c9043e2abc004405191aa0a6c1c8815f0e4d01261bf8011080a0d5425c84bd0c8617c426581f707560614099813500da09cc106830103d2002405480db107a041c33a8bb48083008425c84070c92190c008837309e2023c107806900d60a6c22480410c260c3407d4041863a1a842b083f50b49008632480110042083c034829b0082012417f84090ace0cc2024c0110c9201041d585450cfa1122020c9d30a220d542a283aa804319242178643099600442b482e9034a1024301802108820cc441a8025907a008e41c8833052e208a010c40d0a220d544434011804a170c014802118ba00442e3871e8023008401488b500220d5c1a2802500461e1c1bf806d0082082c2d640418b860f6c2d481f70105008e343802900821164011404188b200942958726804705840ac4021804a00a43168021087618dc07e84088043008401289930059008601283db004a008c07880110d3a1854318862d005222d4010811b0811008602083a5004206ba011c01101e21a7430a85f10c6218b43118029116a00942e18409095a05140378049004612641ab835d13b20d140168839106a20b44158823098a031414782d701ba05d439f8747108e269410d87a9056201420a2c3db023701b433884590a56167207ec6870d4503c601285c300220e8c3254043857e094a014c02d004a00a427b867c80530094008835706ba0d1401680290c361edc364840f03620eb42658835105a20ac06289b50e8e1ea433883db03e62712014c01106ae132c1ae89d9068a00942e1802d0ce20f6c0218499107220d4416882b02ea078c52c82d703920a9c4d18a510e8e112c01486f50f761ea4078847101b60eb439383f90a3a0a4a021c9c51386103a008c02507b60042017c2cf0c3e169a008c6710021008e1fb8b8f07f5004601186870d4e0e1425c802f0086023c01285c3005a083c135806900d6004407dc11b0755023e2b481ac808700bc01186870d4e12dc25c82e5004a10541058497059a100c021402f80461a1c35384b709721a9420182e5004a10542e185a90c6218e401787270087054c00180e307a61ab2017c0230d0e009420a82e50b861a942d486370d4e12f42d5866b06be101c2b4863104a20cec31c84b70972100c0178153092d00be00183d307f200bc033808b07220eaa017c0030085008e017802305ea306420440238ad2009420a85c30cb61a243428409087618540a58947069e01241fc85ab0b4a30940fb8023010720e4148882280930f6c012402f804a170c36c840908761854320834f0c6200bc107881c805f198c13f40258092009401740538bfa138402983b1083500be415835705c900960128049005a20e441982e5068a27641ae882d03920b5c01785b10992208c26a8c3f011e020c0a286870d4617c443f84ad07021a0439f87450eae229c39a88b7064a25740e5823f047203e407e80fb04d22efc3b0851d0d662a6465984e10835051626a8c3f05ca0d144168381059a0b5c34089d903920d7401685c708120d3c321840b083a188c24280ab05f61cfc3a28757114e22dc192895d03961acc11f823901fa03fc46b8a1f177e) (q (ReplayFast.packedGroup 6 0x2492034c0530ffa025433a8839009e01a4274834d012e2552034c0530ffa013c260831910460d3441c81bf00a6110404a85fb10ce25dc31182a30c8e006c1d3402580a600b4027806903fe00941b385e1039e23ca04ac053010502261ed88a710c60e0428c891906460c2a03cc6bf10a21c0c081809e80a704e4044814d013620d427188390cea025c0df88e3100e1f2c40686d7101220040ba85fb001a20c40278141105a0cfc0d18079132225142c188330076128437d8053076e03d440180950f81050641c88e3101a1cdc2fd81bf1432201c3e5880110c605044ff80b706d9026e27188390cea025c47188070f961e942fd845f032a170c1ed8164811304e441c85fb001a20c40278355029a02240a28929106a248c41c81bf0bf6201c3e5809b05ce068c56585830aaa0eb4216814906620dec242868d043d068e03c84c881372004406899d0e5a229c3ab88630cea20b416e838106e2305448c867f0136005401b81a2828b20e40df86750bf6323c43389770f8e1f443e586290c4a0ab44ce88070d8a1a4c2a584df0f21022641c814d0272099c41985fb0cea280c40387cb191e1e94400880b0f7e1b642e1849d009e0034418818f142a203439688a710c606fc13183bb042a0d540448145035e28e4040897c835f20e42fd86751406200424e880b0f7e20340a186d7037e098c1dd83b9100e099c00a856f035d051617383db0ce2127433a865715ae21bc1b780ab0a3a0c242d286630cd205143c441af90c61274188831511120e1c2338a1d0b32262411e86ec811320b416e8088829b06640274139801a20c40278839107a0d5c0088265093a04e40ba81990b6a082c41c80110b6a0bc41ab81390176080432c882d029a1a241b5823b0512249c3a686f5054a0c4407b816916b506660068955106104e60cc820d0d0a31d2093c67d04a20de203cc4530ce20f6c252867d0d6a1e6a027c04f107201e441540c3914e20e42ac855b152a1f0435e862b138d02ce42d8838809f20ac41e800d1062013c1328345105a0b5c34088390022155c0168139070202e448381750ff21cfc3a38757086e1b4c45b895d064a08fc09380ff09c202743c5404f907a20ac09c883903920034418802d002213742ab804f0b6a24343a387450da61ea442c843301862a942fe849d044e28bc059825d0cae1ba2027c839005a20ac09c800d106200440d784dd018a072416a88fb0e7e1d1c43189590da612740b48227018e11e402786da84cb0b9441a426186ba0b9209cc82b04c204e441e4261905600344188839039200b41ae801105ca155c41a822f042e127439f87470e8a1ea442c82b1149a09841ae8689041909863ab886310560b5441c81c9105a1a041c08919064a2a1417081cb14e20aa212cc92306ea0f2c3ce4253906a10b4252859684a30dcc261813a844b155c4a6874d0f9221ac2bd8a030d260eb441a84cb12461e72095c12b0665079e068800882132424163875f0572042408981e7026d087e1ba840881f7061407d421d85ba0df40ad40b389ba02ec0598942843720ac172883304de085c1178835099a2c4a10bc82b045e23ea106c6a503320e142e341af839213742108657035d082e2ab8bc707661eac3d3870d10b224dc2bd8261044d07ce22984a50a6e223424141e780b200220f1c05d04e506be24d88d281b3124c06c8016834b0b040d241ad817613a424f83b3157106ae26083430755069626089090755067e27e8594832b20d44198c451589058622081610fcd05be41c84c910660ecc430857e82c3006c2a4415f8882170c240801b02ad0566176822482a7062c3bd414591461c9a09ac95d044d04ce3438bcc82370d64032409181221e72083c109098225e2046c923011a14043ce84a9012103f61ba805b002d03ee0c5806c81e3109c09f401f84ee09d400f805c80a710c402940e58a02128c26089df002d03762528195119219f2046c92306a614040464091852a005a017c10d027500ae321801b805a20f400d8c7710721e3c26587fd00320084132882a80371ff400c801b004220e4072882a80370064016883d0be2132c63b84f1071220d400d80211055006e062847e803300b441e85f10996110400d882b005631dc2e4821d096e12ec25e8835045e214c41684a707fa110c47488c111aa1e1c32486750532006419e88230cd6079c47a402b805a20f400d882b088217c4265802f097a13c41b3822f10a620b44fa84a707fa23a446083a1063e3004015402f9072132c016883d003620ac132878e803700b441e8429005e006c012809100d203744118839040203c43c789d3042e13041aa8a6481e317c426584bb097a0d9c385867505f90396278802710690376010802f0c0610a40168441004a172432482bf118201441fe89d28123110401780910b920e7c3244091805e01a400d8091104616d441c409186d60e8401780690882006c2f8802d10460ff441e878f107208044338927191e18a415687c70fa2218c3968311062e23f416f8988804b00bc034801b099600b4278821d104620f43c78675012e20e2010c01b099600b4010883509e2255441e867518ee20e4419878f0aae067a010c01b0be2132c0168c45004205440128319107a31dc4198823071202ec5fb808f8e9a1bd4392831a804b006c56489548043311400d85f10996) (ReplayFast.packedGroup 6 0x1304012890910460b040d28319004e20b446a838d00a2006c02b849301b20cac495405180ae09dc02a824b01b20e6c028402790460034418801f0982009418c882b018220e443a873f0e8a218c3ab8859182a22dc0fb823700ca1e3c013807588820ff2032c00d1062009448482c1063220ac41c81ff04ea09dc4198027036208cc02d89370129014e012800d1062007c484883d08021a7a00fc053042a0c7c012801f00361e3c1f3801f004a0194029878f003602ec10a84e90d2220e40118c45099220cc03a842f07c627e421c86f501d5007e00f806500a601e40068831004a27d441c89ad00fe110404d86470c961f542d885c30f92155c2be81b104ea0914125863280ff00344188025135a02ec029821500ca13a4348801f1072008c62284c9106601d421783b313f2192c0fd84710e9a1bd42e888f90f4e299c0b4836b10b21bac2bd81fd108101e617380bb09d219d40068831004a20e42f889ad00f220cc220809b0c8e1f5c3118815094e01fc050812d0aa20dac3ca40a1935a27d446083a1023a09144ea868f081101fe33a88a10a9101e60068831004a26b441c85f90be208541ef849f00760a5c4fc842f0dea1df4325896713de174403f876d07b1014e032800d1062208c02988230cea20e4006883119861b3440388cb0be207fc622883307660e52032c01f00ca009441e832710310196006883110e220f200fc839105a01e404184e9003e20ac062824f10a61cfc2f985f90141007e416808309d201e43408839003e1a640d688011066218c6518088803f009405d800d10620c34416808309d201e441c85f10be617e44d6804101421bcc3838723003e1d6c3a787d70ffe246460a809b00ca00540fc8c4514e6299c4c4401f804a0034418830d01421e8427480bb0e0e2acc3e382dd070226b434088b7064a08dc07f8275003e1afc0d8843d0f6605bc3238523069a188c44f40a185ba0e04340802510c61d5c3ff8c1503f2028203cc839010613a40cc882b018a21d4429873f0be617e43ab82d70d0200941c080a5116e0a1403c409f83d2033c184409b8882191c32586231152170a02ec05d0ff9023617180d5090d01e60d080a080e72354096405d80e6026c0398079004a0234416809f10560c344d6805d0882010427884fd0036191c00f85eb0811027e1c080b314a6036c30e408d80e612a403c8025107227d4081882b058626b402e844109e213f400d89cb0c8e102425985b10b86188c2f584110aae22a413a84830faa06c41d68cb680e701e410a845f004a040c415830d011a26b40398041085a128c07484f109fa0084204801f023a091c1d58391013e064a039c025020620ac186808d135a01e410a807309e213f4010840904961ccc072801e80e701e410a80e880cb2acc032817100e5040e1788c2100f1039622385d10c95032e34582f8811b009418684c10119031e06581e6816b0564310868d0d16016c204407980f2208a02ec30d0952209c04d89ad124a0b8c460819103ae090c13982750b5e017203cc0790ff9027e01281630a760e4414f82ba80f30094162808312aa01e425481ff02c214943c74079906601e42e280250946027c44b878f081218b43a040959426102203cc82b05aa009416286751072117c2ab85b307ba025403c8cc301721cfc3a3874510c61d5c44486d310b22f64063882d07ca210c05a816706661eb407c811e818f0e0448c8c15018e0c9204ac8390b66155c16a8675004a24244fa8095017220b439f874502aa0e04431875710b2294c38d832517b2031e06f820301fe1c3a03cc453094601e204fc4fd087a055a04accc3121101e628084c101ca067c2a68553056e2caa034c9c5083e123201ec823001a20c40298835009e20e41178069076600f2034c04f106a136c41c849d05aa031c012819d0cea125411782f11576301c2f985f90f421eac44c899d042e06e42b98a5f00f100f626d8839093a0b54063867500d206e42bc857514062fdc400880d100e1d3437a87bb10260b844ce87a5007a073435c817d0d9e298c0c34069893a136c33a88390ca229442f985710e9a204c0348387030d01a626d8839093a0b540638675077201a40dc85791406200444482e1051901a624e84db0cea1b7c52886f50f76204c1188598809f013c4114053863220aa027c83d004a003441889d9058220e41af87311042014c10d81b104f610ac0274053801a20c4012835f13b221cc21d804f920a1a9201bc41910590096012804f00a61ff401b8835013e0c6441184c9107206fc04a8069106619d42fd84a308a619c407484cb09e213f4232869908121d3440688070e6e1f2c50c8583075a0edc241841105d20dec4ff882c81d3128c1c788830b2a10f40c488c10f0e07ea04fc095004a20cc41c809f121e208a04fc04f012f0c643fe4069809e00dc41a80530a02248c4c640379072013c04a87fd004a20cc6228069076617ec18c8823037e132401d858301d220140d987d10f9e00dc15286d70e7227bc1ec86eb0eee2d3420b40698bf616cc3d187c70fa20c6443186d70e5a0c6c411402580a61ff403488350952009412d890302be067c2788218804b025402987fd00d220d404d8025104619d441c8097191e132c26b84eb0f8e1f4c22084a90a920f7c4798525039e174c3ba877707ae289204dc4c10a02)))) (q (q (ReplayFast.packedGroup 6 0x16f4384801d105a052400a899f10661bcc39187b9007612843c681b300161d6c39d874f102630544808418801700041c082dd0e1219d445b8325047e08e4005874f102a106427785188017000407c85bd182a24640fb80db01be286c2af84ad0012002c35d401d800216f42b081df0e120b9c1848c930d6a286c25f840918ee034a00ac0010cfa0dcc62440138ada000600a8001106900364ec8264800300943fe800d1056000441e89d9002500060008349003d00363fe8015004a0c34006801d04ca20f200ec7fd12aa000400f801d105a328c49789a6803b00943fe89550402007c0008175061a0b9c0118833094200743798723184e0884115401d804a008c41987990ffa000400f883912aa08044d686750b6a155c18688630fa6229c5c3889d0c5200740d881c5036a0ce435c8009174612cc124806f0b5e078a00ec03b003a1cac11440238ffa0094000801f09c620e44aa89ad002a10b433a85b50aae129401187c710021a4c2f884b30822185c306848280470f7c3fe80250002007c271883912aa08044d68015085a1a442da88630fa62e1c51283d70eee008c0cd84b30d7217c40e288fd08c61c92011c7d310c612941738839004a1ff44aa85b5061a000400f808d0822120c211840d096e27541b582ae801b003441e87fd004a0c34009c01504c9003601287fd12aa007c000817509c6003441689a7100220344318757114e022436b870d182a22dc20c88330df61ac40fc80b7050d003601287fd12aa007c00084e302ea1e6400988330992128401d8023067206c400686f30e461ee456e80f5045202044cd40238ffa00944d682e70f32002450784b306621a343c7400d914e1ff40128001003e138c41c89ad0076128433a8175002a0074405872b0f9e0e5c3498229045a17c42fc81fd03f212cc0048093004615fc00686550dea2b740614023803e20e41db8bbf0d721f944e3400d914e218c000801f09c619d441c8175001a0054012857f0caa030c05b8add0d821bdc02587bd028e046a00ec8a70076007c250800109c619d441c8175001a00544ac87bf0df62b743c686f909a2221405680270f9221ac0e98397177e0b7c3e04017806a0fba009c01f01ba1a3433e40018ffa0004012802307061cc2000c83d003e20e40128029002625544158823000226b448480b5018e005c0c2818b007e01b446a878f048a04441994017935a242400b804f0c0e092c13b8057025e2482000c82d070200740ce84cf0daa000421f88010ced013e00b80fd007b0dcc2044013907a00a40128909002a007c41c8675002616d401e882b0402013c416838105ba0d6c2eb82ab044a147c2f985f90d7e1e2c5738099013a12844f4404f92120154027403d9072070c178801f004a00744168215004a242400f80ef06ea0dcc4d6803c8027007c33a8029004a2424009882b1246045c4d68053030a062c036863100aa20b40a481f310661324250803b00a21e741d68295027e228c02c8ab507a21f6420e82ba80b303e4012800303d204641398497046e0f54546871707dd01461ba805080ab062c0c2806d124624241d083bf0f3200fc12280090f1e043c1994053804a248c00f80fd009e20b40a48127106600ec04880518992009449183bf022e0dcc204878f00a201640978009156a2edc2af830901b6122c48c87210ea207dc3688c6a80a3159c13b827b0bda0c04198404f924603f41df879905ce005c0048373057a102201fc909030a062c3af88d500da09140958276807b10243c7824b019609d43c9805903e900a600a8834804700540128329084a31d200ac015107a007c027800d1062009441c8731005220841a5882a802b1ff400f80151072008c51a8833007a20e4011801f146a02ec0288175093a136c33a85b10b6a0f6c0b285f3034d005600f84db0cea20e434b880d113220044538863004629544198215197e20ac01e85b1002a16d401f403d803e136c33a88390d2e2034400849d10161efc0118143100e1e9450a86d7114e218c435800d007a246c50e84710cae0eec53e8027070e28040da8988807b007c26d867510721a5c4068899197e20ac400849d10161efc0118143100e1e9450a88a710d608540068025015602fc01e8027158606c42ba846703a20b4c41b403f804a305401f83db0ce200944d68909182a20b417381dd06120eac2ed85a503160434331877a80a3007c33a88390bf20ee455d403f844620b201ec0b1017e007c24e802309b619d40068839028e00f42ad81b505be009c38987c9139d00f605880bf107217e42f9801f093a136c33a8b4d10a2147c1b740278e4a1d3400f80250102046c01f402388be00f400fc05d106a0034418801f098200944848027042a008c18f82e70446005c1cd838908121a2c12580cb057a05ec08485db025e09ca00bc0170276016c02c810d02221024065800880470034418801f09820094028878f00ea0094028878f0036009c029800d1062007c2608c45087210bc0114051905a009c0068831004a20e44d680510882026c32587db0b861d546514051801a20c400f84c1004a24244d683ab004e08540298c45004610bc323864b00a217441cd83890431008e419803b10720ecc264821500460fcc27287850efa1b5c0bf4051801a20c401289ad0a9e07ec2948390804f01740068831003e) (q (ReplayFast.packedGroup 6 0xb43fe80370086100c0038835006e20cc24f807f105a021c411883d0cea004407f80e9016e17c400284e901761fb403586990ce2149422c874d0dea1df406d880d092e259c08a83d5002d0016008803700da03fc201800701d202dc00d80350ffa01fc04384c106aa10e4020863f0c6e0eac00286710b4d0016201829b041e0014068407f8ffa023403f80438022001c07f80e9028a02dc0298043087a056421188c111d501fe046801101fe01fa046c7fd00da0cfc01b82e7000e03fc0748035015a1ad405040378ffa021c0088036810f025c036c06d063d005e24f801707e227fa03fc441022e0234204406d8ffa01b42e28011059a0564204814511c901b600887fd01ca17141668159000e03fc036801b016d01b633887fd00da20b4415801101ca021c08d8215070220cc00388350022311421c8cbf161a10bc39f874701b6218c3ab87390a4a116424b88b703960f5411c8207076a00cc1f6406d8ce2001c41a882b002203942e28cbf0e8e1ea4622822f02c201fc265801b097212dc238834f075a111c2a1804b00da1244071812e80ff20f441580e50022046c2e28007106a03fc190812f00fe31141d68179072a1172072c2cd0022110409f801b01bb07940a240b185d603240a34095819200ba044c029011100de2e18036810f171400380ff0129005e1da8016806f03ac00283fe803f11044d680290c95004600887fd01ca03744118007106a20f426d801f0fd2203436b803712f620ca01bc007106a136c3f48801114e03fc2e180870dde0cfc3118036803f007c1aa808701d2001c41a80ff0ce202c4504882c81630b9c00380ff01d202b403a80a10162104c35a810d0d1605142048053084603c2043c5c30cea001c41a80ff01d6021c03a816f0be201fc055839c81cb0374411882b05aa001c41a883d09b61c6441e80dd000e20d433a836305aa136c48480e5000e03a401489ad05b20222072c0eb027605ca06ec319107a20ac0038b631069034602f806d021604f2044c089011705e413d40878ce203fc2e183db0b4a03f2042c05501a20cba003c007002300443fe405988aa128c12040078ffa001c41e400b88aa0d0c08882510fe9001e072800b000e06c404280870116016400d88f281170bc418f80e90086230407f8053117e0d3c3168447013a01b4278852709461532042c1b113161b34403808501d21cfc45382d501fe117c3a189290be2014c04584c105b626fc25684af008620b409c89b3068631641b5884281170154366880701fe2d1436a882d01aa0dda042c7af024d001e072800b010a330c36688071662330c3a286d101de20cc07f80e901ba006c0458823000e06ec01d822903ee05242d384a30c6e055a045c0dd003603fc07481190236128c19a40858016039406e85f1010a12c4411408581fe03a403f805502320dcc22a80ef059a062c1048235008a022c042845d02fd062e07f80e900fe015408c837308aa00240c4817f905a03a433a80ff02fe20043ab88a7133e196c4cc418986861ad2072c00b05e2039418f418785a224ea000c7df0001061645a800082430484000417f88c20002076c0ed000105f6269800082f7189c0004177910200020b9c7b5000105be164800082d72384000416591a200020b0c5c10001057e29a800082b30c1c0004155923e00020a8c8ad0001053e0f68000829b07840004147902200020a2cc770001050e0f5800082830bcc000413f856a000209dc1d9000104e650d8000825f31cc000412d868e0002095c8d90001049e4328000823f0f04000411d8382000208dc76b000104660cb8000822f0bdc000410f88ea0002084c92d0001040e3f5800081ff158400040fd8d520002077c6a1000103ae36e800081d316f400040e582ee000206ec6cb00010366578800081ab0e6400040d385de0002065ca790001030e297800081830a0400040b782e6000205ac16b000102ce427800081631d9c00040ad92a60002052c71d00010286649800080c7018c000409d98ce000204dca77000102664b48000812b1e0c000409195fe0002046c51b000102264ee8000810327cc000407f8b16000203dc1d5000101e60f7800080eb076c00040658b92000202ec3c70001004e00983bc80b70f2400040598b0a000202ac3cd0001014e2c3800080a31624000404f8b1a0002025c58f000100fe2b28000807b158c000403594220002014c1510001009e2e58000804b183c00040238786000200ec5cd0001002e41e87fd029e20ac0058215003a0c3419f882d004600a4251846f0002158401285bd03b6065a011c001000e08540a48023106616fc58086dc804700042718175070219d42b084a11172147c01185bd133d008e01d84e302ea1bcc38387230f722004011401d8016085400e80270053000420881db10da15842de81970d96162c278845508f606a431f8156804f000410a82c903e2009600085bd143631dc021820e803b00042b0845f003a104412981db05d216f436581970b1617c423d807a803b00040a484e302ea19d400382150ac2247c419803b0942007c2de801d105a0e044cf88b90de61c1c39187b91002147c011cadd0d6206cc37c869b0bee214200fc7090001002e1aa8923001614044c640158002248c16488d11022002412a8c0d04b200f2005c00112460b2400382150ac2) (ReplayFast.packedGroup 6 0x33c00080ad082602ac00780cb0c7600c2007c00b06aa13040068003075a05e41e7846d027a153c2a9844b020e12241968150800f00140058143061a00a44d68275046e001c4168ca30e9a1cec45b4007800a002c1868029028626b413a8007048a092c0398633111500361738501124602540b7803506121cf42424009800a003c2718011001a002410084a10026309c1158361037a097c02e869a802704a43924009800a003c008800d0016000c1ee8143061a00a44d6827504f6002425581790682020402781470cd22caa004c00b061a050c001816502d6114c0008ab50012013c0a3824908f602ac41686fb086a1bca007c00d002212840078015002620d40c78ca9002f00142db808e802b0014100882d19460e043a6875110f21cec36888b704ae08aa009c0050016248c100845300760d541738309036202844a48189021a1c8c395855f10c6256406d80f5062e059c1b580950f8a0dd40608408801f002c1aa80030286012c00a8029135a003a008c9550015003e045804e801b000c419400b8016020c18f800510560b54001883300160f7400681670982330c05c873f0e8e218c3e98959001e00440098835188a0e543f080f7172e0c0c00b865307d20f840ad830f0b35004e2518077091d00462928541028a05ea007c01b0a8a05ea006c0050cea1a4441582d5000620cc0068cc301721cfc3a386cd10c625643d48807001e20d46228395119609e40b48017075a0ed41d780c302b617dc1c388b0801f0014166800b004e056400183dd001e128c008882d06d2246442180db12a2123c0b18525072205145f284088023002c251801111aa111c0bd801b0aa50046002800b09460b340ac800307ba004400d84f1005605ec204853b0d1617ac5e4848f11460cf2008c453094626342a980a50a9a313406b8447048214a4051824d0811003e16680270006053401480c301a622fc2238018801b0b3433a882b05aa000c419800b072600340098835045e311465f873f0e8e1d1443187570f521cd413c801d105a0e0448c800f14e20c940e580df0202004435d8705009a01f40e3828304d100760028cbf0e8e256439f886305aa0e4c0d5836b11aa0f94586871b00de2e5c07082048027009c0094019800a01540bb8045053a18ca00bc1711501004e25184530a0231342a6890b0a4a00fc03d8118801b009c484800c801f001441582d5031a0c0c4d1873f01be00e40198863043a056c35e830f036e1572006c0170019002e0058003001e00940c28141002613344388005105620b416b80c51066126c22f83dd0956060450682a710461d1c22580270f520264034400f8016000c419849b107a136c59b882a801b000c16680188017002c001800f105620cc411801d0302003200ec2611069003e005801d105620d405c8175000a000c41984a1023e0f740af8027004a0614166817d0a120d14007864b105a11dc224838100ce22cc2968b26803b002c1ae815e80170c7c0058834803305340138088801720ac00583491079002e013882b05aa005c41e86750032007400f882d0686002a00fc38100461b5400f818c804719fc47f8b44803f02bc05e83810cea1b54098812510022034380875702da29fa00ec4cb06ea0dcc3a18409036205da00cc0ab018e063401f807b0d9a314c028400b810a0cbc47a805b001610240bb8bfd025e03ec017400b81b204440a9800a802f00141668003121200a4061814d04f6015413a80570426011411a4013823e0d7401286a48007000c0168013023a000a009c013000600940328091028221c41ae882b106a20b448383810e7e1d1c3ab86d30269004e011800300ca003e08f80250a12014c099801c800f23041d488c48007000c0328441094e23a43c3864b00320372001c83d001e001c4118835000a000c05d849d02ea138c33a89330d2e2eb407388030e9a1bd44068657089e14846518a1d0e1a2534053826c800f0c64003400f800e114c0aa84a5078a033400080a10205001e002800309c60f7c003882b017220d40ba898f031a0b5424e8395119e2694327844f089a1d1c36683030e9a003c369880701c2089c1598123002601c43b787710dfa087408240078006055405583eb1055000e0038037107a001400f803d105a0b74032895506aa130433a804119460e043a6873b064a03e4021839b003602d400180c9002d010e22083a6807b01941aa84c1009201e40508305012a043409b839b0036052c02f4037800e308441184c1088207fc00c80318872051200fc065003d005e02f8136800f005c01e8355107a001c018882d0bba2004431800519462552018c95507be0b9c02480750142104c08680050126080424e845b0152036c01b80bf006203cc3a586f50cae131a01bc0050cea080424e84db00ba1a4c01b87a100861eaa02ec00504022004406804390c61b5c5ff815c806f001433a8201093a136c2ff80370cae0b7c021846880930014173806506aa02cc09084090d1a044419b877b07160e7c2228048800f02c4003404b816219ac01f809f0011001e014806500c6001c00440438ee6004a01ec017107a2d8c4154017906a005c4918154806f2e4c18a403588ae04b200bc017063d007601e8408802f007401181090256031c27c8023021e121422b812e80231c440c1400780ba053c02540058022))) (q (ReplayFast.packedGroup 3 0xcfc35a845b05ce128c076848300c2102406a8bfd1182061c089400d80120044003800310660054000800b067e0b9c18480ab001a20d424f8933002d0036002800b067e0b9c1848011042a002400183dd0946114c20880cd0f36196c006801b04820512006c00500060f74229800b067e0b9c18480cd09461e6c32d80cb0422027423e805880030014260800b06aa001c001883305ce003441a849f002e215400081b100f20c140508c2708b6043404a80a90e461cac09b839b01b6218c4ac805f00de278a000c00b06aa130400682e700060c2406480cf0002003c010809a801f002c1aa82e70006130400683090192) (q (ReplayFast.packedGroup 1 0xc4198007002a000400681b100f20c140508c27008e1c8c392872b10c621544ac800f106a127c27489fb017609e43f6846b14ce105c505400f8016) (ReplayFast.packedGroup 0 0x3fe80010016047441e4001800a004410a80090016))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h30 h43 h56 h58 h60 h63 h64 h92 h107 h122 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3873,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u27 Z926 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2776 u56 56)⟩,⟨(R u7 Z344 7),(R u7 Z1135 7),(R Z2166 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z621 u5 5),(R u92 Z1316 92),Z2368,Z3445⟩,⟨Z778,(R u63 (R u27 Z1566 27) 63),(R Z2566 u58 58),Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3978,(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,(R u101 Z1934 101),Z2804⟩,⟨(R u65 Z415 65),Z1177,(R u12 Z2241 12),Z3204⟩,⟨Z674,(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u124 124),(R u63 Z2392 63),Z3506⟩,⟨(R u1 Z823 1),(R u92 Z1638 92),Z2630,Z3707⟩⟩,⟨⟨Z186,(R Z1046 u5 5),(R u120 Z2054 120),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u12 Z456 12),Z1219,(R u101 Z2316 101),Z3325⟩,⟨Z704,Z1528,Z2470,Z3564⟩,⟨Z878,Z1750,Z2677,Z3763⟩⟩,⟨⟨(R Z298 u69 69),Z1095,Z2119,(R u121 Z2938 121)⟩,⟨(R u27 (R u12 Z499 12) 27),(R u57 (R u27 Z1251 27) 57),Z2344,Z3382⟩,⟨(R u71 Z749 71),Z1544,(R u121 Z2516 121),Z3613⟩,⟨Z903,Z1822,(R u101 Z2729 101),Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3877,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z947,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2784⟩,⟨(R u71 Z364 71),(R u7 Z1146 7),(R u107 Z2202 107),(R u121 Z3138 121)⟩,⟨Z628,(R Z1339 u122 122),Z2372,Z3452⟩,⟨Z794,(R u63 (R u27 Z1572 27) 63),(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,(R Z994 u28 28),(R u101 Z1939 101),(R u63 Z2824 63)⟩,⟨Z436,Z1187,Z2260,(R Z3209 u122 122)⟩,⟨Z679,Z1473,(R u107 Z2415 107),Z3512⟩,⟨(R u65 Z845 65),(R u92 Z1649 92),Z2643,Z3713⟩⟩,⟨⟨Z247,Z1054,(R Z2059 u103 103),(R (R u120 Z2910 120) u128 128)⟩,⟨Z472,(R u120 Z1223 120),Z2325,Z3331⟩,⟨(R u7 Z716 7),Z1532,(R Z2482 u128 128),Z3570⟩,⟨Z882,Z1755,(R u120 Z2685 120),Z3776⟩⟩,⟨⟨(R u71 Z321 71),(R Z1102 u30 30),(R Z2138 u58 58),(R u121 Z2942 121)⟩,⟨(R u12 Z548 12),(R u121 Z1270 121),Z2348,Z3388⟩,⟨(R u12 Z759 12),Z1551,(R u121 Z2529 121),Z3618⟩,⟨Z907,Z1834,(R u101 Z2740 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z968 u67 67) u91 91),(R u37 Z1908 37),(R u120 Z2791 120)⟩,⟨Z386,(R u71 Z1161 71),(R u107 Z2219 107),Z3158⟩,⟨Z635,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2376,Z3469⟩,⟨Z804,(R (R Z1605 u91 91) u127 127),Z2594,Z3670⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4076 u60 60) u124 124),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u92 Z1010 92),Z2022,(R u120 Z2839 120)⟩,⟨(R u12 Z444 12),Z1199,(R u37 Z2285 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z690,Z1493,(R Z2456 u64 64),Z3527⟩,⟨Z864,Z1724,Z2647,Z3752⟩⟩,⟨⟨Z264,(R Z1072 u69 69),(R (R Z2086 u33 33) u43 43),(R u57 Z2925 57)⟩,⟨Z484,(R u120 Z1228 120),Z2333,Z3335⟩,⟨Z728,Z1536,(R Z2486 u128 128),Z3577⟩,⟨Z891,(R Z1761 u97 97),(R Z2697 u124 124),Z3783⟩⟩,⟨⟨(R u7 Z335 7),Z1121,(R Z2143 u58 58),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R (R u12 Z569 12) u28 28),Z1288,Z2356,Z3408⟩,⟨(R u12 Z769 12),(R u63 Z1557 63),Z2547,Z3635⟩,⟨Z911,Z1843,Z2753,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z974,(R u37 Z1915 37),(R u120 Z2795 120)⟩,⟨(R u1 Z396 1),(R u71 Z1171 71),Z2223,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z651 u69 69),(R u92 Z1431 92),Z2380,Z3483⟩,⟨(R Z810 u76 76),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2616 u59 59),Z3696⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4155 u60 60) u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1025,(R (R Z2035 u39 39) u56 56),(R u120 Z2889 120)⟩,⟨(R u12 Z452 12),Z1210,(R u101 Z2307 101),Z3319⟩,⟨Z700,Z1497,(R Z2461 u64 64),Z3536⟩,⟨Z873,Z1729,Z2663,Z3758⟩⟩,⟨⟨Z290,Z1080,(R u121 (R u107 Z2102 107) 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z490 u76 76),(R u57 Z1244 57),Z2340,Z3341⟩,⟨(R u71 Z742 71),Z1540,(R u57 Z2493 57),Z3591⟩,⟨Z897,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u37 Z2710 37),Z3789⟩⟩,⟨⟨(R u7 Z340 7),Z1127,Z2156,(R u57 Z3111 57)⟩,⟨Z599,(R (R Z1312 u28 28) u58 58),Z2362,Z3437⟩,⟨Z774,(R u63 Z1562 63),Z2560,Z3645⟩,⟨(R u27 Z919 27),Z1867,Z2770,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z932 27),(R u101 Z1891 101),(R u120 Z2780 120)⟩,⟨Z360,(R u7 Z1139 7),(R Z2167 u122 122),(R u57 Z3124 57)⟩,⟨(R Z623 u5 5),Z1320,Z2369,Z3446⟩,⟨Z782,(R u63 Z1568 63),(R Z2567 u58 58),Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3996 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u101 Z1936 101),Z2806⟩,⟨(R u65 Z418 65),Z1182,(R u107 Z2250 107),(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z675 u30 30),(R Z1469 u30 30),(R (R Z2404 u39 39) u43 43),Z3508⟩,⟨Z833,(R u92 Z1643 92),Z2633,Z3708⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1050,Z2055,(R (R u120 Z2907 120) u128 128)⟩,⟨Z458,Z1220,(R u101 Z2317 101),Z3327⟩,⟨(R u7 Z710 7),Z1529,Z2472,Z3566⟩,⟨Z879,Z1752,(R u120 Z2679 120),Z3764⟩⟩,⟨⟨(R u7 Z305 7),(R Z1097 u30 30),Z2122,(R u121 Z2939 121)⟩,⟨(R u107 Z532 107),(R u57 Z1253 57),Z2345,Z3384⟩,⟨(R u71 Z751 71),Z1545,(R u121 Z2519 121),Z3614⟩,⟨Z904,Z1825,(R u101 Z2732 101),Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3878,Z35,Z35⟩,Z950,Z1905,Z2786⟩,⟨(R u71 Z365 71),(R u7 Z1148 7),(R u107 Z2205 107),(R u121 Z3149 121)⟩,⟨Z629,(R u27 Z1352 27),Z2373,Z3456⟩,⟨Z798,Z1581,(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4031 u60 60) u124 124),(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z995 u28 28),(R u101 Z1940 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z440,Z1193,(R (R Z2275 u76 76) u124 124),(R (R Z3210 u122 122) u128 128)⟩,⟨Z680,Z1487,(R u107 Z2421 107),Z3514⟩,⟨(R u65 Z849 65),(R Z1656 u128 128),Z2644,Z3715⟩⟩,⟨⟨Z258,Z1058,Z2064,(R (R u120 Z2911 120) u128 128)⟩,⟨Z473,(R u120 Z1224 120),Z2329,Z3332⟩,⟨(R u7 Z720 7),Z1533,Z2483,Z3572⟩,⟨Z883,Z1756,(R u120 Z2686 120),Z3778⟩⟩,⟨⟨(R u71 Z330 71),Z1103,(R Z2140 u58 58),(R u121 Z2943 121)⟩,⟨(R u12 Z551 12),(R u121 Z1271 121),Z2349,Z3390⟩,⟨(R u12 Z764 12),Z1553,(R u121 Z2532 121),Z3619⟩,⟨Z908,Z1839,(R u101 Z2742 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z969 u67 67) u91 91),(R u37 Z1909 37),(R u120 Z2792 120)⟩,⟨Z387,(R u71 Z1165 71),(R u107 Z2220 107),(R (R Z3179 u58 58) u64 64)⟩,⟨Z637,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2377,Z3477⟩,⟨(R Z806 u76 76),Z1606,Z2601,Z3675⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4111 u60 60) u124 124),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1011 92),Z2026,(R (R Z2858 u103 103) u127 127)⟩,⟨Z447,(R Z1205 u56 56),(R u37 Z2291 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z691,Z1494,Z2457,Z3528⟩,⟨Z865,Z1726,Z2650,Z3754⟩⟩,⟨⟨Z267,(R Z1075 u69 69),(R u121 (R u107 Z2093 107) 121),(R u57 Z2926 57)⟩,⟨Z485,Z1235,Z2335,Z3337⟩,⟨(R u71 Z736 71),Z1537,(R Z2487 u128 128),Z3578⟩,⟨Z892,(R Z1763 u97 97),Z2700,Z3784⟩⟩,⟨⟨(R u7 Z337 7),Z1123,Z2144,Z3105⟩,⟨(R (R u12 Z570 12) u28 28),(R (R Z1309 u28 28) u30 30),Z2358,Z3432⟩,⟨(R u12 Z770 12),(R u27 Z1558 27),Z2548,Z3641⟩,⟨Z913,Z1844,Z2758,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z976,Z1931,Z2796⟩,⟨(R u1 Z398 1),(R u71 Z1172 71),Z2234,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z652,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2381,Z3488⟩,⟨Z811,(R (R Z1631 u28 28) u64 64),(R Z2618 u59 59),Z3701⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4159 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,Z1028,(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨(R u12 Z453 12),(R u120 Z1212 120),(R u101 Z2310 101),Z3321⟩,⟨Z701,Z1498,Z2463,Z3538⟩,⟨Z875,Z1732,(R (R Z2668 u56 56) u60 60),Z3759⟩⟩,⟨⟨Z293,Z1083,(R u121 (R u107 Z2106 107) 121),(R u121 Z2935 121)⟩,⟨Z493,(R u57 Z1245 57),Z2341,Z3351⟩,⟨(R u71 Z745 71),Z1541,(R u57 Z2497 57),Z3593⟩,⟨Z899,(R u107 Z1799 107),(R u37 Z2712 37),Z3792⟩⟩,⟨⟨(R u7 Z341 7),Z1128,Z2158,(R u57 Z3112 57)⟩,⟨Z602,(R (R Z1313 u30 30) u58 58),Z2365,Z3439⟩,⟨(R u12 Z775 12),(R u63 Z1563 63),(R Z2562 u58 58),Z3651⟩,⟨Z921,Z1869,Z2771,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z935 27),(R u101 Z1892 101),(R u120 Z2781 120)⟩,⟨(R u71 Z361 71),(R u7 Z1141 7),(R Z2168 u122 122),(R u121 Z3136 121)⟩,⟨(R Z625 u5 5),(R u92 Z1328 92),Z2370,Z3449⟩,⟨Z787,(R u63 Z1569 63),Z2586,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z991 u28 28),(R u101 Z1937 101),(R u63 Z2817 63)⟩,⟨(R u65 Z424 65),Z1183,(R u107 Z2251 107),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z676 u30 30),(R Z1470 u30 30),(R u107 Z2409 107),Z3509⟩,⟨(R u65 Z840 65),(R u92 Z1644 92),Z2641,Z3710⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1051,(R u120 Z2056 120),(R u120 Z2908 120)⟩,⟨Z459,(R u120 Z1221 120),(R u101 Z2320 101),Z3328⟩,⟨(R u7 Z713 7),Z1530,Z2476,Z3568⟩,⟨Z880,Z1753,(R u120 Z2680 120),Z3767⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1098 u30 30),Z2124,(R u121 Z2940 121)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R u57 Z1254 57),Z2346,Z3385⟩,⟨Z754,Z1546,(R u121 Z2523 121),Z3615⟩,⟨Z905,Z1831,(R u101 Z2734 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R u37 Z1906 37),Z2788⟩,⟨(R u71 Z366 71),(R u7 Z1149 7),(R u107 Z2217 107),(R u121 Z3150 121)⟩,⟨Z631,(R u27 Z1355 27),Z2374,Z3458⟩,⟨Z799,Z1582,(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨Z153,(R (R Z4062 u60 60) u124 124),Z153,Z153⟩,(R Z996 u28 28),Z1957,(R u120 Z2833 120)⟩,⟨(R u12 Z441 12),Z1194,Z2276,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z682,Z1489,(R (R Z2432 u103 103) u127 127),Z3515⟩,⟨(R u65 Z851 65),Z1712,Z2645,Z3733⟩⟩,⟨⟨Z259,Z1064,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨Z476,(R u120 Z1226 120),Z2330,Z3333⟩,⟨(R u7 Z722 7),Z1534,(R Z2484 u128 128),Z3574⟩,⟨Z884,Z1758,Z2689,Z3780⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1107,(R Z2141 u58 58),(R u121 Z2944 121)⟩,⟨(R u12 Z553 12),(R u121 Z1279 121),Z2351,Z3397⟩,⟨(R u12 Z765 12),(R u27 Z1554 27),Z2541,Z3620⟩,⟨Z909,Z1840,(R u101 Z2746 101),Z3825⟩⟩⟩,⟨⟨⟨⟨Z61,Z3883,Z61,Z61⟩,Z970,(R u37 Z1912 37),(R u120 Z2793 120)⟩,⟨(R u1 Z389 1),(R u71 Z1167 71),(R u107 Z2221 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z644,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2378,Z3479⟩,⟨(R Z807 u76 76),(R (R Z1627 u28 28) u30 30),Z2607,Z3689⟩⟩,⟨⟨⟨Z157,(R (R Z4137 u60 60) u124 124),Z157,Z157⟩,Z1019,Z2029,(R u120 Z2886 120)⟩,⟨Z450,(R Z1206 u56 56),Z2299,Z3317⟩,⟨Z693,Z1495,(R Z2458 u64 64),Z3531⟩,⟨Z868,Z1727,Z2651,Z3756⟩⟩,⟨⟨Z285,Z1076,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨Z486,(R u57 (R u27 Z1239 27) 57),Z2336,Z3338⟩,⟨(R u71 Z739 71),Z1538,Z2488,Z3579⟩,⟨Z894,Z1765,(R u37 Z2703 37),Z3786⟩⟩,⟨⟨(R u7 Z338 7),Z1124,Z2145,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R u12 Z571 12) u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2359,Z3433⟩,⟨(R u12 Z771 12),(R u27 Z1559 27),Z2551,Z3642⟩,⟨Z914,Z1849,Z2760,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,Z977,(R u101 Z1932 101),Z2797⟩,⟨(R u1 Z402 1),(R u71 Z1174 71),(R u12 Z2236 12),Z3193⟩,⟨Z661,(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u124 124),Z2382,Z3500⟩,⟨(R u1 Z814 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2620 u59 59),Z3703⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4165 u60 60) u124 124),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1030,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨(R u12 Z454 12),(R u120 Z1215 120),(R u101 Z2311 101),Z3322⟩,⟨Z702,Z1499,Z2465,Z3550⟩,⟨Z876,(R Z1735 u33 33),(R u120 Z2674 120),Z3760⟩⟩,⟨⟨(R Z295 u69 69),Z1086,(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨(R u12 Z494 12),(R u57 (R u27 Z1248 27) 57),Z2342,Z3352⟩,⟨(R u71 Z746 71),Z1542,(R u57 Z2503 57),Z3594⟩,⟨Z901,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2716 37),Z3794⟩⟩,⟨⟨(R u7 Z342 7),Z1129,Z2161,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z605,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2366,Z3441⟩,⟨(R u12 Z776 12),(R u27 Z1564 27),(R Z2563 u58 58),Z3653⟩,⟨(R u27 Z922 27),Z1870,Z2772,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z940 u3 3),(R u101 Z1901 101),(R u120 Z2783 120)⟩,⟨(R u71 Z362 71),(R u7 Z1145 7),(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨Z626,Z1331,Z2371,Z3451⟩,⟨Z788,(R u63 (R u27 Z1571 27) 63),(R Z2588 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4014 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z992 u28 28),(R u101 Z1938 101),(R u63 Z2821 63)⟩,⟨(R u65 Z431 65),Z1184,(R u107 Z2254 107),(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z678 u30 30),(R Z1472 u30 30),Z2412,Z3510⟩,⟨(R u65 Z843 65),Z1646,Z2642,Z3712⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1053,(R u120 Z2057 120),(R (R u120 Z2909 120) u128 128)⟩,⟨Z460,Z1222,(R u101 Z2322 101),Z3330⟩,⟨(R u7 Z714 7),Z1531,Z2479,Z3569⟩,⟨Z881,Z1754,Z2683,Z3775⟩⟩,⟨⟨(R u71 Z320 71),(R Z1101 u30 30),Z2126,(R u121 Z2941 121)⟩,⟨(R u12 Z547 12),(R u121 Z1268 121),Z2347,Z3386⟩,⟨Z758,Z1547,(R u121 Z2525 121),Z3616⟩,⟨Z906,Z1833,(R u101 Z2736 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z964 u67 67) u91 91),(R u37 Z1907 37),(R u120 Z2790 120)⟩,⟨(R u71 Z370 71),Z1151,(R u107 Z2218 107),(R Z3155 u127 127)⟩,⟨Z632,(R u27 Z1358 27),Z2375,Z3467⟩,⟨Z800,(R (R Z1604 u91 91) u127 127),(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨Z154,Z4070,Z154,Z154⟩,(R u92 Z1007 92),Z2011,(R u120 Z2836 120)⟩,⟨(R u12 Z443 12),Z1196,(R u37 Z2278 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z687,Z1490,Z2435,Z3524⟩,⟨Z859,Z1723,Z2646,Z3746⟩⟩,⟨⟨Z261,Z1067,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨Z483,(R u120 Z1227 120),Z2332,Z3334⟩,⟨(R u7 Z723 7),Z1535,(R Z2485 u128 128),Z3575⟩,⟨Z887,(R Z1760 u97 97),(R u120 Z2692 120),Z3782⟩⟩,⟨⟨Z334,Z1109,(R Z2142 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u12 Z568 12),(R u121 Z1280 121),Z2353,Z3401⟩,⟨Z768,Z1556,Z2544,Z3632⟩,⟨Z910,Z1842,Z2748,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,(R u37 Z1913 37),(R u120 Z2794 120)⟩,⟨(R u1 Z392 1),(R u71 Z1169 71),(R u107 Z2222 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z647 u69 69),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2379,Z3481⟩,⟨(R Z809 u76 76),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2613,Z3690⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4150 u60 60) u124 124),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1023,(R (R Z2034 u39 39) u56 56),(R u120 Z2888 120)⟩,⟨(R u12 Z451 12),Z1209,(R u101 Z2304 101),Z3318⟩,⟨Z699,Z1496,(R Z2460 u64 64),Z3534⟩,⟨Z869,Z1728,Z2657,Z3757⟩⟩,⟨⟨Z287,Z1077,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨(R Z487 u76 76),(R u57 Z1242 57),Z2339,Z3339⟩,⟨(R u71 Z740 71),Z1539,(R u57 Z2490 57),Z3589⟩,⟨Z895,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u37 Z2706 37),Z3787⟩⟩,⟨⟨(R u7 Z339 7),Z1126,Z2154,(R u57 Z3110 57)⟩,⟨(R (R u12 Z572 12) u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2361,Z3434⟩,⟨Z773,(R u63 (R u27 Z1560 27) 63),Z2553,Z3644⟩,⟨Z917,Z1865,Z2762,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z3977 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,(R u101 Z1933 101),Z2799⟩,⟨Z410,(R u71 Z1175 71),(R u12 Z2238 12),Z3194⟩,⟨(R Z673 u30 30),(R (R u92 (R (R Z1444 u76 76) u91 91) 92) u124 124),(R u63 Z2385 63),Z3505⟩,⟨(R u1 Z817 1),(R u92 Z1637 92),Z2626,Z3706⟩⟩,⟨⟨Z180,Z1032,(R u120 Z2053 120),(R u120 Z2901 120)⟩,⟨(R u12 Z455 12),(R u120 Z1217 120),(R u101 Z2313 101),Z3324⟩,⟨Z703,Z1527,Z2466,Z3563⟩,⟨Z877,Z1749,Z2676,Z3762⟩⟩,⟨⟨(R Z296 u69 69),Z1089,Z2117,(R u121 Z2937 121)⟩,⟨(R u27 (R u12 Z496 12) 27),(R u57 (R u27 Z1250 27) 57),Z2343,Z3359⟩,⟨(R u71 Z748 71),Z1543,(R Z2511 u33 33),Z3596⟩,⟨Z902,Z1818,Z2722,Z3795⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1132 7),(R Z2164 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z609,(R u92 Z1315 92),Z2367,Z3443⟩,⟨(R u12 Z777 12),(R u27 Z1565 27),(R Z2565 u58 58),Z3654⟩,⟨Z924,(R u37 Z1885 37),Z2773,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
