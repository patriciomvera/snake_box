import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109963377180726) (lf 286725) (lf 286725)) (lf 1324114369164197927) (lf 1486246157188972620) (lf 7315742765)) (node (node (lf 1433735) (lf 139653010145376) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 50583239802948) (lf 2056315)) (node (lf 119307817394327) (lf 1107989974220161174) (lf 6241820749) (lf 3227927)) (node (lf 53328528744465) (lf 141300197744817) (lf 15772459235) (lf 14228185172))) (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (lf 127555161342116) (lf 14832771277) (lf 69826438291503)) (node (lf 11879587985) (lf 1450159) (lf 51682885550102) (lf 999516)) (node (lf 120409073885339) (lf 1126004372998078618) (lf 69825498701911) (lf 3178801)) (node (lf 123708011454621) (lf 55531042086981) (lf 1062975421309026468) (lf 117657945423896))) (node (node (node (lf 40133852209157) (lf 14228676692) (lf 40133852209157) (lf 40133852209157)) (lf 102816082649251) (lf 1712209) (lf 17248936113)) (node (lf 10182981046450943836164) (lf 3959840803) (lf 119311441666201) (lf 9445881521099734106334)) (node (lf 1302559) (lf 69823216705591) (lf 8265145767599913156766) (lf 3178833)) (node (lf 11476967587) (lf 1630279) (lf 9076843046387410583718) (lf 125354795368476))) (node (node (node (lf 86321394720901) (lf 15033172047) (lf 86321394720901) (lf 86321394720901)) (lf 1062946280693907620) (lf 5839167571) (lf 2023651)) (node (lf 118208171548823) (lf 1499191) (lf 14832853203) (lf 3285391)) (node (lf 14966579355) (lf 105015911309471) (lf 123709622460577) (lf 3309935)) (node (lf 125906229436579) (lf 468414498119122952) (lf 15638241481) (lf 12215287862)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 12282355879) (lf 1794243) (lf 13429720636300764741676)) (node (lf 2214731789) (lf 16040452267) (lf 119311307530437) (lf 1007675)) (node (lf 118757524684936) (lf 1531963) (lf 123709890978005) (lf 3326235)) (node (lf 87046200935750735069642768) (lf 140750441922720) (lf 15772442787) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 127555161325704) (lf 13758931085) (lf 17114718443)) (node (lf 1204243) (lf 1450157) (lf 122609976533143) (lf 69827243663423)) (node (lf 120409073868947) (lf 1564735) (lf 69825364418591) (lf 3277119)) (node (lf 123708011454609) (lf 125907840344261) (lf 61029808365607) (lf 94568469331996))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064430763) (lf 12396576851988690042896) (lf 1071986469257216176)) (node (lf 30238650343447) (lf 12148170915) (lf 123709622395033) (lf 9445881518900173848766)) (node (lf 6375612447) (lf 69823216672799) (lf 53332690051105) (lf 3277139)) (node (lf 15235113123) (lf 1468229559387799623) (lf 7047274597) (lf 100067101294636))) (node (node (node (lf 95118293049477) (lf 17047347326) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693858444) (lf 5839151123) (lf 2056403)) (node (lf 118209782145171) (lf 34638307581975) (lf 14698569883) (lf 3227913)) (node (lf 1318945) (lf 140200551833775) (lf 9445746397716005191840) (lf 3219847)) (node (lf 12148056197) (lf 119310502125765) (lf 7315742819) (lf 13423247432)))) (node (node (node (node (lf 1335431) (lf 139650191573046) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 1679437) (lf 15906676941)) (node (lf 3288604689) (lf 8781505959783715651750) (lf 118761551708356) (lf 17114816747)) (node (lf 32437673631771) (lf 549473243359428634) (lf 123709890928797) (lf 3326245)) (node (lf 106113677910169) (lf 1614019) (lf 59930162274341) (lf 12080840728))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 663631) (lf 17114718383)) (node (lf 1812127763) (lf 12953460881) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 1286173) (lf 69823350956091) (lf 123710025195735) (lf 3211591)) (node (lf 1335331) (lf 125907571875973) (lf 468430992672604198) (lf 105563585773596))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 59926403964965) (lf 123709085556881) (lf 1007715)) (node (lf 47832447049751) (lf 12282388627) (lf 1008925627905540248) (lf 141304358772929)) (node (lf 6375596055) (lf 106115691405471) (lf 53332488618016) (lf 3277151)) (node (lf 55528357404677) (lf 8486466157489704943750) (lf 15638257893) (lf 109962706092076))) (node (node (node (lf 647185) (lf 126458065109076) (lf 647185) (lf 647185)) (lf 4228259887) (lf 14295916691) (lf 1728691)) (node (lf 7896026205551489900678) (lf 34088551759894) (lf 6510321755) (lf 3211535)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 1859683) (lf 1474695)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 7449960491) (lf 14362771542)))) (node (node (node (node (lf 873787397950718084) (lf 12482895930) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879637129) (lf 6241755205) (lf 1067481769849749676)) (node (lf 10805715085) (lf 1369121227842879504) (lf 47834326425623) (lf 16846119099)) (node (lf 87421711769747) (lf 102816351084699) (lf 995415378645057692) (lf 3326247)) (node (lf 106113677893785) (lf 1613893) (lf 486445941139210276) (lf 13087473688))) (node (node (node (lf 1237127) (lf 139650862661696) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 1712335) (lf 9372022478413690945710)) (node (lf 15944596496403) (lf 1466419) (lf 119311441764553) (lf 140204578824415)) (node (lf 120957017759898) (lf 69823350956079) (lf 123710025162911) (lf 3244363)) (node (lf 3422871587) (lf 7822338331541218279556) (lf 131407143297191) (lf 13892812828))) (node (node (node (lf 13490069641) (lf 139651399532616) (lf 13490069641) (lf 13490069641)) (lf 486413501586505740) (lf 14027399313) (lf 811059)) (node (lf 87421443301523) (lf 1482930) (lf 8255152219) (lf 3195139)) (node (lf 12819112095) (lf 140200686117047) (lf 123710025179297) (lf 3178861)) (node (lf 12148056227) (lf 44535120437257) (lf 1908967) (lf 123156845821996))) (node (node (node (lf 1187975) (lf 126458199326806) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 8043744303020015894674) (lf 17114783927)) (node (lf 17593863946260) (lf 105015642742935) (lf 6510321749) (lf 3326223)) (node (lf 35736342732817) (lf 4362584112) (lf 7181492323) (lf 1597575)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 15772442795) (lf 17047126142))))) (node (node (node (node (node (lf 286739) (lf 12214460470) (lf 286739) (lf 286739)) (lf 11745419427) (lf 1679555) (lf 7315693645)) (node (node (lf 1433759) (lf 126459138850916) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 50583239802900) (lf 1040507)) (node (lf 119307280507017) (lf 1107986125593821334) (lf 6241820701) (lf 3277079)) (node (lf 53330676293657) (lf 141300197744801) (lf 15369789603) (lf 14362402902))) (node (node (node (lf 2483134469) (lf 125356808634426) (lf 2483134469) (lf 2483134469)) (lf 1044931881714614408) (lf 15906513101) (lf 13503516619794991923246)) (node (lf 14027071633) (lf 12953460911) (lf 122610110881991) (lf 8188166236)) (node (lf 102815008776339) (lf 1126004372998013082) (lf 53332690001951) (lf 3260721)) (node (lf 106113677861009) (lf 11953868503918762827780) (lf 1062977070777794724) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 14362894422) (lf 40133852274697) (lf 40133852274697)) (lf 129204361715875) (lf 53331750395977) (lf 16040730801)) (node (lf 1237015) (lf 3959840787) (lf 123709622493385) (lf 9445881521099734106302)) (node (lf 2214846491) (lf 69823216705583) (lf 9371954918371161129118) (lf 3342673)) (node (lf 12013838499) (lf 56630687899719) (lf 9076870068535266164902) (lf 126454307012636))) (node (node (node (lf 95117487743109) (lf 15301640271) (lf 95117487743109) (lf 95117487743109)) (lf 8707655931444491223180) (lf 6107603027) (lf 2023635)) (node (lf 118209782161559) (lf 34638307680295) (lf 14832853147) (lf 3326211)) (node (lf 12819095703) (lf 140200551866551) (lf 141302345441441) (lf 3342703)) (node (lf 12148121765) (lf 468418346611163144) (lf 1908937) (lf 12483723322)))) (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (lf 15503581351) (lf 1925315) (lf 15906726117)) (node (lf 2214731785) (lf 12819226791) (lf 121510599237829) (lf 8523833451)) (node (lf 972865490711134344) (lf 279255615845777434) (lf 123709890977949) (lf 3178785)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 8634112179769926238370) (lf 17046757502))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 15906611405) (lf 16040943791)) (node (lf 1543675923) (lf 106114751766673) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 981871590655615122) (lf 35738356244535) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 7084274890716363292816) (lf 112713432342661) (lf 61029808136231) (lf 12080873500))) (node (node (node (lf 9731907717) (lf 17047249022) (lf 9731907717) (lf 9731907717)) (lf 1053944579064422562) (lf 123709085556937) (lf 1153052362329948336)) (node (lf 47830836387863) (lf 12148170899) (lf 1008925627905638600) (lf 9408965512754617893054)) (node (lf 2080595991) (lf 96114251522628260181950494) (lf 53332622934096) (lf 3277149)) (node (lf 8338730055520019054755) (lf 127008023060679) (lf 57731273498697) (lf 102266124582956))) (node (node (node (lf 112711552966797) (lf 117661971955796) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 12470404365078758055954) (lf 2056371)) (node (lf 118209782210711) (lf 34088551858214) (lf 9224371956933029675162) (lf 3178765)) (node (lf 35736342749213) (lf 140200551833759) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 15369412773) (lf 110514274869385) (lf 7315742763) (lf 1474639)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 11879637157) (lf 5436448837) (lf 15906676909)) (node (lf 5436088337) (lf 1450033) (lf 120960574963908) (lf 17114816731)) (node (lf 32437539397651) (lf 4501284809600976371738) (lf 123709890863261) (lf 3211559)) (node (lf 123705863954585) (lf 1630403) (lf 486445941139456068) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609451) (lf 647239) (lf 140203773485287)) (node (lf 5570224147) (lf 1581233) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 88521223397517) (lf 35738356211759) (lf 140202833862875) (lf 3227975)) (node (lf 2617548835) (lf 125908377247941) (lf 495453140528185382) (lf 13087506460))) (node (node (node (lf 13490004101) (lf 123158724870216) (lf 13490004101) (lf 13490004101)) (lf 59926672416805) (lf 14027432081) (lf 1007699)) (node (lf 10256632915856673923090) (lf 12550824099) (lf 1794139) (lf 17248821441)) (node (lf 6375858207) (lf 140200686117051) (lf 123710025212113) (lf 3318163)) (node (lf 1315075282931302404) (lf 1646665) (lf 128108608659657) (lf 11543371820))) (node (node (node (lf 647199) (lf 139652204838996) (lf 647199) (lf 647199)) (lf 7449485359) (lf 14698602707) (lf 1126035161941164210)) (node (lf 7896026205551422750854) (lf 105015642841255) (lf 53332555816989) (lf 3244303)) (node (lf 18143888220177) (lf 9371806279240076607646) (lf 6913040483) (lf 12214919222)) (node (lf 125905692565637) (lf 8560226109437932765320) (lf 16040960235) (lf 15033860192)))) (node (node (node (node (lf 1089541) (lf 13893058618) (lf 1089541) (lf 1089541)) (lf 11879620745) (lf 7315497029) (lf 1957999)) (node (lf 10805715081) (lf 11879702701) (lf 51682885648454) (lf 8255283293)) (node (lf 102815008792731) (lf 138001260044443) (lf 1826911) (lf 3260715)) (node (lf 123705863938201) (lf 55530505183301) (lf 1062977070778040516) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 1695943) (lf 16040960209)) (node (lf 46730922074131) (lf 3959873587) (lf 119311441764505) (lf 140204578824383)) (node (lf 990879889489084556) (lf 69823350956063) (lf 140202833862815) (lf 3260747)) (node (lf 6644097059) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 116558702215196))) (node (node (node (lf 13490135177) (lf 14227767375) (lf 13490135177) (lf 13490135177)) (lf 95119232770189) (lf 15101206673) (lf 679987)) (node (lf 100615582834835) (lf 12148162724) (lf 6376087635) (lf 3227907)) (node (lf 14966595743) (lf 140200686117039) (lf 141302345490641) (lf 3211631)) (node (lf 15369281699) (lf 57729259970569) (lf 15638257865) (lf 125355869110316))) (node (node (node (lf 1302673) (lf 139652339056726) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 1744981) (lf 16577781975)) (node (lf 17593863946248) (lf 135802505322647) (lf 53332555767837) (lf 3195157)) (node (lf 53328528777233) (lf 4362584096) (lf 6913024035) (lf 13422878792)) (node (lf 56628540203047) (lf 647245) (lf 9224444023324234498218) (lf 102266795671606))))) (node (node (node (node (node (lf 141839281831940) (lf 13893025846) (lf 141839281831940) (lf 141839281831940)) (lf 12282290339) (lf 1794253) (lf 7315693613)) (node (node (lf 927837191354318982) (lf 139653278580836) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 46734747664404) (lf 1007723)) (node (lf 87971199107208) (lf 1107989974220062870) (lf 6241755165) (lf 3244315)) (node (lf 53330676293649) (lf 106115624206496) (lf 15772475619) (lf 15033491552))) (node (node (node (lf 2483200005) (lf 126456320278586) (lf 2483200005) (lf 2483200005)) (lf 127554490237064) (lf 14832738501) (lf 13503584176538449985582)) (node (lf 14027202705) (lf 12953460909) (lf 122610110881943) (lf 884828)) (node (lf 120407194820755) (lf 1126002723126591642) (lf 69825498701855) (lf 3309873)) (node (lf 123705863905425) (lf 11953940561512800755716) (lf 1892455) (lf 125354526933016))) (node (node (node (lf 1188963496839159812) (lf 15033983072) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 129205167055019) (lf 53331750395921) (lf 1153052362330144976)) (node (lf 30238247673875) (lf 12282405043) (lf 123709622493337) (lf 9445881521099733975230)) (node (lf 2214846487) (lf 69823216705567) (lf 9371950412022486253726) (lf 3195219)) (node (lf 15235063971) (lf 1468220762757857351) (lf 9076870067985174806694) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 15435874383) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907596) (lf 5704933395) (lf 2023603)) (node (lf 100615985488019) (lf 34638307680279) (lf 14967070931) (lf 3350935)) (node (lf 14966579351) (lf 140200551866543) (lf 9445746397716005191888) (lf 3252619)) (node (lf 11611185285) (lf 468418346611146760) (lf 1925227) (lf 12886376512)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (lf 15503646887) (lf 1925339) (lf 15906726061)) (node (lf 3288473609) (lf 16040452263) (lf 990910679573217476) (lf 8523833435)) (node (lf 118757994471560) (lf 549473243359494186) (lf 121510733455517) (lf 3277089)) (node (lf 106113677910173) (lf 1153027620231053472) (lf 1876069) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 12885549120) (lf 13221568645) (lf 13221568645)) (lf 32438747504683) (lf 14832738445) (lf 17114718439)) (node (lf 3422724115) (lf 12953460909) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 981886983952629915) (lf 35738356244527) (lf 105785658228184424664121374) (lf 3178821)) (node (lf 8264866511433774596240) (lf 125908377215173) (lf 495453140528414790) (lf 100066027552796))) (node (node (node (lf 110510650499205) (lf 13422420040) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 14027432137) (lf 1153052362061512880)) (node (lf 47832447000599) (lf 12550856883) (lf 1008925627905638552) (lf 17249067233)) (node (lf 6375596059) (lf 106115691405495) (lf 53332622934048) (lf 3162463)) (node (lf 1351717) (lf 7896134315035445444742) (lf 7047274569) (lf 105564659515436))) (node (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719403) (lf 14430150867) (lf 1859795)) (node (lf 6715326495144419672198) (lf 34088551858198) (lf 1810525) (lf 3326221)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 9445746397715736690848) (lf 10470088732)) (node (lf 15369281669) (lf 119311039013061) (lf 7449960547) (lf 1695924)))) (node (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (lf 11208532105) (lf 6241787981) (lf 15906480301)) (node (lf 5436219409) (lf 35737416622125) (lf 120960776315076) (lf 17114816699)) (node (lf 50031738724379) (lf 105015911211163) (lf 121510330736797) (lf 3227943)) (node (lf 123708011454623) (lf 1728707) (lf 486445941139456036) (lf 102264782405656))) (node (node (node (lf 882795696314450053) (lf 123158187999296) (lf 882795696314450053) (lf 882795696314450053)) (lf 10994736881380318601250) (lf 778319) (lf 140203773485231)) (node (lf 10403111059) (lf 1450129) (lf 9076798001593970114710) (lf 141304358887647)) (node (lf 87971467575436) (lf 35738356211743) (lf 123710025195679) (lf 3162443)) (node (lf 3422855203) (lf 117111747289221) (lf 495452590436827174) (lf 109961632350236))) (node (node (node (lf 10268844169) (lf 125357748158536) (lf 10268844169) (lf 10268844169)) (lf 486415151055323172) (lf 15101206729) (lf 1007667)) (node (lf 10256777031044749778962) (lf 12550824083) (lf 6376104027) (lf 141304291655872)) (node (lf 3468267126628559306774) (lf 106115691372719) (lf 141302345490653) (lf 3342687)) (node (lf 1315106069726666756) (lf 44535120453701) (lf 15638257893) (lf 116559775957036))) (node (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 4228243499) (lf 14430134419) (lf 17114783975)) (node (lf 1253401) (lf 105015642841239) (lf 6241869909) (lf 3260687)) (node (lf 35736342732825) (lf 1581121) (lf 7181475939) (lf 12483354682)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 15906726059) (lf 15302295652)))) (node (node (node (node (lf 1409359877) (lf 116560715481146) (lf 1409359877) (lf 1409359877)) (lf 15637815461) (lf 7315628109) (lf 69826438324327)) (node (lf 11879456905) (lf 106114751783085) (lf 51682885648406) (lf 8188166236)) (node (lf 102814874558611) (lf 855786745484361882) (lf 53332690034775) (lf 3309867)) (node (lf 106113677893777) (lf 55531042054213) (lf 1062977070778040484) (lf 10201194520))) (node (node (node (lf 1630343) (lf 1597519) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 1827023) (lf 17248936169)) (node (lf 46731190542357) (lf 3691405347) (lf 123709622509769) (lf 140204578693311)) (node (lf 120956816408716) (lf 34638576148527) (lf 140202699612375) (lf 3293515)) (node (lf 3615787041520735256611) (lf 8412670170696942895236) (lf 9076870068535266394278) (lf 117658213859356))) (node (node (node (lf 7379382255801213173892) (lf 14228774996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739076749) (lf 8265082710607389065360) (lf 67076786634802)) (node (lf 118207768879251) (lf 12148162724) (lf 8255168603) (lf 3252619)) (node (lf 10671579287) (lf 140200686117023) (lf 123710025113761) (lf 3244399)) (node (lf 99517413499043) (lf 468418346611163204) (lf 15638241481) (lf 126455380754476))) (node (node (node (lf 1433745) (lf 125359358771296) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 51132995624981) (lf 16577781943)) (node (lf 17593863929864) (lf 855784546461073558) (lf 6510321741) (lf 3227925)) (node (lf 53330676293661) (lf 35738289045536) (lf 13060772241828668530722) (lf 1105999)) (node (lf 1324087980348203042) (lf 745551) (lf 1941613) (lf 105565330604086))))) (node (node (node (node (node (lf 1106053) (lf 116560447045686) (lf 1106053) (lf 1106053)) (lf 15503515811) (lf 1925325) (lf 7315497005)) (node (lf 1187857) (lf 12819226795) (lf 50583239688212) (lf 1007707)) (node (lf 118757994471574) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 87045020344130017658339344) (lf 140750441922736) (lf 15504007331) (lf 15301927012))) (node (node (node (lf 4630683653) (lf 139650460008506) (lf 4630683653) (lf 4630683653)) (lf 127555161342088) (lf 15906480325) (lf 16040943847)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 122609976631495) (lf 2089087)) (node (lf 120409073901723) (lf 9224227823600260169882) (lf 69825364451415) (lf 3211583)) (node (lf 123708011454617) (lf 117111747322053) (lf 61029808365639) (lf 139648178307096))) (node (node (node (lf 1188989885118226436) (lf 15302418532) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1053937981860438178) (lf 53331750363153) (lf 1153052362330144944)) (node (lf 47830433718291) (lf 12550840499) (lf 119311307448473) (lf 9445881521099197104318)) (node (lf 4228128799) (lf 69823216672815) (lf 1843297) (lf 3227987)) (node (lf 11476983971) (lf 1468229558850879559) (lf 1908841) (lf 12081004588))) (node (node (node (lf 112710479126669) (lf 17046683727) (lf 112710479126669) (lf 112710479126669)) (lf 1062944631225090188) (lf 6107619411) (lf 2056419)) (node (lf 118208171532435) (lf 30239992635415) (lf 14967070875) (lf 3178761)) (node (lf 14966841503) (lf 140200551866527) (lf 8302034753247350751392) (lf 3187075)) (node (lf 15369347237) (lf 114912455614661) (lf 7449976939) (lf 1597620)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1053962173398220994) (lf 130307900350637)) (node (lf 5435957257) (lf 16040583343) (lf 120960776315090) (lf 8523833403)) (node (lf 1269787) (lf 549473243359494170) (lf 123709890928845) (lf 3178789)) (node (lf 123705863954589) (lf 140750441808032) (lf 59930162520101) (lf 94568200896536))) (node (node (node (lf 11074117765) (lf 13893107776) (lf 11074117765) (lf 11074117765)) (lf 32438613270563) (lf 8707854109071898083468) (lf 16040911023)) (node (lf 5570207763) (lf 11879686289) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 981886983952621714) (lf 35738356244511) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 8265006124671624773776) (lf 117111478853765) (lf 495453140528414758) (lf 102265050841116))) (node (node (node (lf 10268778629) (lf 116561655005256) (lf 10268778629) (lf 10268778629)) (lf 59926672416811) (lf 15101206733) (lf 1153051262549885104)) (node (lf 47832446984211) (lf 12282388643) (lf 977398781112287384) (lf 17249067201)) (node (lf 4228112407) (lf 106115691405487) (lf 53332622835744) (lf 3211615)) (node (lf 55528357404707) (lf 8486430125394151096454) (lf 7047258185) (lf 13087637548))) (node (node (node (lf 918828892453707908) (lf 125358553464916) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719399) (lf 14698586323) (lf 1859763)) (node (lf 7895918115861830975622) (lf 30239925518358) (lf 53332555817045) (lf 3162383)) (node (lf 53328528793625) (lf 9371810785588751483038) (lf 9445746396616225063072) (lf 11543830572)) (node (lf 99517413499013) (lf 128107668906181) (lf 8255299691) (lf 14228553812)))) (node (node (node (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603)) (lf 15637733541) (lf 7315529805) (lf 130307497500845)) (node (lf 9731940489) (lf 35737416605713) (lf 1761367) (lf 16846250171)) (node (lf 10404368998033204142098) (lf 138001528610971) (lf 1008927827197329612) (lf 3309863)) (node (lf 88521223381137) (lf 1859779) (lf 468429893160960036) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 126456722931776) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 909391) (lf 140203773452463)) (node (lf 945853788618670227) (lf 12953460881) (lf 123709622509781) (lf 141304358887615)) (node (lf 990879889489084556) (lf 69823350956087) (lf 140202833862871) (lf 3195211)) (node (lf 2886000675) (lf 125908377182341) (lf 127008828350631) (lf 10469629980))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 486415151055323148) (lf 123709085524113) (lf 811091)) (node (lf 10256777044239291965458) (lf 12148162724) (lf 6241869907) (lf 3187075)) (node (lf 10805829783) (lf 106115691372703) (lf 123710025212065) (lf 3195235)) (node (lf 11611185315) (lf 40136939708425) (lf 15638257865) (lf 117659287601196))) (node (node (node (lf 1216014783430770704) (lf 125358687682646) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4228243495) (lf 14698569875) (lf 17114783959)) (node (lf 18143619768341) (lf 100617327796375) (lf 6241869853) (lf 3293455)) (node (lf 53328528777241) (lf 35738356162593) (lf 6778806307) (lf 12886007872)) (node (lf 1368103) (lf 8560262142083443769480) (lf 16040943787) (lf 15436513382)))) (node (node (node (node (lf 2483101701) (lf 117660227125306) (lf 2483101701) (lf 2483101701)) (lf 96768164659336) (lf 14027432133) (lf 69826438324271)) (node (lf 14026940553) (lf 12953460911) (lf 47834259308566) (lf 999532)) (node (lf 120407060603027) (lf 1126004372998078634) (lf 69825498701915) (lf 3326251)) (node (lf 123705863938193) (lf 55530236715013) (lf 1044961022799544484) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 1958095) (lf 16040927441)) (node (lf 46730922074117) (lf 3691405331) (lf 123709622509721) (lf 140203773386943)) (node (lf 120957017759884) (lf 34638576148511) (lf 140202699579551) (lf 3342667)) (node (lf 11208532131) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 123155772080156))) (node (node (node (lf 9887797112474236461060) (lf 14362001487) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 792728653582860428) (lf 1728595) (lf 2056439)) (node (lf 100615985504407) (lf 1482916) (lf 14967087323) (lf 3260675)) (node (lf 12819095707) (lf 105015911309487) (lf 141302345474209) (lf 3285391)) (node (lf 125905692565667) (lf 360328107062231048) (lf 1908965) (lf 139649520484396))) (node (node (node (lf 1302663) (lf 126458870415456) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 51132995510293) (lf 16577650871)) (node (lf 88520954929289) (lf 1107989974220161190) (lf 6510321693) (lf 3277077)) (node (lf 35736342700049) (lf 4362469408) (lf 15504023779) (lf 1695879)) (node (lf 1324114368627269666) (lf 876623) (lf 7315742821) (lf 13087719478))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1232443c66505b1 0x14742a64889875a 0x196c176488b89e6 0x102c00c488d893a) (w 0x176410682268817 0x7640f48018911f 0x67c0c780849123 0x225618a82649127)) (q (w 0x9a244bc1e305ad 0x1d9c390489983c6 0x226e03b82990dde 0xaa4323489d8122) (w 0x2286344869e913f 0x1b8e00286e50dc5 0x1a7a451c29306f1 0x103428c48a58bfa))) (q (q (w 0x1b6c3b28738914f 0xdb2454c0050802 0x12d2455c07b00fa 0x1b7436d48ad88e6) (w 0x1da437846db800a 0x1b7600280770db2 0xdea0e2c1c50b15 0x27c32748af82fa)) (q (w 0x22c62ef82b50452 0x11dc33948b383d6 0x22d6032826888ef 0xb6a45bc45b0ad5) (w 0x22ee16288b983d6 0x92a45ec18306f5 0x22fe13482650382 0x230630981f10b39)))) (q (q (q (w 0xc3434f824f06f1 0x231615982209187 0xe2a463c2a90441 0x71c10848c9855a) (w 0x233627f854c9197 0x1be2467c5df10a9 0xb7a372c0770dca 0x23463e886f983c6)) (q (w 0x17f4469c4ed0d49 0x16bc32c82ee91ab 0x1bbc3b386e691af 0x3ea46cc077008e) (w 0x140c24148db807e 0x237e0d2808491bb 0x1a82470c2c705ad 0x11c424748e38a06))) (q (q (w 0x239e23684aa91cb 0x23a6289850b081d 0x1ab2475c46d095d 0x5d41bf48ed8a36) (w 0x57405a80ec91df 0x15fc2ea85bc91e3 0x23d60be854c91e7 0xb2c16c48f789f6)) (q (w 0x23ee23684b091f3 0x167a47ec33706f1 0x1242244c66d0912 0x58c07748ff8732) (w 0x1cda480c2ff0606 0x1dc20086f10ed2 0x24161a086b09207 0x1932483c1610255))))) (q (q (q (q (w 0x7ac11249098566 0x17743fa490b8bc2 0x243e1598646921b 0x1c1e383875f0e35) (w 0x1c6e40a87750031 0x224641d877b1121 0x212488c471016d 0x1232489c78110ba)) (q (w 0xeb42cd89158cda 0x15cc2e48596922f 0x246e22a83f69233 0x121a420c8410031) (w 0x131c084491d89f6 0x79c2f08222923f 0xaa415987cc9243 0xa940f1821e8f9b))) (q (q (w 0x249633b84ae9247 0x1242493c4610909 0x11bc24749298cda 0x24b616482d69257) (w 0x212497c1d905ad 0x8241134931853e 0xd5417e4933853e 0x24de0ac8084926b)) (q (w 0xb3c17e49398502 0x1994182493b840a 0x82449a8355127b 0x24fe1a88084926b) (w 0xfd24a0c2c505ad 0x250e00c83910726 0x251610282cf0605 0x167a4a3c2030445)))) (q (q (q (w 0x197c1904949875a 0x1a824a6c3011297 0x181434f494f8d12 0xc9a4a9c68312a3) (w 0x178c3f449558d2a 0x2566106822492af 0x256e33c836b0601 0x25760f182a90451)) (q (w 0xb5a4afc3370d5d 0x15fc2cd496183ba 0x25960ed822492c7 0x8a24b3c2870109) (w 0x9824b4c2a903ce 0x824042496b8476 0x25be1a6830092db 0x6fe11381bf0451))) (q (q (w 0x25c61ad835d0109 0xbf24b9c66d091d 0xc024bac20906be 0xa6c042497786c6) (w 0xc940ac896692f3 0x148435849678642 0x24fe1a7893e92f7 0xb3408d83611299)) (q (w 0x25f6236848e929b 0x12ba4bfc23b0649 0x19dc36249818cd2 0xd9c04249838a6e) (w 0x78c470498586ca 0x262633c8300930f 0x10024c5c35f063d 0x19fc180498d8e6e)))))) (q (q (q (q (q (w 0x26461d6859a931f 0x262a4c9c28b044d 0xd84190498b8472 0x262e4c580850236) (w 0xbb24cac6550d41 0xa0c11349978682 0xa843264999851a 0x1954358499b8c62)) (q (w 0xf8404783dc933b 0x2686230849c933f 0x268e0b084e70a85 0x26962f385ed0b25) (w 0xf324d3c6830d3d 0x16524d4c3d10bb6 0x1cd420049ab8ae6 0xa0c04246d78dae))) (q (q (w 0x116404242838142 0x24c615b8930935b 0x1b0a4d7c5e30c9d 0x8342de49b18cce) (w 0xebc1fa49b38c5a 0x16042cd49b580a2 0x2124dcc60b136f 0x76c2ce49bb8542)) (q (w 0x26fe0b4837a937b 0x270631385850b75 0x270e0f683b70b3d 0x15fc1d685d30b3d) (w 0x271e1d9848c938b 0x1ca24e4c1ed0449 0x1dc1a586f50ebe 0x2736158838c9397)))) (q (q (q (w 0x194434f49cf8346 0x175411049d18b2a 0xf2c2e985c093a7 0xc0a4eac57f0cf6) (w 0x64c46f49d781c6 0x109c01683b891bf 0x7b4112859d0b3e 0x17544de49d99386)) (q (w 0x19442ca49bd8afe 0x30c07c49db8d46 0x277e1d8859e93bb 0x278614281c70495) (w 0x16c24f1c06b04d1 0x1b8439d49e583ee 0x1cee3a586e18802 0x87a4f3c20505fd))) (q (q (w 0xacc32749e981fe 0x27b6071830093d7 0x16724f7c06b027d 0x17842ce49f18baa) (w 0x38c25849f38cce 0x27de2b9859293eb 0xdea4fcc4610901 0x1ce420049fb82ea)) (q (w 0x27f607483028e73 0x120a0f8c1f105b9 0x5f41bf49ff88c2 0x280e226864e9403) (w 0x1dc3a087670ddd 0x38c08447418892 0x281e0358266940b 0x16b2504c3290719))))) (q (q (q (q (w 0x1bc403b4a0b8ae6 0x28360bb85508de3 0xa76155829d0109 0xbb2155c3c30b61) (w 0x8144804a0f819a 0x28461ce89f69203 0xfd2509c6530905 0x197c17f4a1580b6)) (q (w 0xb6c3388490942f 0x286e33882dc9433 0x254250ec32b06f5 0xa2c49b4a1f8d12) (w 0xf8a49bc3030602 0x198c2464a21888e 0x28962f9864c9447 0x1a8239fc73f0801))) (q (q (w 0x28a63448a2789fe 0x150a515c2a5070d 0x28b625884b308e6 0x28be33a85870ce5) (w 0x28c633a862d0b75 0x127a374c7650dd1 0x16c1134a338186 0x28de13782ea946b)) (q (w 0x1ac2397c7650e5d 0x147424d4a398d06 0x164113451d88ce 0x4e251ec2b51477) (w 0x8ec0e54a3f823a 0x75c11d825e9483 0x29160f6859c9487 0x212523c5f7048d)))) (q (q (q (w 0xacc1c64a498eea 0x29362bf8a309497 0x2722527c6830d41 0x17742cd49c980a6) (w 0x294e206851694a3 0x120252ac461093d 0x29663508a578ca6 0x193252dc3530719)) (q (w 0x167252ec43f0872 0x29863058a5f8b02 0x101c4534a638bbe 0x1b2432f86c6914f) (w 0x1b2602a80a68d8f 0x1184532c3c3093d 0x29a6158838e94cf 0x29ae1b4836b0109))) (q (q (w 0x29b608282f9043d 0xfc2537c53b0d8d 0x212538c3910726 0x23b2539c35706aa) (w 0x137c2554a758c36 0x186c35744e189c2 0x103a53cc32914ef 0x1934327842b0be6)) (q (w 0x29f610482fe94f7 0xc0417f80df12d9 0x29fe2768a4e92db 0x1b12540c6530d39) (w 0x19dc29b84bd1302 0x2a0e02c80a69303 0x2a162eb862d0c99 0x205640a88e90f5d))))))) (q (q (q (q (q (q (w 0x8a21dfc391077d 0x29c453d48e983ca 0x29ee30a864a94e3 0xc72543c42b0a2d) (w 0x28c218ec3230cd6 0x127a191c62d1362 0x1d7c37a4a8985d2 0x12b433184b28deb)) (q (w 0x10f421c856c895b 0x1f403d83728967 0x184c0f385a286e7 0x1bbc3b3870a9517) (w 0x61e03b81870e17 0x1b0a385c70b00ed 0xc8433282d3148e 0x1b3c498811b063a))) (q (q (w 0x2a3634a83530546 0x240a547c6d3071d 0x193a548c5290a4e 0x2a3452d4a938bbe) (w 0x2a5e30985a2952b 0x2a6601c803b05f9 0x1086210842b0c95 0xc7a54dc6290d85)) (q (w 0x2a761668697047e 0x2a3a54fc05b0219 0x206c5244a8f8342 0x2141668a989493) (w 0x38c2564a999492 0x1e2c33c83069543 0x1b12551c0390076 0x3ac1804aa58cd6)))) (q (q (q (w 0x1d7c3864aa78cfe 0x11542b3470d8e46 0x1da43ad47238992 0x1cde20086230e6e) (w 0xc7a554c4f9129d 0x8ec18f4aab8d2e 0x25e61578978955b 0x14dc22a84bd0ac9)) (q (w 0x1d9c3ac8608955f 0xc02304c4010e6a 0x1a0c34e473581d2 0x2ac630a82648eb3) (w 0x72a559c6670b79 0x28449c4ab58b06 0x2ade1ce83dc9273 0x98255cc4f90d39))) (q (q (w 0x17f455c4abb847a 0x2afe025821e957b 0x207a36cc6d90009 0x82c1484ac1819a) (w 0x2b1633085a09587 0x2b1e33c86950d95 0x1da52dc6cf14b5 0xf2c50a46f58dea)) (q (w 0x1184066849c942b 0x19ec1e585ba9593 0x2b3629b85689597 0x2b3e41285cd102d) (w 0xe32568c5730b5d 0x212569c3590d9e 0xe44784ad588ae 0x268e21e89a291e3))))) (q (q (q (q (w 0xf3a523c289148d 0x10fc31c43cf8726 0xf361c983cc8c73 0x15021e8c39307a1) (w 0x10f42a24541887a 0x162e1cb858a8a8b 0xef20e2c3970389 0xe441dd43bd8722)) (q (w 0x11e61ca84788777 0x84221ec43d0a85 0xa1446542118076 0x3c601c80f08a87) (w 0x3ca076c03901d9 0xe407740f38072 0x10e621c845c81df 0xee202ec03700b9))) (q (q (w 0xb244b043b98722 0xa0e21f828288bb 0x14b221fc363158d 0x10d4295452d886a) (w 0x14be21a852e8a57 0x1122311c4370c45 0x10dc31244498862 0x232e02d890a8c4b)) (q (w 0x265a485c5df12d1 0xb344ba49618576 0x25d61c989a892d3 0x26d24cbc5c91355) (w 0x206c40a49a9898e 0x26ae2f18a3c902b 0x1cda4dac2ad14b5 0xab45464737886e)))) (q (q (q (w 0x262e166898a947b 0x29c24ecc00d13b1 0x26d454a4a5b94ba 0x1636f8004936b) (w 0x1da36fc6f300ed 0x1bdc03b46ef8dde 0x100639e840080ef 0x11aa379c74508d5)) (q (w 0x1d1c23546f78e92 0x15f63ab857c88d7 0x1bba39ec7670e99 0x1da437d46ef8ece) (w 0x1b663b486d88df7 0x1bca3a2c7691319 0x1da42be46f38ed2 0x1cce3b287328afb))) (q (q (w 0x1c0237ec7650df9 0x1d9438a47018eca 0x11ae3b2846a8e2b 0x1da002c75f0009) (w 0x1d4c20040778ea6 0x1bb639586ec8803 0x1c42384c72b0e11 0x1cac38c47118e56)) (q (w 0x1c7e395871e8e33 0x621cbc3970031 0x100c00c43918722 0xe561ca80188807) (w 0x621c9c3930031 0x20f400c44098812 0x1d1e41f80188e57 0x623a4c83b0031)))))) (q (q (q (q (q (w 0x212c00c474d8f9e 0x1d5e42380188ea7 0x623afc7b30031 0x210c00c47659092) (w 0x1da63f380188ecf 0x623d9c8290031 0x1e6400c47cf8ffe 0x6642280188f33)) (q (w 0x103a00ac015081d 0x5c207400d801a 0x103e3bc840e802f 0xf1a1e2c4330789) (w 0x10cc1e443c78866 0x1d1e3bf87468793 0xf321e7c43b079d 0x10ec1e843cd8876))) (q (q (w 0x150e01d854287a3 0x1caa1c9c03d0725 0x1dfc207472b8efa 0x10ee21d8974881f) (w 0x1d323a4c77b0e91 0x1e2c3a9474d8ede 0x1d5e3c387568ea7 0x1d923afc76d0ebd)) (q (w 0x1e0c3b347658f12 0x1db63c088408ecf 0x1eca3b4c7710ed1 0x1dcc3e7476f8eee) (w 0x1dae3b587988ef3 0x26d200cc7850031 0xe44249477b8d9e 0x1e0633882d30eff)))) (q (q (q (w 0x10223c3c0150ed9 0x19842e147898252 0xb5419245bf8b7e 0x170e34c84090f12) (w 0xc923c5c6710925 0x1a642e1879985a6 0x48c05b45c389c6 0x36616a847101b2)) (q (w 0xc823d9c6651295 0x124a3e7c6990f12 0x10223f3c42b084e 0x25523ffc2d505a6) (w 0x19ca414c2cd06c6 0x19ec1e7483b8b02 0x13aa41ec4ad095e 0x2aac00b483f8d32))) (q (q (w 0xa941c248418476 0x25a402a8084854b 0x36606d80d9020a 0x244421c6e50ea9) (w 0x1a840a484d50a56 0x1a0c51c837b06f2 0x116c366864e908b 0x116c366856e908f)) (q (w 0x1b7643086dc9093 0x16ea425c669091d 0xee2319c6750c66 0x252e2cf859d084e) (w 0x1b12382c705022d 0x5c3c349558a36 0x5c00a875e8f0f 0x5c00a871a92eb))))) (q (q (q (q (w 0x45c3838230931b 0x54006876e8e0f 0x343b449b5802e 0x120a52ec017002a) (w 0x1494481446588ca 0x344c64a718a3e 0x2a362b985b0931b 0x2a5636f8733078d)) (q (w 0x2aae223844314e1 0x25ea563c97b1011 0x543bc4ad78d1e 0x2b664028017001a) (w 0x2b6e0c181750f7d 0x25ea52ec7ed14b9 0x25d256ec68f0662 0x20bc4da4975801a))) (q (q (w 0xe241ab829c905f 0x343c349b5871e 0x29461d48a508f0f 0x120a56fc3450d61) (w 0x153a277c46309de 0xd5c4984ae18882 0x2b9619886b095c7 0x2b7a573c61b0b79)) (q (w 0x1ab256fc68f0a4a 0x1ac2574c437086a 0xdea575c1470292 0x1212576c16d065e) (w 0x153a241c4830832 0x19ca577c431086a 0xb62578c395072e 0x53c07c4af3858a)))) (q (q (q (w 0xd241a386f095eb 0x2be60c1837e95ef 0x15aa57dc0c30601 0x113c2b54afd88aa) (w 0x1e1e42e878695ff 0xc0242ec51b0d61 0x2c0633c82c506b2 0x10ba19fc33f05d9)) (q (w 0x5b41bd4b0380d6 0xe3c5718388960b 0x2c1e02180fc95c7 0x15a2584c4730ce5) (w 0x218c4814b0b897a 0x2c3e3e98902961b 0x152a588c2cb0ef1 0xc3a589c431086a))) (q (q (w 0xd644c44b158296 0x1cee39d85069313 0x2c5e43e86cd1109 0x120230fc61f0d5d) (w 0xd04189446388c6 0x2c6e1a086ae9633 0x16f258cc2bb1631 0x2c7633e8587041e)) (q (w 0x1b6a585c5371615 0x1b0258fc7390aee 0x16c2590c6290d22 0x32419f4b238cae) (w 0x15d42c9433f8576 0x2c9e1398736964b 0x238a0a1c143061d 0x50c1bd4b298d12)))))))) (q (q (q (q (q (q (q (w 0x15fc4604143865e 0x2cb643089029657 0x1912597c4f90d41 0x140c5274b3187ce) (w 0x2cd62f6865c9667 0x1a8259bc8f90e99 0x1c2439f4b3989ea 0xc3418785eb022e)) (q (w 0x1b1a058c30f0162 0xab41c741178946 0x2cee29086ac8e13 0x45e526862d022d) (w 0x2a6a59ec3370d61 0x1a5c36683630cf2 0x2cfe29b88e69537 0x2d061d689290b3d))) (q (q (w 0xabe157845314f5 0x29ee15e82bf0db1 0x2d0e16782d10721 0xc0a5a2c4410c91) (w 0x19543574b47858a 0x15bc29d8ad49693 0x1ccc39c4ad58ad2 0xb344b74b4b878a)) (q (w 0x26ee15a89ba92df 0xc825a6c1c7048d 0x2ab25a7c2d5023a 0xa145a64aad85a6) (w 0x2d360b8837a850b 0x1a243fd4b51866a 0x2d561db839096a7 0xb7a5abc4c70921)))) (q (q (q (w 0x19c42474b5983d6 0x30c28d883c96b7 0x2d7e2bf85c096bb 0x286416582c916a9) (w 0x76438d4b5585b6 0x5dc07c4b6183d2 0x2406164890096c7 0x16b25b2c19d14d1)) (q (w 0xf042504b678786 0x283c32d849c96d3 0xebc2484b6b819a 0x2dbe2b9882296db) (w 0x19ca5b8c68d0d59 0x195c2d64b738b0a 0x240a5bbc49b16eb 0x11b42464b798d1a))) (q (q (w 0x2df6230849a96f7 0x2a9a5bcc68b16f1 0x12c4516867102ce 0x26c42e24a2d895a) (w 0x26c633a862d0d9a 0x272a552caa50601 0x1a725bfc5210a46 0x7dc2d94b818ca2)) (q (w 0x2e160bb88cc9707 0x9a412f85f50495 0xb401982248497 0x2e2619d8902970f) (w 0x7dc2da4b8b8672 0x2e065c08592971b 0x2a960ab815b1549 0x164a5c7c4ed091d))))) (q (q (q (q (w 0x6144814b918ca2 0xde41bf8b510666 0x2e5627887389727 0x2e5e350869f083a) (w 0x13c45ccc6870d41 0x2e7633184909737 0x3ea5cfc4131205 0x3345334ba1819a)) (q (w 0x2e9632d849e9747 0x1c6a5d3c4f90a99 0x1a825d4c2c90596 0x13f43a24b8f971e) (w 0x1d3c2964bab89e2 0x2ebe1e184a0975b 0xa62560cac101f5 0x1a1434389030c0e))) (q (q (w 0x1bbc39086a10d4a 0x1a14300869e9763 0x1cfc5dac2991767 0x1c845d884f109fa) (w 0xccc19a86e50dde 0x2ec614982268e43 0xfca240ca810901 0x178c3264a8180b2)) (q (w 0x116c29d8084976f 0x153a5dcc64b0d8e 0x1b0a5ddc08f0116 0x18b433a86c102ce) (w 0x14dc36686c0977b 0x2e465c8869e977f 0x26b2526c5d11499 0x16724d6ca85177a)))) (q (q (q (w 0x2f062bf861303ce 0x257a5e1c4b911cd 0x634042495f8d06 0x278e15489e2978b) (w 0x2f1e31385850b79 0x2f2631385851595 0x2caa5e2c19d1789 0x16c1144b2b8ba2)) (q (w 0x83433e82fe9797 0x9cc13785ae979b 0x2f4638a86de979f 0x153404a81530dbd) (w 0x26ea5e9c2710aa2 0x89c086810902ae 0x55c0844bd5841a 0xd6c3614bd7821a))) (q (q (w 0x13dc5cc4bd98c6e 0x2f6633a8bd89733 0x38c33f84bb11f5 0x247e06d891e97b7) (w 0x29cc04280df0609 0x2c7a182c2b1053e 0x147c2a645758aea 0x195c2c944f389e6)) (q (w 0x17fc34f4b1f890a 0x12fc0764bdd8d0a 0x14dc33b84b50956 0x5c1ca83930ece) (w 0x24b25efc40f002a 0x19dc584492d83c2 0xa2c0e54b098d26 0x19443564be1850e)))))) (q (q (q (q (q (w 0x2f8e1e185210b5a 0x25d217ec93d05f9 0xe4c2e047b98f72 0x24f62bf81ed03b6) (w 0x289a4bac2d113f9 0x27411249fd8d06 0xb3c1c94be58442 0xb3c107830297cf)) (q (w 0x14cc34986c497d3 0x2fb6263849497d7 0x8a25f7c15d01dd 0x3941804bf180b2) (w 0xb2c3b74bf3810a 0xb445398bf297eb 0xd6c31886c297e7 0x2fe6220854a97ef))) (q (q (w 0xfd25fdc287048d 0x109c1df4bfd8796 0x24be164892e97ff 0x30060ec81e90ea5) (w 0x14c601c1ed0451 0xce431086ae980b 0x30260db81fc980f 0xc0a5f7c0b517dd)) (q (w 0xec41f94c0b841a 0x2c8c24f43b180a6 0x303623884929647 0x23a24f3c2cf13cd) (w 0x89a607c2a70096 0xb6a608c2210056 0xda417f4c13839a 0x13fc2a84c158412)))) (q (q (q (w 0xb2c16e4c1782ee 0xe401d83029833 0x123c21283ba9837 0x7a41ca4c1d8922) (w 0x11c450d8c1f83b2 0x308628584ea9437 0xe3c1c3835b1789 0x309634186ac9847)) (q (w 0xbfa613c1670969 0x126a614c30302c6 0x30ae290897b0ca6 0x2e5a616c44707c9) (w 0x15cc1554b9797ba 0xcc3c542ab8b96 0x30c608e813c985f 0x1542619c4470a9d))) (q (q (w 0x12d261ac447030a 0x88261bc47501d2 0x190610685bf0c82 0x2f12546c5cb1519) (w 0xe1c1c48c39853e 0xac402582289877 0x30fe33884aa987b 0xb34104835f05fd)) (q (w 0x2f9402e82249883 0x29cc55380849887 0x1f402e8932988b 0xf3601e83cc988f) (w 0xa7c623802b0441 0x12d2015c9330412 0x2d7a14fc67105ee 0x2d9453942f78baa))))) (q (q (q (q (w 0x17844db4b5f9876 0xb443b449b7875a 0x17844e44b65859e 0x148428f8b4a9393) (w 0x30ee33f8bee9697 0xbfa55fc1e5157d 0x2fc2623c34d059a 0x19f417b4c498562)) (q (w 0x19842ce4c4b841a 0x2dd65ba849e989b 0x10343e78bfb0649 0x4a416a80130012) (w 0xc940e082468253 0x543a947cf869e 0x14b25fdc869002e 0x5a3aac6e50eaa))) (q (q (w 0x2d8a627c5090a1e 0x8fc1924b63819a 0x3ce5eb80f298a3 0x165a629c1e905b5) (w 0x31562b985cb073a 0x21a6434800d17f5 0x4e4034811d0ea5 0x8bc1894bfb827e)) (q (w 0x77c55d422f8d12 0xc4e01e83ce83bf 0x10ea1e7c03d07a1 0xb1c5d443d1807a) (w 0x206e40d898c8877 0x2f22319c5850c65 0x19fc61b498d8bae 0x25d633f89749577)))) (q (q (q (w 0x27c25d4c61114a1 0x19fc4fa49f18afe 0x2efe33b8bbe93eb 0x2fda5e4c6791829) (w 0x17846024bf78d9e 0xec62f083b0980b 0xa7a508c5cb1421 0xa9c55f429f8cca)) (q (w 0x4a634c8128854f 0x1e020efc60f03bd 0x1a1c59c478185aa 0xc8e33a8322957f) (w 0x2a924f1c61513c5 0x175449e4aa586d6 0x8be160822e927b 0x24da4e4c9c913b1))) (q (q (w 0xb4c42049379836 0x27663db89029083 0x240208bc5d1022d 0x17445e049018026) (w 0x2f060078bf29673 0x29c25a5c4351695 0x12cc56a4a71886a 0x2a4621a8a908967)) (q (w 0x2aaa56ac43516fd 0x1b345dc4aab886a 0x2ee62ec8bd496ff 0x293a5e9caef17a5) (w 0x1a4c40d4bd589f2 0x4a25f9c6950d22 0x19e45524129801e 0x24060088900954b))))))) (q (q (q (q (q (q (w 0x237206cc00f01b1 0x131c49448dd817a 0x24a42cd4c15875a 0x315e090883e986f) (w 0x8fc30686270bf5 0x2b9e0fb8ae698b3 0x59460e800901d9 0x290262dc46d11ce)) (q (w 0x2906169858703ae 0x240a385c70b0311 0x269c350860309e2 0x1a9262ec68317ba) (w 0x35a62fc60309fa 0x2ae07d80fd0156 0x4fa06bc19b147d 0x7a416f4c6180c2))) (q (q (w 0x1b1c33b854098c7 0x4841904c6597ee 0x143456c4c678d32 0x1a5c3cc4c698a2a) (w 0x31ae52788108f33 0x31b6285851315b1 0x1a82637ca7f1021 0xbc0364c7189da)) (q (w 0x31ce0af82df026a 0xe3c1c482b712e1 0x1dcc4028c6f18eb 0x1a441ad8c6498ef) (w 0x7a43bc4c658c56 0x2f146328c6a98f3 0x1dcc4028c77031a 0x1444634850d09da)))) (q (q (q (w 0xd3c122831e98cb 0x1dc3b04c698d2e 0x31943678c6a98ef 0x9ec3564c6589da) (w 0xb245884c6b8d62 0x31ee03482689623 0x1b3c6118c3918e9 0x28f45a98b2e9847)) (q (w 0x145a51ec773100a 0x18c436384df0842 0x1086367838b178a 0x202c61ccb2f100d) (w 0x28f4210835316a6 0x20144058a7f1022 0x108663288070ee6 0x18a45374a3d951e))) (q (q (w 0xab415b8c7318de 0x6846368a3d1262 0x1f8421086d30a26 0xe12210c773100a) (w 0x29be0af8a3d8566 0x30e2547c4210272 0x1a5c122831f0f16 0x4e4206812f127e)) (q (w 0x108409f80310012 0x202c4028773010a 0x1b3c40886830da6 0x2cbc2498806848b) (w 0x91456c84e91873 0x1b4c408880b0d06 0x4fc01881390d9e 0x181c39c42458842))))) (q (q (q (q (w 0x2ecc4d382c30db6 0x1a3c401830f045e 0x1fec09784d31022 0xe2c1948971127e) (w 0x6c5478931048a 0x1dcc402806d0012 0x4e4087813f0f92 0x2ea4400406d8842)) (q (w 0x2ecc39b880d0786 0x126c59d8c6b12a6 0x2024527852109e2 0x19b422f880708da) (w 0x20444058c39165e 0x1a2420886cf0da6 0x46c4988384825f 0x4bc1c7422f927e))) (q (q (w 0x29bc3b988051262 0x1b4214822f0ff6 0x1dcc402813f0272 0x2c7a036c7c90842) (w 0x17ea097c5cf073a 0x20342fe858114ee 0x2b6434189530d3e 0x9161948a38845f)) (q (w 0xc5c11742c38a36 0xca41b98121062a 0x19c15b86a7070a 0x10843e48139027e) (w 0x1dcc611406d80da 0x1b60368811100a 0x4fc0348b1105b1 0x1b63f0842100da)))) (q (q (q (w 0x12d2117c92f18f1 0x108c32343178626 0x1a545fb43738c9a 0x13a616382d88847) (w 0x30bc5884a6f8fc2 0x2cbc40382df05b2 0x1b40d0880b0842 0x1dcc61188110d1e)) (q (w 0x29bc3fd87e1100a 0x10861db878a80db 0x2282402c66b17ed 0xd3c18e4a778bfa) (w 0x119605d8464869f 0x48434c87ff12fd 0x25fe2038a528fff 0x202a529c34105d5))) (q (q (w 0x9742fd4a8f958e 0x262c1b88be1051e 0x16243cc869702be 0x19400b893f130a) (w 0x2c3ff82d300d6 0x25ea12ec23b0022 0x145421743718d06 0x17f40e68594958f)) (q (w 0x290a2cac26504be 0x46c58fc01112f2 0x29061038a4097c3 0x1ffc035825d1081) (w 0x4ea12ec0110016 0x2f843cc442b8856 0x1ffc11d825d002e 0xc723ccc0110016)))))) (q (q (q (q (q (w 0x1ffe11d825d17c2 0x2c7c133811b0855 0x1ffc521893903ae 0x1e64008823b04ba) (w 0x99e4bc8ab084bb 0x10ae6148c410109 0x265a3ccc2bb14a5 0xa5c37847ff839a)) (q (w 0x2312420c745052a 0xde2462c5df03d6 0x17f44d34a438656 0x2ac614b890294a7) (w 0x16c258fc67f11cd 0x7a43a344998932 0x1fb447c82df125e 0x1fb60f28c7a8e8f))) (q (q (w 0x29625f0c1cd05bd 0x6143724bf7873a 0x30be3c582d89847 0x27b261cc0951205) (w 0x36c1814c658cfe 0x31be06184a098db 0xe52639c4d50d41 0x1a409f4c7988e2)) (q (w 0x31f629089a098f7 0xbf263fc1990709 0xc8261dc2ff1876 0x141435247cf8f9e) (w 0x320e1e1849a9903 0x27b2642c3d70b59 0xc0a4f6c67f059a 0x32260618c87859a)))) (q (q (q (w 0x153a645c33106f5 0x315a646c54d082a 0x2222647c50b08e6 0x1a5c62c4c918972) (w 0x29411345858b0a 0x27246214c59813e 0x310e2ea857f127a 0x794111802d0929)) (q (w 0x274e49e89d2805b 0x28ba649c3b50929 0x2ff2517c69505a6 0x1d125fec0530756) (w 0x1d1c4494c9589e2 0x2163a380849127 0x262a49fc747127d 0x1d1c4b3498b8e8e))) (q (q (w 0x237e3a388de92cf 0x24da498c7471261 0x1d1c4bc49378e8e 0x2a663a38a9892f3) (w 0x1dea4b6c74712d9 0x1d1c4b8477b8e8e 0x26163a3898492e3 0x24e2535c74714d5)) (q (w 0x1d1c53949398e8e 0x5e3a3801694e7 0x36214ec7470539 0x1d1c00a40d98e8e) (w 0x363a3800c802b 0x2b8a4dac7471369 0x1d1c4dd4ae38e8e 0x2f163a38bc49377))))) (q (q (q (q (w 0x2ee25bfc74716fd 0x1d1c5164bb98e8e 0x26b63a389ac945b 0x31125afc74716bd) (w 0x1d1c5e04c458e8e 0x2f7e3a38bde9783 0x313a182c7470609 0x1d1c63a4c4f8e8e)) (q (w 0x99e3a3826698eb 0x10aa12ec74704b9 0x11b4648442b8e8e 0x154426a852e8e8f) (w 0x11b462d84b09923 0x325e31685bc98b7 0xbf264ccbef0641 0x3ea64dc1f70652))) (q (q (w 0xec17e4c9d829e 0x224c2594c9f8072 0x328644985688967 0x12c2651c6310109) (w 0x19ca01ec039007a 0x5c3a44ca5859a 0x329634a8ca4994f 0x28c2654c3af0929)) (q (w 0x175c3224a318bae 0xb344bb4cab8c5a 0x32b63168bbe92ef 0x168a649c5151925) (w 0xe42657c3b30c2e 0x103c658c015002e 0x152a659c3b70766 0x5c3b344498892)))) (q (q (q (w 0x15b265ac00d002a 0x11cc2754cb7897a 0x541c988e69973 0x143c25b8c4f001a) (w 0x2f9e1688be6989f 0xbda65dc2090109 0xc1a65ec20d17ce 0xf7265fc363059a)) (q (w 0xfa42494cc18832 0x30445f34cc3891e 0x3316337820d0b82 0x2efa036c06d0f59) (w 0x18b42df4ab39566 0x14246274cc78bb2 0x17141e885bc989f 0x18b42ec8ab287a3))) (q (q (w 0x2ace2f38b268b8b 0x2722593c04f0211 0x24e408249c98baa 0x83417e8303198a) (w 0x65c0864cc9809e 0x124086405780ae 0x332e41d8cb28093 0x2592666c07d035d)) (q (w 0x29ac4b64965840a 0x29ac5534ccf9836 0x83c2e04aa7810a 0x1914052864699a3) (w 0x18de31b83d099a7 0x2f7a66ac9bb111d 0x14346594bdf801a 0x33660cb808499af))))))))) (q (q (q (q (q (q (q (q (w 0x43407080550109 0x543b54cdb820e 0x337e194837a99bb 0x1b02670c20b0109) (w 0x227a671c6930a7a 0x644042489f8bb2 0x7cc2d04ce58346 0x109428b41f3876e)) (q (w 0x339e34a8b4e8b43 0x33a6349853d0d95 0x1242182c20d0609 0x83417e4ceb876e) (w 0xbdc5f3830299db 0xf7217bc20d1992 0x33be1cc86490882 0x3376006801719b9))) (q (q (w 0x19bc10689c91979 0x1c2ec8cc89393 0x3342678c76f197b 0x7a460e4cd18b0e) (w 0x2c540584cf385b6 0x2dc4d18aba8163 0x24da4d1c47501d2 0x1ab258ac101032e)) (q (w 0x3352635cc6b0e6e 0xc0c081cc290206 0x19f42ec85c10cde 0x19f45f44cf5841a) (w 0x1f5c56e87ca97d3 0x2a562198a9499ef 0x2d3267cc52116f9 0x5ec6194b4d8676)))) (q (q (q (w 0x321c60d810282f7 0x30ce33e820d059a 0x186c17f866f07a1 0x19f44bd86ad0652) (w 0x1da21e8c521041a 0x38c4ba8be9197a 0x1fc265ec20d0cfa 0x1f8c65e8cfb95ba)) (q (w 0x33d265ec7f91866 0x32f43f94cf5879a 0x25d45f48cf0997b 0x33c6106867d01c6) (w 0x30cc409868f07a1 0x20d441c8cf11066 0x32244094839997a 0xf44329868f093a))) (q (q (w 0x20cc290820d0cfa 0x21dc56e88229867 0x2d1a644ccf712a6 0xb1460d820d0206) (w 0xc7a081c67d1072 0xdfa0e3c307038e 0xf0c3da4839852e 0x169c32e4cbd8f86)) (q (w 0x1c0c0694cf19676 0x33f632f898a99ef 0x21267fc54906f5 0x13c02a8395184e) (w 0x268c102828b020a 0x306c1808303162a 0x2b92145c0e30cfe 0x2b9641289a38d1e))))) (q (q (q (q (w 0xbf258ac9bf0209 0x293a613cc9f1976 0x62c66c4cbb89f6 0x2072680c10519b3) (w 0x12ec14582cd1346 0x1540cb81049a07 0x1dfe1ca877e9a0b 0x1f8a1f0c3c307c1)) (q (w 0xca44f64cfb99f6 0x5f4645837b103a 0x2e22683c4bb0f76 0x30ac28e817b191a) (w 0x5f45f1861d0c42 0x1eac3f883c30b9a 0x1cfa28ec7eb0fd2 0x1b9427986ad0c3a))) (q (q (w 0x323457787bd16f2 0x12d4338828a89e7 0x341c3f8428b8cfe 0x127440f4b898a42) (w 0x207a615c6530d1e 0x1ac41988817175e 0x1fc2572cae51856 0x13ca572cae50a42)) (q (w 0x5ec5a6837b0672 0x13ce42887bd02fa 0xdfc2a78c8d1871 0x301c0be833b0c3a) (w 0x10cc65e86b10d5a 0x1274250865308ce 0x340a279c7f709e6 0xa2e683828b0a36)))) (q (q (q (w 0x2536682894d184d 0x27f43e14c2b848a 0x147667d8c2b0a3a 0xdec40f83291299) (w 0x2e2452785491916 0xc4c145851d0a42 0x1912145cbd50206 0x240c2f1818515c2)) (q (w 0x269c30d861d0bfa 0x13c46128c07169a 0x14843418a4f09fa 0x131c435887110b6) (w 0x2ebc3f8494d8982 0x2ed2570c7f70fd2 0x10d403b8a710e4a 0x33f43eb47258a4a))) (q (q (w 0x1c94043829712da 0xdfc1bd8c070652 0x27f420e85490f7a 0x21e4341869f149e) (w 0x2b941668ae10a42 0xa2c061803901c6 0x2f5408186d5129a 0xa2e0278d008207)) (q (w 0x195c3588c9b0b61 0x1f92392c49b0ca6 0x1db2081caf30206 0x1dba43cc1d903d2) (w 0x7f24a6c1d903d2 0x30125c4c6d90e26 0xa543854baf9376 0x2ed61bd83790122)))))) (q (q (q (q (q (w 0x1fca615c9bb043d 0x7a400c41038206 0x2bcc0814c9b83b2 0x32f664d82da8207) (w 0xdba67ec209043d 0x87a666c159199a 0x1892680c1d712f2 0x2bcc3fc4d038eb6)) (q (w 0x27d2081c1031a0f 0x153a4fac67117ce 0x6141bf8d09812a 0x30945a6861d1206) (w 0x293c27e84f1180e 0x24da685c6830a42 0x38c08481070136 0x1445f34d0d8cfe))) (q (q (w 0xeb42ee83f080a3 0x424028831297cf 0x19fc0718a2d1a1a 0x343e5ea887080a3) (w 0x3432688c14f0939 0x38c5164d13858a 0x345622c83f6945b 0x17341e18c6f0e49)) (q (w 0x422637c5210e4b 0x321c1b74d1781b6 0xec03f8081193e 0x2f5c5d7407f8072) (w 0x345c2f089651286 0x333417e408180b6 0x6fc4a14baf990e 0x321e2f18d149287)))) (q (q (q (w 0x268425083c3109d 0x29141dc859a999b 0xeb42f083f4948b 0x26a44a143f580b6) (w 0x250e02d85e31376 0x25d44a28b270725 0x83433e80e3145a 0x30c5d78106945b)) (q (w 0x8341e88653093a 0x1484081867d145a 0x175449e8958975f 0xf4249ec20d0cfa) (w 0xf46290849d0ca6 0x65c0c58245184d 0x1c94415805b0216 0x28b461942458a42))) (q (q (w 0x30ce081805092b3 0x213a68acbd510d5 0x10cc6854d1797aa 0x4240618d0b8942) (w 0x343c3928d1700b6 0x124268bcd150a42 0x13c49b86711686 0x346608481071a0a)) (q (w 0xa6c10f81e50ed1 0x2b940408c891a02 0x65c04282091882 0x37c06d80c3021a) (w 0x310457240819a32 0x20402a805b010a 0x345c68c80c301be 0x206619810300fe))))) (q (q (q (q (w 0x2b82572c1030211 0x343a644cd150a42 0x2b9406185211a16 0x41a572cc331a2a) (w 0x30c4b480850316 0x15402d8cfb1912 0x30cc0818ae5006e 0x2b9653f848e8317)) (q (w 0x40c04086630316 0x62e4fe87bc8103 0x153c64680870e81 0x10cc0868169035e) (w 0x37c27984a107a6 0xce419d81090186 0x6be0c585211472 0x16c28e80c315c1))) (q (q (w 0x2040c58521035e 0x1db2040c1031866 0xc0c59382d117aa 0x62e106867d17d2) (w 0x34540c580c307a1 0x30c1e887f08317 0x62e0c5867d1a32 0x28b40c58baf0fe1)) (q (w 0x40c040867d00fe 0x2f544a188308103 0x1c9406d80df1056 0xf3c4198521048a) (w 0x20dc3bb810300a2 0x1444fe87b080a3 0x1fcc081808112b2 0xe44248405195e6)))) (q (q (q (w 0x314c01c81d9183e 0x3072040c10905b6 0xb6c0ec81eb18f2 0x40e02d804f006e) (w 0x2212028c0511a0d 0x2eac378418b98aa 0x12420d7cbb30d42 0x1fea122cc1d0066)) (q (w 0x1de21e8c3370662 0x19a405b44f383ea 0x16ba28ec11d169e 0x1682354c65d0d52) (w 0x4fc09a803509c6 0x146c59e44e380d2 0x10ec1c9868f096a 0xb2c33886651622))) (q (q (w 0x7dc2df45a18592 0x24468447418c36 0x27e420e85988eef 0x7bc3b647b18742) (w 0x250e01883ba906f 0x13ca4acccb30925 0x5c461141e183c2 0x28b63328c3e89e7)) (q (w 0x25aa570c1ef05b9 0x2d24175496b83ba 0x525d5c26f04e6 0x2ebe16a811d18a2) (w 0x4aa23bc2d508ed 0x33fc59e4c2382be 0x30ce3418337149e 0x1cdc3b184450dc9))))))) (q (q (q (q (q (q (w 0x148459e44458c46 0xc9261fc7f10d06 0x1ac2611c31f1846 0x170c28b4b5d96ba) (w 0x4d409c806b04b6 0x35638080d484b7 0x1aca28bc1e71899 0x16822e1c437086a)) (q (w 0x168616c82df03d2 0x24bc47c8c630edd 0x154263cc7e518a3 0x17245054c89812a) (w 0x15c5eb80849417 0x201c619883080af 0x33ca67dc05117aa 0x11c4679c2db03d6))) (q (q (w 0x1f82040c1030102 0x30fe25d8103987e 0x14461f846d15c9 0x40e028810319f6) (w 0x7a4332803d0721 0xb7c16c88f9125e 0x2b9625d846d0922 0x1a0c27483d1151d)) (q (w 0x1440818ae51866 0x31443f2810399f6 0x30c2d041038206 0x168643a880b12c2) (w 0x24bc47c8c530031 0x943d84a8f858e 0x1d1436c857d0906 0x7fc2df87130b8e)))) (q (q (q (w 0x16a40dd85ed10fe 0x186c13c83cd0cba 0x118406781f70a4e 0x258459e86af092e) (w 0xcdc43085a10f32 0x2a3c41082bb0d1e 0x7dc5d840cf9016 0x178c02d879906f2)) (q (w 0x1fcc5478821019e 0x20d4028880b066e 0x1c2a067c10310da 0x19bc16d448395d6) (w 0x10742f38b2c8afb 0xdec4d3809104e6 0x149c19b8a4f11fa 0xcdc51c86af0a52))) (q (q (w 0x2b9443a86831016 0x40c41a80cf0fe6 0x300416f405180a2 0x40e3fc80cf91f2) (w 0x2d445d98ab11725 0x1a6434b89588b43 0x14408145a98cd2 0x2d444208b9280a3)) (q (w 0x1a3428f86b08f63 0x7dc01f8222906b 0x114e22986489083 0x2ac24accbbb01f5) (w 0x9dc2d74a8f9766 0x29c43a184489563 0x226c1bf44498dca 0x29c616288968e87))))) (q (q (q (q (w 0xf7c1f285cd0791 0xf7e6148c2a8793 0x1a72572c289117d 0x3a42574bb18bfe) (w 0x184c3274c0188ea 0x30ce01883b89857 0x2b9e3cc8ae70d5d 0x208261fc17f0de1)) (q (w 0x1f62628c331130e 0x33ee5ea87f3130e 0xdec04882731135 0x33ec4108aed06f2) (w 0x314443086830d5e 0x1fcc3ec80510f46 0x31465ea86a706ea 0x1fcc19b8af31015))) (q (q (w 0x5b45474cfb97aa 0x13d41bc837b052a 0x1e8c4308a4f0a02 0x2f54353837500a2) (w 0xdea3d1ccfb18a2 0x7a43a64c5195b6 0x1d7a67dc1e303b2 0x1aac2d94cff83d2)) (q (w 0x341e39285cd0786 0x2462684c4611905 0x342e43b839d17c2 0x234248dc5e31235) (w 0x246a468c85512a6 0x3432687c4c900b6 0x1f7268ac2c5097e 0x345e44189530df2)))) (q (q (q (w 0x345442b83cf1a1d 0x1540864d0f8f46 0x346e070810a9a33 0x33ea68ec3cf1235) (w 0x38c1e74d1f91f2 0x132402d891b0212 0x33d625f8cf49a43 0x178c4dd8bf10109)) (q (w 0x39408c80b697e3 0x2fc4104822081cb 0x4fa08cc5e31376 0x1a5c00a4d238a26) (w 0x142c2898baf975e 0x349e34c8bae9a4b 0x4e4034811d0ed1 0x4ea694c25d027e))) (q (q (w 0x34ae18e82391126 0x1c2a696c1b703fd 0x1ac5d7470b8292 0x7bc4704baf9862) (w 0x540068ca69a5f 0x30fe0b68c3e994f 0x29724ebc67f13ad 0x27ba698cd290a26)) (q (w 0x1be43c74d338a26 0x347c4a04d358f22 0x319c54e8d309a6f 0x34dc3d587c70336) (w 0x208a698c2cd1a6a 0x1a46914d3996b2 0x5fc5c54d3b95b2 0x27b43eb4d3d86fe)))))) (q (q (q (q (q (w 0x2a3c44e4d3f8f1e 0xde41bd852904e6 0x14043418a390d5e 0x211244eca4f09ea) (w 0x151c44e837904e6 0x211634186af0f46 0x227601c80eb0109 0x2ab463dcc7b0ef1)) (q (w 0x15410f4d41969e 0x2c461628b109a87 0x33424a1c4291285 0x19e44bb4cd18cfa) (w 0x32fe33c8cbe92ef 0x33a2671c67719c5 0x19fc6004ce98cee 0x329633c8ca49803))) (q (q (w 0x321a4e4c6651391 0x131c5b64c8780b2 0x39616880e496db 0x2ff263ac6cf18e9) (w 0x130450a4bfd8bb6 0x171633b85c4942b 0xc12662c6651989 0xb5428e43058cfa)) (q (w 0x34060088d008a3b 0x1902145c0070515 0x9745fd46418bb2 0x10ae60d842a97f7) (w 0x332217bc5d505ed 0xb3c0e345d5800e 0x33262648cf4838f 0x11121efcc1b07bd)))) (q (q (q (w 0x2c4c2244445886e 0x28562ed8a148893 0x10aa667c679199d 0x19f417b442b859a) (w 0x175633e85d485ef 0x1c2a547c295151d 0x1c2e1bd83790122 0x5340a5899d05d9)) (q (w 0x351667d82de99eb 0x2bc26a3c2d90596 0xc4a6a4c00d002e 0x2d245074d4b897a) (w 0x302e33e8c0a9693 0x353633e820d060d 0xcc44718d310f29 0x1a7c42286050652))) (q (q (w 0x1e94341879d0f46 0x2dbc2d64d319176 0xf0c38586ab0662 0x301c4688d0b1a12) (w 0x23463d1854715d2 0x23442e685c910a9 0x238c2d28d151a42 0x13a445c87a30d06)) (q (w 0x345a468cd31058a 0x10aa5b7c2c51172 0x33241068bb900aa 0x1a9c33e807f0cfa) (w 0x13c60e407f86ea 0x319c66e442b80b6 0x30225dcc2cd153a 0x302618682ab180e))))) (q (q (q (q (w 0x1232664c2cf0ed1 0x19a434b86991966 0x342e35585ac99bb 0xbf2002c00519ed) (w 0x342406186ab171a 0x2e3619483c314aa 0x16c4f68bcd1a39 0xcc1c84cf78992)) (q (w 0x34762f08b409a2f 0x250c1dd842704c5 0x2d243a082f08777 0x18545814741819a) (w 0x119c24d4b03889e 0x119c24e4d2189aa 0x2e965d28a0e9a63 0x2d763478b5d12c1))) (q (q (w 0x1d3a5d2c0cd1749 0x19ca295c52b0de6 0x18442cd46f38d32 0x35460fb82f09a9f) (w 0x1cfa41dc6971075 0x1cea6a9c6070c02 0x269c5278bb3083a 0x355e18d813c9aab)) (q (w 0x354a6acc2cd1171 0x13545594d5b89e2 0x2ace4d38a4f083a 0x13aa6aec6110b45) (w 0x283a6afc4b511e2 0x17d41924d618576 0x359602183e29ac7 0x359e19d83391135)))) (q (q (q (w 0xbb25b5c52116d5 0x14043044d69932a 0x17840f58b409ad7 0x35be1628c649adb) (w 0x23e44a081dd106d 0x254c69b41dd8faa 0x35c12e8c7a906f 0x2ccc06bc7ad0336)) (q (w 0x1e4c40383d10f92 0x20de19b8953106e 0x17242e78bcd10ad 0x355c5034857859a) (w 0xef400380331316 0x2e2c0358b03010e 0x17f430185ff1772 0x2ccc34f8abf0f1a))) (q (q (w 0x1e743ca878f0d06 0xef64a983310652 0x1f1c3d5819b1a51 0xef43f1868311c6) (w 0xef641b89530662 0x15cc1e18d0b0e49 0x27b45e6886b10e2 0x20744278857059a)) (q (w 0xcc419483bd0f3e 0xef641b83370fc2 0x1e94468807f1105 0x21bc41187f5101a) (w 0xef619b8331077a 0x1dac007811d1a55 0x9740358b030756 0x1e3c599878d1772)))))))) (q (q (q (q (q (q (q (w 0xcc43ca832912a6 0x3e3cf83370f26 0xb144688bcd1a1d 0x16c4ae43ab8652) (w 0x1f2447180d68f1f 0xcdc1d583d112a6 0x77206bc68307a6 0x35c403869f0c0a)) (q (w 0x1a0c1de800f066e 0x7761668cf681af 0xeae19887e30652 0x1a5c34c89ef15b1) (w 0x2ccc3d6819b1a82 0xeac1e889530f92 0x201a1d5c3370652 0xca41d5881d03ba))) (q (q (w 0xef400783370662 0x774411400f81ae 0xef400787a5101a 0x3e19b83310652) (w 0xdd402887a30f3d 0x29fc00740d78d4e 0x1fc5b7400f81ae 0x2f345b7407f91a2)) (q (w 0xeae19482c511a2 0x6221dec00f1089 0x24457582990e1a 0x1abc1bc837b04e6) (w 0x151c34189530313 0xa66599800f01ae 0xa6614c88630779 0xef6508825318a9)))) (q (q (q (w 0x118a386c4ed18ad 0x2eac44d446389ea 0xde41bd817902d6 0x254c43745c38b86) (w 0xaac16081fc906f 0x227a160cc071812 0x261c40e46418c82 0xf3432088710582)) (q (w 0x21ac0f18807109e 0x1cfc38c86af0c36 0x17f430185ff09ee 0x1a0c42d869f149e) (w 0x19062f1878e8583 0x170c4038d150581 0x20dc3f787d50c82 0x1e7c00780d710de))) (q (q (w 0xa6441b42c18532 0x3c06b85470312 0x3572007c6830582 0x35643c842998752) (w 0xcc419b87950f26 0xb063ce8845001e 0x341c38c81bb03f9 0x1fa43fb8d53171a)) (q (w 0x13d44d3807f0fe2 0x2f3419c8337149e 0x2ba416689ed03ba 0x35c53783290d06) (w 0x1f8a03fc3370582 0xcc403f87fb0756 0x17a45c6407f866e 0xeae3e887dd0c12))))) (q (q (q (q (w 0x242c626805512d9 0x170e64f85df03ce 0x17f42e183ab1a7d 0x293c27a8501134e) (w 0xb341948bcd0b1a 0x4aa0eec32903ba 0x229c19387230a72 0x4c169825d081a)) (q (w 0x84431c83cf0a86 0x248414685b911be 0x16c4f986491236 0x184c2ef84c908aa) (w 0xee2095c2a903ce 0x1eb44f1826900d2 0xaa454b812b1666 0x1dcc3e4861303ce))) (q (q (w 0x177c3538ae903ba 0x1fc3418329001e 0x4ae06b82c1066e 0x170c54b804f1685) (w 0x184c0f38c9f1216 0x1fc09587fb0f96 0xb041948331066e 0x120a03fc00f0bbe)) (q (w 0xde41bd8297052a 0x35c2a386831666 0x4ae03f868315d2 0x151c3418b330311) (w 0x1fe095807f01ae 0x349a06bc4291865 0x30c40cf896700d6 0xb5408e8d251a52)))) (q (q (q (w 0xcc095c7690ee2 0x29742898b0313c6 0x1f841668a9d18ce 0x9743578329066e) (w 0x776046889a8313 0x72a146c6971ac5 0x2346b343ab8406 0x2ba2241c37f01fa)) (q (w 0x14746a245c38d06 0x3ec06186f90f52 0xca41bf889b011a 0x2ccc2e183390676) (w 0x35645ee87da8a3b 0x14044c387c9161e 0x14740bf8a4f09ea 0x147619c833b066e))) (q (q (w 0x240a391ca8f06fd 0x1f76391878f82fe 0x293c5d984f50a02 0x14742e183390676) (w 0x9743f6812a8a3b 0xdfc14987ab0f8e 0x269c2fe851d0f46 0x1f1c0c487aa8257)) (q (w 0x4ac0bf89030bce 0xce419d85c30f46 0x140427a86830a3a 0x1c8a095c9a7149e) (w 0x293c28084f50b86 0x14040958bb30f1e 0xcec2e18a4f09ea 0x240a095cb330672)))))) (q (q (q (q (q (w 0x13d428082730bce 0x1a0c52789a70d5e 0x5b41bc80910b86 0x4ae095818986f6) (w 0x6d45e689191049 0x15d439f865d0dc6 0x11f40f8882317ba 0x170c05d80bf08fe)) (q (w 0x140427a86830652 0xcc41e882c5149e 0x2f7469c41b58256 0x6d4241817f1206) (w 0xce419d85c30f96 0xcc4527850109ea 0x2a3c69e41b58256 0x1f8a139c33b1766))) (q (q (w 0x13d42808273036a 0x4ac2e18331149e 0x15d432e412b8312 0x2efa0c4c6090d36) (w 0x1f7c3ec87d7148e 0x1f0c65687bc836b 0x88a139c7c50f7e 0x46c04280370076)) (q (w 0x171c0da823904e6 0x16d40e681d50b26 0x1944190831f037a 0xf140c4869f0d02) (w 0x21c23f847d0792 0x6c438887450e62 0x6f201bc73f0dc6 0x1a9432886090b22)))) (q (q (q (w 0x2e9c01b8a590d42 0xba406682bd0a5e 0x1b8c1a586250466 0x1c9c3a7875b0e3e) (w 0xc2419487450e7e 0x1f2201bc0bf0176 0xb9437c87db1ab2 0x1a842f4847d0cba)) (q (w 0xee5ee86850d3e 0xec1638501006d 0x1a9420d80368313 0xec163818914b2) (w 0x23404a80fb157e 0x1d0c095837f0526 0xee3668982806f 0x1f643eb81898d2a))) (q (q (w 0x7564c381b58fbe 0x8ce28083a114b1 0x2c5c43e86951305 0x6d40f88877110a) (w 0x2e9c0ea4273858e 0x53c0a9812b1342 0x1b8201bc329006e 0x1a9452c86850836)) (q (w 0x22a20eacabf0d42 0x6f655f8995037a 0xdc1bf81dd01f9 0x1a9201bc03715ea) (w 0x8cc48141dd8c06 0xdfa1d0cabf17ba 0xde01b83c984e2 0xd2e1a581d50e51))))) (q (q (q (q (w 0x11f6471865311b9 0x14045474037806e 0x1a9420d8a8e88ff 0x11fe55f847f14b2) (w 0x304c12c4483866a 0x17c163831f0456 0x96634d86d70dd6 0x2efc36186791011)) (q (w 0x356443e44f58d9a 0x181427a880b0a3b 0x16466ac888489eb 0x1a7c30284f51022) (w 0x1b6c0d88a4704b2 0x934163831f0e72 0x2afc05d80bf1766 0x2ee07c850109f2))) (q (q (w 0x204405fc6050b21 0x6c634086950d3e 0x53c0a989a10175 0x6c418483291396) (w 0x18941ed8c848177 0x1d8439783a50402 0x1ce400e81bd0e2e 0x3ec07c84650802)) (q (w 0x93c4e58a59029e 0x1944303860504a6 0x2ecc05d86a10d4a 0xa5c2418309157e) (w 0xf241bf80370256 0x2ee0dd82ee806f 0x1d3a0ddc6070d49 0xcd4564852d0e8a)))) (q (q (q (w 0x11f401b41bd8256 0x8062fb8284806f 0x17a129ca470d85 0x8e12b82550046) (w 0x11e452381c90ce5 0x319c5a786c3063e 0x34cc434405f8d2a 0x1f7c3e2823f18ce)) (q (w 0x144c5fd42559102 0x22043ef87c510d2 0x96634a86970d32 0x240c1e4c5010375) (w 0x5b41998abf1766 0x31821edc03702fe 0x1196123801912fe 0x1bb401186050a39))) (q (q (w 0x2afc5d983c90e7e 0xc7c115803b1016 0x4fa23cc2c70652 0x1b0c030c0610aaa) (w 0x1d9c0428483887e 0x272c0e3826b148e 0x21d45f78aa30cf2 0x2d3c08d84791012)) (q (w 0xc84126830901ea 0x11e61638329063e 0x13d656d803b0f79 0x5d40b4812b08f2) (w 0xddc0c1817f02da 0x11e619483db006e 0x1cfc37680bf0045 0x2afc5d983c9017f))))))) (q (q (q (q (q (q (w 0xc7c11584791022 0x5d416383290256 0xf6c01b837702fe 0xe64562805e8457) (w 0x203424286cd03c2 0x26842fe860501ee 0x1d3c376852d0046 0xb1c23d87450e7e)) (q (w 0x2afc2308497049a 0x102a011c3c91766 0x91c21f86c300c2 0x19e40e38085148e) (w 0x9340b480231546 0x3d424b8bef063e 0xb1c190811b169e 0x19e40e384648047))) (q (q (w 0x8c3c2880b010a 0x5a423d8b4f0236 0xc845f7831f049a 0x8e07a8497058e) (w 0x19e40e38a9b048d 0x4ac0118adb0f5a 0x60c0bf816d02ea 0xc845f7831f049a)) (q (w 0x8e07a8497058e 0x4ac01180bf1021 0x2ecc55f817f02ea 0x272c13582750792) (w 0x2afc5d983c9037a 0xc24194812b0456 0xddc0c1817f02da 0x2ecc3a24023806e)))) (q (q (q (w 0x6c419986f1157e 0x1a5c34c88690822 0x5b409580230d2a 0x2f7a011c03702fe) (w 0xe8413940619a66 0x4ac0c1817f02da 0x2fc3aa8ac8817f 0xca40958333157e)) (q (w 0xdc0c1817f02da 0x18440540bf8046 0xec6918cb480c3 0x184551898b00ca) (w 0xc8408d831f047e 0x6c612c82c718ce 0x2a1c271809d1169 0x6c400c813f03de))) (q (q (w 0x184551898b00ca 0x46c0da8aad047e 0xc7c1908c67169e 0x11ec27a82c704b2) (w 0x5d40c1812b04b2 0x120c3a6406182d2 0x32fc0e380850402 0x1f643e48aa30cf2)) (q (w 0xc8408d8b4f063e 0x34ec3bc409d858e 0x2ab411f89771016 0xc7c6338b4f013a) (w 0x1eb204ec2c704b2 0x125c5f7809d12ee 0x2fc4e5826b00c2 0x5fc0b6830901ea))))) (q (q (q (q (w 0x60c01182590642 0x4ac01b816902ea 0xc7c12a82c70652 0x5d40c1802304b2) (w 0xca4095803702d2 0x1a1c32e4023858e 0x1b6c53d852d0176 0x1bd436f86f10ea2)) (q (w 0x1d4c0f18c18806f 0x241a030c25d15c2 0x62442f409d89ce 0x219c219843516fa) (w 0x60c57740bb8256 0x2ec0c4c861017f 0x2a0a011c0230652 0x185445f41b19376))) (q (q (w 0x25e40428ad900ca 0x6f63b986310c52 0x29220e3c3290075 0x205c57e818f033e) (w 0x18a441288151746 0x1b1436386750c62 0x1ebc564851b0d9a 0xca43fd881f08fa)) (q (w 0x1f720e3c1c70046 0x14ec0de41e19766 0x1b3436286c317d6 0x6f43328896837b) (w 0x1eb428081e10f92 0x2ca455f86a11006 0x1a24196832f0656 0x6f60118329038e)))) (q (q (q (w 0x296404a8685173d 0x154457c8abf0d42 0xcd40e3c18309f2 0x20643fd88210666) (w 0x202a115c1bd0046 0x8ac12ac32b1552 0x14ec65141bd837a 0x8ae36686c50d86)) (q (w 0x2a8c17089cb010e 0x19e416283290256 0x9660118819037a 0x54c4d0803b103d) (w 0x9ce0118329029e 0x19c0b481b1102d 0x206c1bf87af0786 0x18a44778b7d104a))) (q (q (w 0x116c40f851b0c5a 0x1b143618beb00f6 0x2a8c366822b1306 0x9c433c82c50256) (w 0xca4011827304b2 0x4ac1a54259837a 0x54c5d3427389f2 0x60c57c827104e6)) (q (w 0x96413ac82104e7 0x6f417080231032 0x21242f184ce84b3 0x1f041d487b48697) (w 0x1ee41d08d09085e 0x67c04c87bd0f86 0x193c043847b0696 0xd2e22d86cd0526)))))) (q (q (q (q (q (w 0x10cc1edcb7d10bd 0x19e03381b0887f 0x2682232c07b196a 0x2a8c232847995f6) (w 0x5a422d82c50256 0x119423c87bc88cb 0xdfc0b48849099e 0x13b42fe843f0696)) (q (w 0x18a459486a10d3e 0x1b0c5f5851b0c5a 0x1b3411589830d8a 0x4ac551847b01ea) (w 0xd2e3448679058a 0x21840f086f90fb1 0x2afc35084f90a02 0xcbc1a5843f8d12))) (q (q (w 0xca40de8259065a 0x4ac37c87de837b 0x2afc350850103c2 0x4ac413868910ce) (w 0x966413832d065e 0x6f6011812b037a 0x197c3348981062d 0x144c45b43178a6e)) (q (w 0x18c4449434b9126 0x144c232c6c70ad6 0xe418b4483889e 0x14dc36384830c5a) (w 0x1dd424140398d9a 0xe440f8ac90a36 0x1fec5f988e30f5e 0x1eb2242c6cd0d02)))) (q (q (q (w 0x1a4c56c803908fa 0x25e432544e38d22 0x17f429d86b90f92 0x2afc34f848303c2) (w 0x10442278b290f5a 0xcac56c88030ee6 0x1b34242832d065e 0x1a4c34080230652)) (q (w 0x1eba242c1bd0d22 0x13d65f9803908fa 0x19ac01c8cff05b5 0x1ee463884648a3b) (w 0x1a0432f89e70a3a 0x116c07486910d26 0x18c43168317113a 0x11f436685370d8e))) (q (q (w 0xc5e335812b1546 0x14ec35c89bb16fd 0x133c2f188468a3b 0x159455281ab0506) (w 0x1b3436384650ad6 0x1ee42678ca088cb 0x1474232844f08aa 0x1a8434f84ed0bfa)) (q (w 0xdd407a8bc908fa 0x1a44349868108f6 0x1b34335812b1546 0x12140de8329062e) (w 0x1a045978820862f 0x6f60de802304aa 0xb84011881904e9 0x10fa0dec317037a))))) (q (q (q (q (w 0xc5c0de832d065e 0x8e095802304b2 0x6f63f583a10fe9 0x297212ac85f1205) (w 0x198c31481d50e1a 0x1b1436387510906 0x11f428d852d0f56 0x260c3f880cd1342)) (q (w 0x1fac3f186950d9a 0xcac19a8abf0ee2 0x151c01183290256 0x1fca0eac0230fc2) (w 0xccc19a87eb038e 0x71e01181d50fc2 0x1f1c30985dd108d 0xa4c1388a8f037a))) (q (q (w 0x75655f80870fd6 0x23bc0b480670f55 0x10443f481d506fe 0x1fdc52e814f0786) (w 0x18b43148b7d1342 0x1ec22d87f10a36 0x2fac4c186c50d86 0x19e419486cd0456)) (q (w 0x19e0118771038e 0x11e20eacb290f55 0xe424187f10a36 0x19ac3b886790d9a) (w 0x754349869114ba 0xca403386950fc6 0x2bd201cc023038e 0xb841394067828e)))) (q (q (q (w 0xe43f987eb038e 0x18b436541c78046 0x1fcc55481c683ab 0x1f8a01cc0230072) (w 0xe43fc41c79552 0x3522011c12b0046 0x146c4d04039802a 0xe620780388457)) (q (w 0x23da12cc08d11b1 0xcac40542738a36 0x2ec0f042759042 0xf2455f8bb3165a) (w 0x5fc0c181b5052a 0x4ac1bd837902da 0xec00c40bb8046 0x2b843b3837b0306))) (q (q (w 0x2d3c01180bb155a 0x1b344054019858e 0xdec01d8ada8177 0x6600c80230f7a) (w 0xd2c01dc62917bd 0x6d644988b70a16 0xe40f0c51315fd 0x323c18bc6c10c52)) (q (w 0x5a416386770a6e 0x4ea1a5c02306f6 0x1943b388951a4a 0x11fc3eb825d15c2) (w 0xd2c42f8783130a 0xdec0b68169058e 0x4ee01183790526 0x19445a889504b5)))))))))) (q (q (q (q (q (w 0x261412dc7d915c2 0x4ec0c4878508fe 0x5b40b482c708f6 0xde4149837b0306) (w 0x6d4360413b8046 0x10b444c434b8a6e 0x162a207c44f0ad6 0x103c5ef8b0903e2)) (q (w 0x1b041638cad0c52 0x1ea44b586770a6e 0x1ef43db8adb08fe 0x5a40b682930276) (w 0xd9c011837b06f2 0x2b8447c87788277 0x1dcc1a541f184ba 0xd2e40486770f5a))) (q (q (w 0x22f2207c8bd1015 0x11fc12d443f8046 0xde40b4816d0526 0x10fc3c2898506f6) (w 0xb1c011847b0312 0x103e011840e84b7 0x8c366825b18a1 0x206a09dc0190276)) (q (w 0x18a40f088151972 0x19dc29b86c10f5e 0x57c4558a4884b7 0x2efc12d8983051e) (w 0x20841bd81690d9a 0x8c1ba881f087e 0x17cc228803884b7 0x1b042b58c8f130a)))) (q (q (q (w 0x240c33b85370efa 0xbac13789d904aa 0x13b428086550d0a 0x1a7c0b4816d02fe) (w 0xdec1bc8abf0d4a 0x11462fe82c70046 0x11443b9834b1309 0x240a1a5c36506ce)) (q (w 0x140432a8685146e 0x1a9434f808702da 0x26141bd8379157e 0x6260c4843f0f0a) (w 0x17f41a5840f0046 0x1b340c4840e8697 0x4ec2fe834b0046 0x78200cc25b0032))) (q (q (w 0x14dc1bd81690d9a 0x22f440f87af1042 0x8c00c869517e6 0x1a8420e80b08033) (w 0xaec1768abf0d3e 0x260c42f88090277 0x1c1a0c4c6890046 0x9bc0db85eb049e)) (q (w 0xde455f869f018a 0xbb4175830f061a 0xaec3448023067e 0xbb62398c20836f) (w 0x78418988ad15b1 0x13b45858cad0c52 0xdb444981630d42 0x19dc29b86c1051e))))) (q (q (q (q (w 0x6dc40487730f5a 0x1a2418483750312 0x6dc00c41638032 0x2b6429b84828313) (w 0x62440487730f5a 0x6260b186910d26 0x78422789390c95 0xd2e56c869f0bfa)) (q (w 0x1af40db87730f5a 0x1a4c34881890d76 0x58e00c868902c6 0x58c40588610275) (w 0x640118689117a 0x22f40db80ba8277 0x6609d80190046 0x10cc296826f1085))) (q (q (w 0x3345d28ac905e2 0x1eb416381f08177 0x2c4444b413b8f92 0x2d4c34f85fd0fda) (w 0x1eb423f87c90276 0x60c14980bb1006 0xde455f816d02fe 0x64011812b06f6)) (q (w 0x4ee1628c1a8033 0x620b1ccfb05ad 0x142c45b401995e6 0x6dc27a4189862e) (w 0x2b620f8c98309c6 0x224c0af81e105da 0x18a4318877306da 0xdd412d8bbf036e)))) (w 0x12dc1f10a6e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16321753078515690612342788),(6,128657491853445),(7,1026937271796375576),(10,128657491853459),(11,128657491853475),(12,9408654675858031869977),(17,46733606772761),(21,8560190076241860485272),(22,574470677118448055489593131141),(27,1405077631722572698955366170508171990655959044),(28,9224480051020600803506),(29,631421661655282644342208184406),(30,1108004270019068039),(36,972865490711093381),(40,139653010686105),(43,65289410634020263767900294),(46,900803498022609028),(47,42540468488697423790911684387599122589),(48,76773689443061920666198142),(51,34636696854548),(54,106115086336028),(59,1824000733125787664),(63,954832945695694872),(64,7969952816526467154073),(66,95668115996806),(78,122606016749714),(85,84023517546409379762479112),(88,20272937941219549022894557490112069655),(93,171518265489734696163462952954349106700304),(95,53331616079897),(103,17047134334),(106,14647102120587623063570),(107,116561655931021),(108,7859155249146639884435),(114,945856537733341331),(118,819742003801809042),(119,963857191877664914),(120,963870386419859607),(121,65289890285392778077814920),(129,2080894),(139,77380661335271281620869310),(140,905324141422559366),(148,120409074008211),(149,69824693149721),(151,486444290798067732),(157,135252212621447),(161,549474892626935839),(177,99517748887596),(189,436900845800628241),(195,193137990638882247014594314256),(196,42540468498610615991511099775703556241),(197,76775201828336747751743524),(215,36875816517902552204034064),(216,62871558931741159854276742),(218,2854842513141429585284877897525095129859276886),(219,3136239258945687093273),(221,6174646317),(222,8412525992276813660176),(223,127555161317512),(226,1053968771944571045),(227,102266661773397),(234,9408965512754148131006),(238,6778749005),(239,1058471818326024355),(240,9445746397714998100125),(248,348491517433481163249302405958686786945049),(249,8707894651364685750405),(256,131403183644839),(264,1035927981531652258),(277,122601385664534),(279,819754649057902646),(281,6778691661),(290,8412688192243150422181),(293,56221544649715656311455884),(297,633902378359595160186496835746),(298,529870376669163829950157144080),(300,23576710034333555604135940),(301,23386869882627015165208050841481078057920838729753),(302,102815948365981),(307,7563944286425543966854),(313,1004356048922353693),(314,8264979114614571147327),(321,1076457628526428294),(322,128654404575399),(325,783712657094131845),(326,1067482316853887130),(332,1044961021390299300),(334,869292046472691846),(335,8191322751510859112615),(338,106115624181920),(339,95118897062021),(341,463926292795432998),(343,1153052360249286801),(352,7822104104220903350296),(353,14966841471),(379,8523427186984063516806),(382,104465886920854),(386,8523265057399088816262),(393,15436677319),(398,104466155389082),(401,9445881511203122495678),(415,32439284260889),(421,2854819373109711464114670927160826915961389110),(423,869297544165146778),(440,69825498636350),(441,1153052362061488304),(456,887298196832829572),(457,109412279795844),(458,950348591616016516),(459,1022406185653944452),(464,3726625151741696655376),(469,8338730058269066559651),(472,1031438677367636101),(476,954875284611965060),(477,564561111473924030507882152068),(478,3800484189480675581997),(479,1026937276964839556),(482,179226167279687),(483,179227241021511),(484,5704884269),(486,14362935495),(487,15436792007),(488,837769594772398143),(493,963822003008692294),(495,9076622340864584482952),(496,3837386685926861209608),(506,8449581680389965529241),(512,1824016129241759820),(513,923326993851793540),(516,986377388634980484),(517,1058434982672908420),(528,1031445275242553477),(529,1148553157863235759),(533,8412688192243150037129),(540,1008921229187940496),(541,99517815881786),(542,1144037465621479582),(543,53332018733081),(546,274854729019146898384798203934),(548,2576128492271936313337056757792784),(553,8781713156154913587345),(558,12148121763),(561,6107603012),(565,14647120165776485146642),(571,9224480046622621261971),(575,3136297809038975279134),(576,59379802611780),(580,8560320693827207323812),(588,31435871780660140518457367),(598,999917878962077846),(601,5192928275965058066074050271355014),(624,9076793500193768792262),(628,1532085),(631,53332421550100),(633,15089873544343584096289),(651,1112518865903722669),(661,237713202851810149244262924306),(662,12913288357932669026334),(663,12913288357382577635358),(672,1008928926708973726),(673,126456052408487),(674,1144036915530088606),(698,30529029805962833669799940),(702,15235195044),(706,129208119943341),(709,1053968771944571042),(714,53199119402182096639008866),(720,240187571330339487295050465325),(724,1130529415317070011),(735,1071984270166769830),(737,1040463),(738,1148544913673740454),(746,8560329682330737361029),(772,32947139744651717431099436),(783,572024230066503727),(785,1648378493627318318),(786,1648386740300103726),(793,1148547113166889158),(795,77078097838972648086167718),(796,1144045712696983726),(800,110513066713241),(852,314468205850267247214774861862),(867,1153061708313116862),(868,7674638256168789745804),(875,1751958535203831884),(876,216056316706820),(877,218255339962372),(878,554626153516774707917492453380),(879,1783468336479453200),(880,1806001730732277836),(882,1842015131635269648),(884,3252489),(887,1751943139087859728),(888,1765453937969971216),(889,9076816018191502762162),(890,1805986334616305680),(891,14757800630218742456338),(893,3219733),(894,3252501),(896,3252503),(898,14610226646838981910546),(900,140750441783456),(901,237713202408993703785947955224),(906,3252519),(908,3350823),(909,837758600931737658),(912,29319329110498870263422992),(914,6752080344761529720905),(917,89070240825423),(919,3252549),(921,3252551),(922,9076766462650871070867),(923,4095654622005155168302),(924,1783483732595425356),(925,262472305979671137239970709532),(926,3187039),(927,1837526928123871308),(928,574474000999981850562608422937),(930,1769972933713313868),(931,1031445275377049801),(932,900808995714924616),(937,1144003375592931454),(939,1026909785281298532),(940,8523710556),(943,729668911339962396),(946,1035916984536039526),(947,963859390498111574),(948,98966919331972),(949,729666712316706840),(950,954852191243370580),(951,864780198695960640),(955,53332622581777),(957,9408708775135029731462),(959,8117526748223073468548),(960,8117526761969183408260),(963,1053962173800874068),(964,8080516166485946712196),(965,120960574849203),(972,69822948237350),(984,262472608100391528860559532077),(985,135802438246554),(998,11878793260),(999,619040748924423076706566578330),(1011,130306423800013),(1023,90716957892709),(1026,1148553157863170223),(1037,1053962173263855674),(1044,1148520721598988442),(1047,1053962173263904832),(1050,69825498669118),(1051,1026937271796531245),(1052,35737148063761),(1053,9076856556085707235506),(1054,67103352950441143751065734),(1055,8191345281055680061594),(1056,1044931881579372553),(1061,138003475005653),(1070,122604070322238),(1084,954862637879017556),(1091,2023605),(1092,8449599696438547857609),(1093,436899197472735261),(1094,423386197889835030),(1095,127005875372168),(1096,900819442350571592),(1101,2877912777172151681040),(1103,1153052362330136749),(1104,884795),(1105,11878801470),(1106,1941626),(1111,53330676531229),(1112,1153051262348198033),(1113,1153051262348337297),(1116,15369412786),(1117,15369429173),(1118,53330676531225),(1120,1044961022799421613),(1121,4501298322049729970221),(1122,125907034874022),(1123,127554960015524),(1124,1153027620231028896),(1125,1031434827734499481),(1126,53332622442525),(1127,128106527227976),(1129,1810540),(1130,1941725),(1131,4058752127205888016406),(1132,23576710020813959689478148),(1133,75318694191126),(1136,12550840484),(1138,120960776315027),(1139,9076798002144061595846),(1140,1044931882184147077),(1141,9076798002144061595798),(1142,122604070322286),(1143,35737349365785),(1144,100065961246871),(1145,1108016365720871078),(1146,436900847075991581),(1147,436900846606229533),(1148,1482899),(1149,9076770979996407218326),(1150,69823350890544),(1151,118761551708229),(1152,9076761955202818662552),(1153,32039854985043496313012240),(1154,572024229194063927),(1156,1153052362061512897),(1157,15369347208),(1158,128106594992228),(1159,1153052362330144961),(1160,959364587500781715),(1161,954858789118541908),(1162,1022438076189417668),(1163,71335183677958597983772873),(1164,56631627382820),(1166,436895897662758932),(1167,7859218299540953260168),(1169,869294245496012936),(1170,9408839395470833500310),(1171,47834460618772),(1172,124809067012292),(1173,120960977666261),(1174,15369412771),(1175,1482915),(1176,106114751643782),(1177,1044941228704391304),(1178,106115154436246),(1179,9076622340864248823952),(1180,105015240040582),(1181,104465886896278),(1182,1040457420286083208),(1183,869299743993495686),(1184,12282405028),(1185,125357748953229),(1186,135252212474006),(1187,8560081979953923776648),(1188,8560320698775009566884),(1189,70126147164364328548991108),(1190,864790645331607616),(1191,753723),(1192,8188108845),(1193,8523653165),(1194,9445881521099733712991),(1195,15637839944),(1196,3579091706258489786385),(1197,1148518522240098454),(1198,127555496943752),(1199,69826370871351),(1200,69822948237334),(1201,1062977070912282820),(1202,1044961019913592968),(1203,75564763609927145485369478),(1204,102816619552918),(1206,74355948493304302486552710),(1207,1107991623756079254),(1208,1148524020670529670),(1209,124809335472341),(1210,118209782268051),(1211,140200283398294),(1212,97318390186118),(1213,572024229395619902),(1214,120960776331477),(1217,9445881521098324631742),(1218,1148522920890466438),(1219,12550840493),(1220,1148524020133937302),(1221,75564763632451740893315206),(1222,129208120172745),(1223,968378385771675798),(1224,8707908163813708046537),(1225,1044940128723001480),(1227,59380540940324),(1228,131407210209416),(1229,1153061707910348975),(1230,69825297104947),(1231,468414498119122961),(1232,51682885672982),(1233,69825297129531),(1234,499958389490360388),(1235,1040492),(1236,8560248627436069265541),(1237,13490241681),(1238,633902378359527612239668691078),(1239,1153051260939215024),(1240,9408879932814141145254),(1241,9408947490659057287351),(1242,9445602261084298018950),(1243,1062978720045375689),(1244,129208187396292),(1245,11879563398),(1246,129757876101283),(1247,10805059646),(1248,1108014716520554694),(1249,1044961022799683717),(1250,1040457422299799716),(1251,8449599696438547857613),(1252,127008962437299),(1253,311984466277949306299178270736),(1254,1153027620230922385),(1255,1153027620230865041),(1256,59380608049188),(1257,9076838541684915880082),(1258,1040457422434017446),(1259,968374537145335961),(1260,386269332112014665571836854288),(1261,486445941139406884),(1262,83015275585556),(1263,8560320698774203957381),(1264,128655344099495),(1266,752158319288533062),(1267,135252682399907),(1268,6494001601654664929431),(1269,1153051262549885121),(1270,968378386040152217),(1272,129757876101284),(1274,7969961814379738636420),(1275,486445941273698372),(1276,50583374045252),(1277,35738288889881),(1278,8523620381),(1279,50583374045204),(1280,53330676416541),(1281,9445795942808457650352),(1282,972895729294188680),(1284,1153027619291398207),(1285,60480052568134),(1286,436899746758762521),(1287,391847256133091353),(1289,67626139820052),(1290,1040449724913057945),(1291,1130507972357013670),(1292,972894630655205540),(1293,117112149811334),(1294,35738087776288),(1295,6778478637),(1296,3837359656632313847816),(1297,1112510068736827588),(1298,9445800448059164459184),(1299,8188076061),(1300,6510043165),(1301,140750441922733),(1302,999917878962077875),(1303,1148544912666878115),(1304,1148544913740734662),(1305,83018967040070),(1306,1044945626281066649),(1308,8523595838),(1309,1044945626281066641),(1310,12953567392),(1311,990894733097410707),(1312,127006143783075),(1313,35738087776304),(1314,71335183677961896250147016),(1315,131403183644834),(1317,140750441922720),(1318,140203236565190),(1319,1040476),(1320,1062975421309100233),(1321,1941631),(1322,47834460635158),(1323,67626139820100),(1324,6174711876),(1325,633895425966095133300089233584),(1326,128657491853492),(1327,1062978720246833316),(1328,129208187396260),(1329,15772459172),(1330,463918595878494230),(1331,463918596079820822),(1332,140750441676945),(1333,1148522920622030982),(1334,57732960187653225897468040),(1335,12550848566),(1336,12282405037),(1337,869299743725060230),(1338,131406605836410),(1339,1941563),(1340,131404458352762),(1341,216057726263300),(1342,1107989974220161199),(1343,1810559),(1344,8560226109437932765329),(1346,9445881510651823202480),(1348,3210102802482041643047),(1349,127558718357677),(1350,463926291855884326),(1351,27203708975713964217704478),(1352,38387305910397901178519568),(1353,1153051262348558512),(1354,3763460089245669244944),(1355,1044961020786090148),(1356,7010587002409554411578),(1357,1148547112696766647),(1358,1058450378587562157),(1359,118760745992345),(1360,8191327264457341984921),(1363,77076953924640905016508550),(1364,6510256187),(1365,38387305919409498815537198),(1367,9445881507354093740233),(1368,4058752127208773902383),(1369,572018182417276977),(1370,8449410519962276364451),(1371,3837377677628564643910),(1372,67077457846357),(1373,999917328065290387),(1374,130300315967573),(1375,745557),(1376,64684393799417097904922632),(1377,8781690615065086386346),(1379,71334482607099957166186636),(1381,8781695141208057897161),(1382,77380661308244735987212448),(1383,1035937877941100602),(1384,495453140528439334),(1385,1148524020133920928),(1386,240189082819596848264777154576),(1387,572010484828979259),(1389,1008892082800304153),(1390,572010484829003835),(1391,69825498406943),(1393,1153027619761160326),(1394,591806674035683027318484590732),(1395,4990047236500343923828955613192247),(1397,69827175915551),(1398,35738087579673),(1399,6510207008),(1400,75566940325728392431321220),(1401,1499317),(1403,14462819353826146312208),(1404,53330676416537),(1408,1148524020133961878),(1410,35738288906265),(1411,328780366661976081),(1412,1148542164492017842),(1414,564532698138107373520033136656),(1417,6510313551),(1418,689133215487107134),(1420,4686022466316049661978),(1421,572024230267805751),(1422,1071984270166646947),(1423,8191327264458348740791),(1424,1153061708850094302),(1425,3837386685926659637270),(1426,486447590608248900),(1427,118757524684933),(1428,5704736797),(1429,127008962420909),(1432,77380034168492421826535621),(1433,8523522077),(1434,549500184615862322),(1435,815246101426765868),(1436,15504023725),(1437,572024230268117079),(1438,572024229194113079),(1439,77078097811945552831226054),(1440,8560320693277451428004),(1442,1071986469256953937),(1443,1107986125795147926),(1444,4685968438514153873433),(1445,38387305919409498479984711),(1446,69825498456095),(1447,1126004372997906579),(1448,53330676473887),(1449,102266796204086),(1450,8449581680388623073414),(1451,959382182841319577),(1452,1876149),(1453,120960776315059),(1454,4381532852081638356040501611159607),(1455,1153027619761135750),(1456,837769047567384634),(1457,3579060193705750372372),(1458,100617395003524),(1459,4058752127208774099017),(1460,109407715909654),(1461,4685909891718998056985),(1462,959382182840967301),(1464,69826371108955),(1465,9224480051571229081778),(1466,4058752127208035762198),(1467,4058752127208505663558),(1468,38387933023129164310626320),(1469,990910679707459780),(1470,51682885673030),(1472,486445941139406916),(1473,752161617890566214),(1474,53332622417945),(1475,127556570628229),(1476,1992455546986249207812),(1477,314468809833471633321965903888),(1479,118761551708282),(1480,59380608049220),(1481,262472608100391528860559532080),(1482,14610298741271021862988),(1483,1783492529426800718),(1484,745501),(1485,794715),(1486,135804183290052),(1488,391843406298685448),(1490,391851654649405465),(1492,125909249663177),(1494,14462814860124271362078),(1495,8117549279966917795987),(1496,67077390770268),(1497,876589),(1498,237708063994631475549702422552),(1499,1153052360450842800),(1500,505136966904773384462115471384),(1501,53332622319625),(1502,1153061709118496927),(1503,1148555359906701527),(1504,9076667379610173989008),(1505,9076798001594171465926),(1506,869290396399935622),(1507,1108014716520554662),(1508,140200014921903),(1509,1044945626281050265),(1510,127006345191602),(1511,468430992672432175),(1512,1328604774115033104),(1513,14610258206123582955552),(1514,8523620437),(1515,118757927362696),(1516,9445881521098727104687),(1517,968391031162069145),(1518,876645),(1520,1482789),(1521,38387453524891685003911241),(1522,127554490237073),(1523,8449581680390435315910),(1524,127005875265686),(1525,9445881518899301408958),(1526,990909029500354713),(1527,117658147291287),(1528,905319193620234374),(1529,140204578537530),(1530,7084364974254185283648),(1531,55531511914569),(1532,114905475432540),(1534,8523368657784583823493),(1535,1067478470241067140),(1536,999917878961954963),(1537,1044961019443609733),(1538,125907571703941),(1539,572024229798092847),(1541,127005875388566),(1542,120960574849171),(1543,127554959843461),(1544,127555161342085),(1546,1031449123533430937),(1547,53331682893849),(1548,12148048019),(1550,8412688192243150422148),(1551,950359038251647110),(1553,75565907348601459046580370),(1554,8523726942),(1555,855784545118765200),(1556,1107986125593821343),(1557,9445777926760881848493),(1558,3837359656632179630088),(1559,120960574849205),(1562,436899746289295377),(1563,8707908163813036957892),(1564,262470492148165809931658051614),(1565,7010587004609114628248),(1566,1044941227429077125),(1567,14462598670296438546457),(1568,135252481073327),(1569,74357461333496025029214354),(1570,64986884071755370049175686),(1571,1107991623756079270),(1572,1044945627421900945),(1573,127008962560183),(1574,1112518865903722660),(1575,74357571995958167096451285),(1576,1008892082800541721),(1577,12148162693),(1580,127557375934609),(1581,4990037328446152376214733440073880),(1582,38387121451959413522022416),(1583,6778789965),(1585,1482885),(1586,968378385771675801),(1587,986392784549593245),(1588,1058452027854962863),(1589,38387896255756103330775116),(1590,9076622340864584392851),(1591,6752080344761731047497),(1593,8188059739),(1594,140200685863046),(1595,1652863947285708816),(1596,1572928),(1598,572010484829167638),(1599,869299193499590809),(1600,7248388125),(1601,463922444504809545),(1603,118760746303633),(1604,436899744678412305),(1605,69823350923296),(1606,53332622811168),(1607,8302034752697527656605),(1608,866596112242180292797012377630),(1609,972894631258988677),(1610,14499618276828764553292),(1611,9408947490659057287334),(1612,75565759788164616591442071),(1613,1008905833407463520),(1614,283744370790965256),(1618,1148542163887808695),(1619,1053962173263970376),(1620,990910679573143685),(1621,9445881513402145833161),(1622,1148555359436939479),(1623,8560320691627646886052),(1624,8634058123378244501636),(1625,1053968221517553861),(1627,77379554490086765215948960),(1629,69825498619933),(1630,1008905834279878752),(1632,3837341646082565283910),(1633,990909030104375495),(1634,1044962119425351856),(1635,140203236311206),(1636,824257699868983428),(1637,619044377030187124733630783666),(1638,7822320263809481760790),(1639,1148518522240049296),(1640,1044962120432017571),(1641,1153052362330144913),(1642,1040432129840840838),(1643,8634107672321068671133),(1644,783714856385847430),(1645,7969961809430661243014),(1646,9261296970277639069883),(1647,12818325536),(1648,1040423333747884166),(1649,1153061708313092311),(1650,869290396399902854),(1651,1148522371134759059),(1652,1148548761561784510),(1653,1031443076219551877),(1654,127006345191574),(1655,589330793883374830065117896774),(1656,314473646016451012196487979058),(1657,7969952822025300385970),(1658,571991241227755547),(1660,572010484829167686),(1661,99516876472364),(1662,824255500577439880),(1663,6678464537692285845532),(1664,779214005940240520),(1665,1765480330611736622),(1666,86321931665553),(1668,463922444504834121),(1670,972895729294393497),(1672,423386199232077855),(1673,972895729294418073),(1675,887299847174111366),(1676,118757994471569),(1677,7969961801734012739720),(1678,1031443076219478180),(1679,12148056108),(1680,51133398310982),(1686,1324114368627302439),(1687,102816485318789),(1688,51683154124822),(1690,10200907800),(1691,12282404908),(1697,792724804889419921),(1699,1482796),(1701,1035951623917723847),(1702,1040435979809603734),(1703,1044961022799618244),(1704,91813382119446),(1705,1837528577391312941),(1706,38386936952996779717402652),(1709,15053034109838933213229),(1710,1044961021390258340),(1711,41543364890752995782598201984075350168),(1712,391847256401567769),(1714,3837283095438648614929),(1716,50581696077846),(1717,269902968788200386592122716204),(1718,1031443076219478197),(1719,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc5f989bf03c1 0x1dcc1a542ed8046 0x1a4c34886bb05da 0x14dc0f8825b0d02) (w 0x11fc44d41f18d9a 0xdec1bc816d02fe 0x8c1bd425b8046 0x2efc1b3803a85db)) (q (w 0x1b3434a8c8f1306 0x7840f88537092e 0x125c29b82ed02d2 0x1f8201dc7ab0d9a) (w 0x2afc0b6817f0176 0xec3f8837b06f2 0xee2a380230256 0xec05dc43f0fe5))) (q (q (w 0x7c63a8852c8077 0x1a7a01dc0190075 0x15cc2bc86a11ad6 0x96a18bcabf0ca2) (w 0x5b423f8317179e 0x1fdc2e6837b06f2 0x96e01187eb0fd2 0x1b3422a8537196d)) (q (w 0x19402680a68697 0x9744c58b4f0ed2 0x1a0434487e306c6 0x1363e387710f56) (w 0x171c2ee8bcf0379 0x13434f85fd0c9e 0x5fc149847f062e 0xdec1bc816902da)))) (q (q (q (w 0x13601187eb0fee 0x2aba0dec3ef0c9d 0x1b3402643178d9a 0x2972026c25b08aa) (w 0x32b467181e10d22 0x96e31686cd0a6e 0x249c2b480f70455 0x1fd41ce89f909da)) (q (w 0x133c1e687f1149a 0x11ec07a816904b6 0x8c1bd87e90d9a 0x11544518a8481ef) (w 0x1b3401187ab01ee 0x2ec01d8019009a 0x5641b640198032 0x11cc29e8d5e8077))) (q (q (w 0x2ee0ba82ec809b 0x11644d740198032 0x11fc03087de81ef 0x209c0b682c706f2) (w 0x8c40881b705da 0x4ac05d87c510ce 0x4ac3fc8af30032 0x79401a40198032)) (q (w 0x14f425740238096 0x26409c406188e6 0x114c04240bb827a 0x6de4cd84b28257) (w 0x2382115c4b7167d 0x1814437425b83d6 0x8860ed822085db 0x353a1f7c20d198d))))) (q (q (q (q (w 0xeb454b440f9966 0x6da21fc5e303ce 0x178c22a84c30a22 0x114625b8acc836f) (w 0x1b2a229c2d10e69 0x183c52f44658cd6 0x124466b848e88f3 0x6d44fd87ba88fb)) (q (w 0xd941b3891300f2 0x14dc4c18bbf0652 0x1e624b86950032 0xdfc14b87211179) (w 0x17345ba41b58306 0x7dc4d888710786 0xf4c1778625079a 0x1b9412c8a7b0ec6))) (q (q (w 0xca419a801d0de2 0x3e407d8297052a 0x216c353837f06f6 0x96600c886b019a) (w 0x2234489851b0311 0x17c194836506ce 0x1cea0c4c86b0d2a 0x1a7c2c986870832)) (q (w 0xbb42e485730d4a 0x19d443888b910de 0xb1c436885b0312 0x5d43dd87d51766) (w 0x3345d9825902d2 0x201c3ea807910d6 0x13203cc01910da 0x1e1c18986930a16)))) (q (q (q (w 0x1eec0b481e10696 0x171459089fb06f6 0x21ac0fb86770a6e 0xaec1958a0f05d6) (w 0x201c07a8079103a 0x201c0da801910da 0x13600c87d510b6 0x300455d8c0b1a95)) (q (w 0xb5a03cc2c501d2 0xb1429b807910f2 0x2a6c123882880f3 0xbb20c4c97717de) (w 0x2074344869f1172 0x1e4480818903c3 0x19e400c87d501ea 0xc7a03cc2c51792))) (q (q (w 0xd8c36182ff0402 0x62616286790d2a 0x8062fe88b305d9 0x13600c804d0fdd) (w 0x207434482010d3d 0x4ec5e48aa70312 0x19e400c87d5058a 0x18443274189809a)) (q (w 0x640c487ee8403 0x1a5412988288313 0x2bb40d742538cf2 0x94c40e8689035f) (w 0x9c414b830117de 0x3d445e8af90652 0x19e400c87d510b6 0x94c03c886c84a7)))))) (q (q (q (q (q (w 0x19e407a82c51202 0x1fbc00c8189009a 0x1b34436404d8032 0x643ea885b036a) (w 0x2a341eb859280f3 0x21bc17680fb0ae6 0x213c11485cd0bbe 0x1db40fb81190096)) (q (w 0xbfc061887110f2 0x25dc5e6845313ce 0xad403d867906c6 0x7841628bc9154e) (w 0x19e400c82c50276 0x321c54c404b8306 0x272c56a8141199a 0x181c64a413b8652))) (q (q (w 0x2bb434f86a10de2 0xf3c061813b0d12 0xca45e6830110e2 0xdfc14b8295117a) (w 0x2f245d9886b099a 0x60c3f782c50096 0x201c33c86cd10da 0x216c3ea804d00f2)) (q (w 0x12e353801901ea 0xc4c22d8ce10b89 0x114418b856502ae 0xf41158b21189e) (w 0x14dc23689250cee 0x7c424e403d896e 0x1ef43db80cd0dea 0x7405c8036809b)))) (q (q (q (w 0x3e407d849d0866 0x141412a80cd093e 0x1a943298687009a 0x31cc24e40378d3e) (w 0x2764066868708ce 0x2fac659404d8f7a 0x177c5308c4d0b46 0x1345cc8b0d03d6)) (q (w 0xdc2fe86050c0e 0xcd45d985470d4e 0x29940ff40378666 0xbbc060800308d2) (w 0x236453d86fd0e2a 0x7436f86f10262 0x3e407d8335006e 0xdfc14b829506f6))) (q (q (w 0x13a440f8819019a 0x13a43fd40378032 0xde201bccdf006e 0x1272026c333052a) (w 0x1e632986870a5a 0x354c23384d50939 0x1d4403c86a10d3e 0x33403cc6f50dca)) (q (w 0x134274881f1032 0x8ba09dc5470d4e 0x1eb44708511147e 0x5b40bf813b0ff6) (w 0xde01b816902ea 0x177c5308cb30b45 0x354c40684d303d6 0x1a7c37285fd0c0a))))) (q (q (q (q (w 0xdfc14b829515da 0x4ee3448a1d1006 0x1a2415d832b1185 0x34841e1880e8313) (w 0x181c406873b149a 0x2ecc350869f0c0a 0x1eb40db83cd1002 0x6243b988031012)) (q (w 0xdc344813b02ea 0x226a01bc5470032 0xdec0468333066a 0x33ea09dc0fb06fe) (w 0x283a0dbc8e1147e 0x6dc3e582bb0656 0x5a40ba87a90a22 0x1f243eb80cd0276))) (q (q (w 0x12c01e80370fa6 0x10cc21a84a0806f 0xdec19a807980f2 0x3341bf8297052a) (w 0x6de2a386a70fe2 0x1fc4066804d00f1 0x1a9c0db816d02fe 0xdc3e387e10a8e)) (q (w 0x2b3a01bc04b007a 0x298412d847d022e 0xf62e3846d03d6 0x45e41088190369) (w 0x19cc01e81c511c1 0x18a4316846d058e 0xf633b86950d86 0xc9a0b6cccb1ab9)))) (q (q (q (w 0x6de00981c9013a 0x6dc2c581eb02d9 0x11b433985c7007a 0x1b1429e80390c5a) (w 0xb1c33b86c30c52 0x21940da403d8d2a 0x12e447d416d90fe 0x16d42d783c1007a)) (q (w 0x1b0c30d80c305d2 0xb1c33985710652 0x6de33b869508da 0xe42e38a030079) (w 0x1b0c31486c50a7a 0xf634a82c70cee 0x1b6434380af0cb9 0x7e421986f1151e))) (q (q (w 0xf446b85ad05c6 0x3ec07c801d0fce 0xe4208816d036e 0x18b4314853d0ae2) (w 0x1b0c36286730c36 0xcd408b8695058e 0xa4c14b83290656 0x11b433b837f06f6)) (q (w 0x234c09c403d809a 0x326c43e811d0c0a 0x62441088e104b6 0x5a40c18adb036f) (w 0x1a544aa403d807a 0xcac39087cb0eee 0x1f4c45e8af90652 0x19dc01e81c58fb2))))))) (q (q (q (q (q (q (w 0x13b44b9403d8096 0x35b443e86050d4a 0x19dc34a82c70ce6 0xdc01e41e188da) (w 0x23846738c9a807b 0x1fcc577872083e3 0x1fca115c37f052e 0x1fca115c22b0306)) (q (w 0x714115c22b117a 0xf601b803d0cee 0x1e20e2c17f1071 0x6d203cc875019a) (w 0x9660c1825395de 0x1e2171c3351609 0xb8c02681c504b2 0x3340c1813a80f3))) (q (q (w 0x1e43e987d70fb2 0xdc353803d00f3 0x2384673822e807b 0x272c0a988cd0f5a) (w 0xca440186a70612 0x1fec5a981ae845f 0xa5c0c18803045e 0x6be45e8af9052a)) (q (w 0xf43e4880b0fc2 0x10944944037806e 0x16dc5e389730072 0x1a5416386730bb2) (w 0x19dc03088fb08da 0x18612981e0807b 0x78621b8c770c49 0x23ec01e80610625)))) (q (q (q (w 0x33a401c403d8cee 0x123c4948a47084a 0x23c419381c90bf2 0xb1c33980f5007a) (w 0xf633b869508da 0x15fc43e88630369 0x1862e685cf02da 0x6d6429884d0369)) (q (w 0x7436e80a91979 0xba40fc80fb01f2 0x4aa0fcc2c70b5e 0x16fc01c820b0fce) (w 0x7e40b685d90c66 0xb1c33985710f0a 0xcac08b869508da 0x14f429f82530cee))) (q (q (w 0x11b433b84b50d6a 0x754189412b809a 0x91a0b6c6770946 0x1b2c0e485f90c62) (w 0x4ac47884a5064e 0x12e40da806102da 0xb1c33981e1007a 0xdfc14981170d2a)) (q (w 0x11b433b86a701ea 0xb8c02681c50d9a 0xf619583291766 0x60c56d81f104e9) (w 0xf63668329007a 0x31441bd8169036d 0x8ac366803d117a 0xf602580370d9a))))) (q (q (q (q (w 0x5b2030c4190b25 0x146c49284b50972 0x30c3e587770d2a 0x4ec194832b0e42) (w 0x1f640c1837f117a 0xdc01e87d30d9a 0xf6025846d0cee 0xf435386cd00f1)) (q (w 0x6bc405403d806e 0xf43f087c90d9a 0x51c64e4037806e 0x1e616282fe807b) (w 0x45e1e185cd0b61 0x1460d28ce500a1 0x4ae0f585df0451 0xde4136824f1135))) (q (q (w 0x1a2434f830d0286 0x6be3488b728277 0x208c0dac6050d49 0x6de35086890f96) (w 0x1f6a0e2c2c518a5 0x18da0e4cbdd1766 0x287c3ab41d58416 0x3ce079810883e3)) (q (w 0x1c6a0fcc60513a1 0x13a447c8b3703e2 0x1a140a98c3883e3 0x2e142a88aef082e) (w 0x9c45cc86a50d42 0x8ae0c184ff15f2 0x1a8420b86851205 0x54c57785510d4a)))) (q (q (q (w 0x1972117c1830a9a 0x7406080af015a 0x26ca056c0f901f6 0x30aa127c6790bb2) (w 0x81468042538bbe 0x126c0688a9484b3 0x103430c4275893a 0x19d464b42ed880a)) (q (w 0xc5e05e8b628613 0x19e417f89ab14d5 0xc3c0a686b0864f 0xb043cf414d868a) (w 0x1abc55983788583 0xcc41a2c6831472 0xf5e22c864c8697 0xf32208c6851761))) (q (q (w 0x60407d44178946 0x46c13344258086 0x99e035813d0636 0x2c6a18dc6890cb9) (w 0xd045ae44518d1e 0x117c519830288fb 0x76c1c9447f8ce2 0x34742f083f51386)) (q (w 0xebc1d38cb08907 0x128e1658cf2890b 0x129623a80dd0961 0x12c62ec8cc51799) (w 0xefa259c1ed1879 0x1ce21dfc0310852 0x10a65d983c9157e 0x133602d84bb1409)))))) (q (q (q (q (q (w 0x892269c4d70cb9 0x6ba271c05b0bb6 0xfb40de41af8cea 0x1a7a0dec48f0926) (w 0x321f6c6a11ab6 0x1fa27ac60b0c22 0x2f44696407f8032 0xc340a1826f0122)) (q (w 0xaec521837b05d6 0x333a0a1c6890656 0x147616782051a86 0x2e42115c22b115d) (w 0x13ec506452d8c0a 0x24bc63187648a7f 0xd1c30f457991f2 0x1cf437786d70a5e))) (q (q (w 0x8420983a50e5a 0x14fc1ec808f0192 0x24742778a130a9a 0x13ec05e80fd01f2) (w 0xe962fe8758811f 0x13f42a881810dc9 0x147c29284450e6e 0x24121ecc6230ec6)) (q (w 0x13c434e44138d1e 0x13e435244ef8d0e 0x15e62bc87f68a7f 0x162e23684bb091d) (w 0x300a110c2050441 0xacc63f4591809e 0x33944028cce8b6b 0x1b3c5698679139e)))) (q (q (q (w 0x131c1fa45b78566 0x3394080893487eb 0x22e04583e28203 0xc82245c48b0219) (w 0x171600982d3013a 0xc7c18e82d50139 0x1b0c36285c5148e 0x16ac177409d8d2a)) (q (w 0x265c01485928b8b 0x17a60c089588bb7 0x7c22f5c605132d 0x1c16f81e303d6) (w 0xb62003c7710022 0xacc54940118876 0x10ee2e8857883e3 0xc4a2e8c88f0af1))) (q (q (w 0x169431c43138b4a 0xf3e2d283ce8bef 0x15e22bfc57f0af1 0x16ec2bc461f8c5a) (w 0x17062e085788b77 0x15e22dec5bd0af1 0x169410845bf8b7e 0x150e2d285428423)) (q (w 0x15e22d2c5d70af1 0x19f42bc45d38ba6 0x17662ec85788baf 0x15e2316c67b0af1) (w 0x8342bc46378cea 0x161e2c38578841b 0x15e2313c6270af1 0xf2c2bc462f8c5e))))) (q (q (q (q (w 0x83e10785788797 0x15e2103c2070af1 0x82c2bc45b98b72 0x18e64ea85788417) (w 0x15e233ac9c50af1 0x2a142bc467b937a 0x1a6e56185788cfb 0x15e2319c6330af1)) (q (w 0x29342bc46b5963a 0x1aee5de85788d73 0x15e235ec9f10af1 0x26342bc46d9978e) (w 0x1b8e4b185788dbb 0x15e2191c3230af1 0x26b42bc46eb9596 0x1be659c85788ddb))) (q (q (w 0x15e2383cb2b0af1 0x29042bc470d97b2 0x16162c285788e23 0x15e238fcc430af1) (w 0x274c2bc4721945e 0x1c9e5fe85788e47 0x15e217bc2f70af1 0x28542bc45d58baa)) (q (w 0x1cb666885788e53 0x15e2398ca310af1 0x33b42bc47359956 0x1d0e66a85788e7b) (w 0x15e23a6c89f0af1 0x27242bc4751998a 0x1d8647985788eab 0x15e2182c3050af1)))) (q (q (q (w 0x24f42bc476397d2 0x1dc662585788ecb 0x15e23b9cbcd0af1 0x35342bc47759816) (w 0x1d063a085788ef3 0x15e23bec9c10af1 0xfbc2bc478395ce 0xc26184857887df)) (q (w 0x15e2127c24f0af1 0x138c2bc44b18962 0x6be0d7857889c7 0x17020eac1d50af1) (w 0x15e62ec85d7041a 0x17062f184591501 0x1db452784ed0efd 0xda3c2c0070032))) (q (q (w 0x206c1ca8ca5130e 0xe5c20584030812 0x102e3a98769000e 0x13b400c877f0ed9) (w 0x253c205478f800e 0x12aa205c78f0f0a 0x2bac2a647858972 0xed4563478f8a4a)) (q (w 0x1ea627f86a48f47 0x2123d6c0071261 0x1c49f4085800e 0x1ede003898a8f6b) (w 0xa0a3dcc00712cd 0x1c4bc4283800e 0x1efe003896c8f77 0x25c23bdc0070ef5)))))))) (q (q (q (q (q (q (q (w 0x1c4c247c1800e 0x1f160038a6a8f87 0x29ca3e4c0071271 0x1c41e47cb800e) (w 0x100e00384028fa7 0x10221cac0070729 0x1c1cb4409800e 0xe460038390872f)) (q (w 0xa723c0c0070f01 0x1c3c4429d800e 0x1f6600389b48f13 0x2bc23edc00715c5) (w 0x1c5aa47dd800e 0x1fb600389ba8fbf 0x1bb23fbc0071789 0x1c5af46ed800e))) (q (q (w 0x202e0038c44900b 0x31d2407c007183d 0x1c17b4815800e 0x1d0e003874285ef) (w 0x339240cc00719b5 0x1c5534821800e 0xc160038304904b 0x286a3bfc0070efd)) (q (w 0x1c02b4827800e 0x466003811880af 0x6c2414c00717e1 0x1c68b41b1800e) (w 0x11f6003847c9073 0x3362193c007064d 0x1c242483d800e 0x99e0038266890b)))) (q (q (q (w 0x16da028c00700a1 0x1c08045b7800e 0x11b43168672800f 0x210e2eb83068203) (w 0x4c11d825d1845 0x211615886c88027 0xeae16982410755 0xbfa423c0431441)) (q (w 0x83e10786b514f2 0x21235ac0cd12c1 0x37c17e484981be 0xe061c087ad10a7) (w 0xe322dbc3590b6d 0x1543e548578f96 0xd5441048618962 0xd5615987db070e))) (q (q (w 0xdb2432c7b50641 0x59c3e182810f8a 0x1b0c360864719a6 0x13341898bda8503) (w 0x1336410810a86db 0xb7a241c4c70905 0x1fce3f988f91936 0x16ac434c5d90b7d)) (q (w 0xbc41e0861b03ee 0x33419b8ba51692 0x21c630f86c090db 0x1b0a43ac1910f59) (w 0x124a43cc6370c3e 0x12261d68b410912 0x32ca43ec583072d 0x11b4248487f9612))))) (q (q (q (q (w 0x22061d683f5079e 0x20e2312c27b0c49 0x29842cd847103b6 0x177c30585811076) (w 0x26ac3e584b09107 0x1dea442c20d0566 0x16c1e6477b8fee 0x1dd23fbc3ef0e86)) (q (w 0x154114488f858a 0x2afc1e480b09127 0xd045998961134e 0x20244ac6830576) (w 0x14140dd4897858e 0x1bb63d686ec9133 0x1f0244ecce30799 0x205640a83870346))) (q (q (w 0x277a44fc1a31a31 0x177424448a38bc2 0x1b1c189861e8913 0x17744a448a78956) (w 0x108c3bd809c9153 0xcdc1a244238d9e 0x7ac52986bc8ef7 0x22b61688c6c9157)) (q (w 0x4e245ac5e31795 0x174205dc0bb0f72 0x27a449a45d190c2 0x20523dcc8210412) (w 0x113439a48158d9e 0x13f45a68a8e889b 0x1e0a430ca4f09e2 0x13f42a847838682)))) (q (q (q (w 0x13f45ca48b78886 0x16b245fcaef17a6 0x216a461c433086e 0xacc51a48d180fe) (w 0x10d4219849a91af 0x2206263888091b3 0x126c46ec6571185 0x10c42e58ab691bf)) (q (w 0x13e458948e38866 0x24062e78ab691e7 0x216a482c1e70d79 0x34395490796fa) (w 0x2c4a489c017002a 0x130c3f9491b89da 0x6860d087f28987 0x1fca368c6d10fe5))) (q (q (w 0x1b4c3f944c5898a 0x67e0cf87f28da7 0x1fca0cdc19b0fe5 0x1b343f945118a22) (w 0x112e22587f28d9b 0x1fca289c5130fe5 0x113c3f9450f8a1e 0x15562aa87f2889f)) (q (w 0x1fca29bc5370fe5 0x14d43f945338a66 0x14ee29d87f28a6b 0x1fca2adc55b0fe5) (w 0x154c3f945398a72 0x155e2ab87f28aa7 0x1fca22ac4550fe5 0x15743f9445788ae)))))) (q (q (q (q (q (w 0x116e22d87f28abb 0x1fca2b0c5610fe5 0x12f43f944c98992 0x12fe25f87f2897b) (w 0x1fca2b1c5630fe5 0x15643f944b7896e 0x69e0d387f28ab3 0x1fca284c5090fe5)) (q (w 0x142c3f9455f8abe 0x14c629887f28a17 0x1fca0cac1950fe5 0x63c3f941938326) (w 0x6a60d487f2831f 0x1fca0d2c1a50fe5 0x15943f9456f8ade 0x15a62b487f28acb))) (q (q (w 0x1fca2b5c56b0fe5 0x15b43f945678ace 0x15062a385408adb 0x10e221ec5470879) (w 0x151c26844398a8e 0x6b62a381ac89a3 0x1b52265c5470995 0x131c65445478a8e)) (q (w 0x1fce2ef8a8a8dab 0x2112028c07d00a1 0x178c46b41a38346 0x6c603d81b0908b) (w 0x103a211c3530845 0x1a3c0a6440f880a 0x17e02f809c829b 0x1932047c177011d)))) (q (q (q (w 0x6a404287ad0c5e 0x2762b2856f02b6 0x235e21984311201 0x237621a88dd1905) (w 0x193a48ec5cd10be 0x10cc46f492188aa 0x173446e48df886a 0x15a4051856491bb)) (q (w 0x249e1e58784924b 0x1ae4498c5c310cd 0x173c46f48dd91ba 0x219c1f7880291bf) (w 0x237c25085c3019a 0xf3446e886311bf 0x130c42f879d109a 0x10d421984b7098a))) (q (q (w 0xf7422f88fe9273 0x10d421984310936 0x24fe49c85cf127b 0x2556227850f0ac9) (w 0x14244898b211261 0x24fc12a862d12fa 0xfec03a807300e2 0x24e44aa83ff07fa)) (q (w 0x24c249fc84d10c6 0x296c31387c90d8e 0x15942b685091226 0x255449f85a508aa) (w 0x15cc461493f9272 0x24fc4acc5c91187 0x1424489493f90c6 0xeb42ee85651372))))) (q (q (q (q (w 0x24fc49c895508aa 0x258e284848e927f 0x19dc48e496788de 0x259c4898b210c6e) (w 0x24e44aa85c310ce 0x1f7a48ec93f109a 0x217a3efc7eb03d6 0xf4c25b841711ba)) (q (w 0x12323efc91d0fbe 0x2ea2246c4df09ca 0x1234489850f122a 0x130c1d685dd1372) (w 0x23743ef884c91bb 0x2c0440147df923a 0x170c06180cd10ce 0x200e21a84330942))) (q (q (w 0x14ec46187ed0cf9 0x218c22a85c310ce 0x2132461c91d0fbe 0x230e42f88c3127a) (w 0x105c3ce88df1099 0x217c46184c50986 0x1f7c43184350866 0x14dc4984417923a)) (q (w 0x105e48e84171187 0xf2c36e848507e1 0x237622a84c30a62 0x237e32682190b7d) (w 0x189c04285351225 0xfdc1d388df0c5e 0x130c48e8c8707e2 0x143c2b748df88aa)))) (q (q (q (w 0x214246815b1226 0x130c48e805907d6 0x137c272848e87d7 0x18bc1f583f9090a) (w 0x237c22a84c3123a 0xfac24283f8891b 0x19343f682a10a6a 0x1154261891d091a)) (q (w 0x14ec49843eb91be 0xfac313864d0fda 0x173c2e4884d08aa 0x1f7c43184170b8e) (w 0x15fc43f43eb923a 0x219a0d7c46d035e 0xfac20bc5c30d9a 0xb2c164872a87d7))) (q (q (w 0x6bc1e686b8891b 0xf741d6884d0b9a 0x21342e18867091a 0x10c41cc83ad076e) (w 0x126c42f41af8866 0x13b4249845f08da 0x10d421984310a96 0x1fac0d784e587d6)) (q (w 0x123c22f88d8835f 0x1cc437583e910be 0x2134276861f0b4a 0x30941ee854b10ce) (w 0x10dc219843112b2 0x6bc43183eb086a 0xb621f4c4e50732 0x173c42683af091a))))))) (q (q (q (q (q (q (w 0x13940d7886307d2 0x138424243e98fd6 0x25cc31683cb0dba 0x218c4ac845f8972) (w 0x123627283e9035e 0xfac263891b11c9 0x2fc401882c89c3 0x161c39584e10f3a)) (q (w 0x13941d787eb12b2 0x218c1f5848d10be 0xf7205fc3e9035e 0x21342e784e50732) (w 0x10c40d78863017e 0x23cc42d40bf8866 0xf7620b81af817e 0x241a1f4c1eb1831))) (q (q (w 0xfae2198435017e 0x11d41ca87271225 0x18cc29b84ab08e6 0x6bc25e85c310ce) (w 0x18b41e58639040e 0x1cc03883eb04aa 0xffc1fe83fb00ea 0x227427a42558ba6)) (q (w 0x170c433861f0d72 0x10ec0f5894b0b3a 0x1fac05f857f07ba 0x235c42d425584aa) (w 0xfae12a8863017e 0x17f435d86810d3d 0xf7433e87350fda 0xfae1f5884d1262)))) (q (q (q (w 0xfae1f581af08a9 0x10c41f589011099 0x218c05f885b0866 0xb6c3f5425584aa) (w 0x203a16dc4bd145a 0x219c33b84ab08ea 0x12f416d87eb0b86 0xfae68987ea85b7)) (q (w 0x105e22b81a90ad9 0x202c3e5820900f1 0x1e7400c882d082e 0x216c162867f07d6) (w 0x12f43f583dd017e 0x112c0ca856c87d7 0x1a4c257891301da 0x219c36286690d22))) (q (q (w 0xfac25e83dd0b86 0xe3407087ac81db 0x12f402d81a70216 0x10c6318808481c3) (w 0x3b433484af01ce 0x219c33b86c50d8e 0x12f420b80e10b86 0x1f0449840e187ba)) (q (w 0x12f41ee841701c2 0x39e05f88d081c3 0xea41f385190ac9 0xb242c18b090b3e) (w 0x8a413f821100ae 0xf740f585e11196 0x16c1f582db097a 0x2fc42d80190f3a))))) (q (q (q (q (w 0x39c43382550fd6 0x95202bc0e1105a 0x15c58640e192b2 0x1d4039807101c2) (w 0x15e1ff83fd07f6 0x1e7425f8a2d1171 0x238c58683130032 0x2fc42d8057109a)) (q (w 0x1d41fd83fd00e6 0x9543f583ff00e2 0x10cc5c188c481c3 0x2c342e687eb086e) (w 0x2fc42d825511c6 0x1d41fd83fd00e6 0x38441683ff00e2 0xf6c4618057109a))) (q (q (w 0x10cc21a80bf10b6 0xacc1c34057835e 0x24bc10840718d9e 0x1f041ad835917ca) (w 0xb9c2d8407383d6 0x52c00240758cb2 0x146c55d87e0800b 0x3861068760817f)) (q (w 0x1dc410689750799 0x3b6227856e81cf 0x1b7a0a5c0571395 0x15c39c41af80ae) (w 0x9fe02b86ee84ab 0x1bc203bc05700ed 0x15c37a42db80ae 0xf6e02b86e485cf)))) (q (q (q (w 0x1d121eec0570e7d 0x15c37043e780ae 0xfee02b86d687d7 0x1cea1fec0570801) (w 0x15c30443ff80ae 0x10ce02b89028803 0x2c221ac05715ed 0x15c5c940b180ae)) (q (w 0x112e02b8b96886f 0x61a246c05718b9 0x15c279418780ae 0x139602b857489c3) (w 0x2ed2279c05716f1 0x15c2d044f580ae 0x14d602b87b08a33 0x2a3a2bac0571135))) (q (q (w 0x15c385458780ae 0x170e02b8c3e8b43 0x3552304c0571715 0x15c1d0463380ae) (w 0x18e602b8d528743 0x10a209dc0570275 0x15c0a1442980ae 0x23e02b808e8287)) (q (w 0xfb21ecc05707b1 0x15c44a43ed80ae 0x15e02b88608cfb 0x95236bc07f0fdd) (w 0x249a36fc3a30e5e 0x21c2370c62d08da 0x6a44e646e58c6e 0x1e142d288dc8ddf)))))) (q (q (q (q (q (w 0xf2e236862d0796 0x1bc623785091111 0x2ea37ac4e70879 0x100205dc6990242) (w 0x188a200c41d0bce 0x175c07046238eba 0x182c308878681c3 0x193c35b86488e17)) (q (w 0x1c9e02c82228d6f 0x1db43e282d10f7d 0x1474114804f00aa 0x14dc362451d8cf2) (w 0x178c490472b8cee 0x1cd6450881c8e63 0x4ea143c2870109 0xcac521837b0122))) (q (q (w 0x1a24351413b8576 0x116c2b088568e73 0x1cfe22d856c8e77 0x10ca3a2c45507ed) (w 0x6a4042475d8666 0x1eec3254761832a 0x1e7657282648f0b 0x1cd23d8cccf0f3d)) (q (w 0x56414347df930e 0xa1e13482610132 0x1c223f5c5370955 0x78c3ef85fd050e) (w 0x20c23efca2b055a 0x261c40e87df0276 0xaa44d747df900e 0x1f7e53887de9007)))) (q (q (q (w 0x78c10685d9118d 0x1a4c348878683c7 0x187c2d2844d0502 0xe240ca87ac8503) (w 0x6a43ed444d870e 0xacc40a482d8f96 0x7441cf8596902b 0x146c47a85368b2f)) (q (w 0x7344708734909b 0x1f7c3ea8605132e 0x178c4cd473590de 0x216e3e5838690af) (w 0x1a2443789510fa9 0x1f7c31b8423103a 0x254c43944238e6a 0x21bc3ef87d50846))) (q (q (w 0x19345eb87ec8847 0x217e02d84550992 0x1ca436e84270c31 0x1b9435d8540884f) (w 0x217c213869f0d02 0x213c3cf828105da 0x18142e385cf0096 0x21cc30f863710de)) (q (w 0x1f542118831106e 0x212176c7350fbe 0x20741b287ed1126 0x1a240e688790d76) (w 0x176434f89d10d02 0x1f5441b88730c0a 0x1cd443782ed0fbe 0x109e025879e85db))))) (q (q (q (q (w 0x20c441b887305da 0xbb63ef87d50846 0x1ae421d8b310dc5 0x1c3437644238c3e) (w 0x182c3c386930d76 0xbb42bf8ba90846 0x191420f8a448c33 0x15fc21d82810dc6)) (q (w 0xbb2140c61f05da 0x18641e646bb9156 0x187c0258ce31062 0x1f7c35d88730d72) (w 0xbb40f586bd0e16 0x1bb60f582ec8dbb 0x17f430c89a710e5 0x186617686ed0d7a))) (q (q (w 0x252a372c5330dc9 0x1bb415986190b22 0x1e7c176857f0876 0x338c38546198dba) (w 0x18dc30f8281079a 0xa0630c82ed0d72 0xa0614086bb10e5 0x138c60c82070ed9)) (q (w 0xa042bf81eb1146 0x81e17686dd0f3e 0x7ac2ef857d0b39 0xc7a140c2ed14a6) (w 0x26c09544e38f6a 0x1f04038412b856e 0xbb414088730256 0xacc039838c80e3)))) (q (q (q (w 0xa0443980710bbe 0x2072038c2ed040e 0x1c441884e90276 0x13f4278851880e7) (w 0x81e2ef82ec8257 0x209415a851d084d 0xbb43ef81eb1792 0x1c4418828110e6)) (q (w 0x1cc4038207058a 0x166c20f8644840f 0x14761968432884f 0x1f7c02588b30f61) (w 0x201c1408873058a 0xbb4038883100e6 0x20741b1805e80e3 0x19e4162869f0d12))) (q (q (w 0xa044398073100e 0x1c43ef85fd040e 0x1c60cf808480bf 0x2d9a039c05f0fdd) (w 0x36c3b242078b9a 0x394042428185ee 0x1ce2176c0db1a0a 0xf9c68142f78c0a)) (q (w 0x186613c81e08b37 0x1aee2ec820d0db1 0x1d0a243c503090d 0x1b66162820d1852) (w 0x276a36ec0510109 0x11541fc46ed97c2 0x26940f0470b8bc6 0x16b44cf815104f2))))))))) (q (q (q (q (q (q (q (q (w 0xe746848a550556 0x1c220f0c3c30ae6 0x1b4c39d47098da6 0x1f2c53e880a8e1b) (w 0x18bc34d47298cfe 0x16e62dc86488d37 0x11540cd84c90add 0x1ce6309874c8e6b)) (q (w 0x243a39dc44f0771 0x1b4c41647658da6 0x1ec436983868f63 0x1eb41c347b18566) (w 0x1f5629087768f83 0x1f7e36981a70719 0x126c1e387330c45 0x25ec35986530d16))) (q (q (w 0x24c2a546238a42 0xf9420c87369017 0x16fc2e386231776 0x152c0fb861b0782) (w 0x194c24d85ab088a 0x3444ce82eb04f2 0x1a34359868b111a 0x7fa311c52112f6)) (q (w 0x10641f280450002 0x9d427986e70e2e 0x152c311827f00ee 0x16ac2df84450b8e) (w 0x126c0fb82790782 0x1a34345861b05d6 0x1acc4ce80d10ca6 0x2dac290888d12f6)))) (q (q (q (w 0x1fa41fa87f4808b 0x2cea068c7ef0f22 0x1aa20ffc6510b4e 0x7fc24d42758932) (w 0xbba0ffc5210cae 0xb9424e427584ea 0x2da42df427f8cb6 0x1532172c1f705d2)) (q (w 0x7b445143f59016 0x76c6068768888b 0x174c2bf83ad1386 0x171459d44998cea) (w 0x344066827f0942 0x1142908497079e 0x13b41d240d18d06 0x15fc2e984991322))) (q (q (w 0x16341e9847b01a2 0x2df41fa8a9481a3 0x13e413f8cf919e2 0xd1c1a4852108c2) (w 0x11221d2c683008a 0x10443ac83f50c06 0x12143c080ba8893 0x3343c886d517da)) (q (w 0x18742d282e505de 0x1f8c30d827f0bca 0x16ac25042e58682 0x7fc2e4827505d2) (w 0x7fe290804504fe 0x7fc1a382e50e6d 0x13fc27884fd0f56 0x148459d844909da))))) (q (q (q (q (w 0x1a0c02283470692 0xe943f780d10fea 0x34c421940d187a6 0x179c0c38443019a) (w 0x1d642a683f50a96 0xd1c1a483370a42 0x5a451e41ff808a 0x11419b87e50652)) (q (w 0x9fe2da87e484eb 0x9fc3c880cd0159 0x10d421986fb0bda 0x148413a854f088e) (w 0x13c43d583370652 0x27f40ff84f909fa 0x2cec0228349068e 0x2b606887e90d06))) (q (q (w 0xb7a068c5211849 0xd0427488f916c2 0x1e52022c0ad008a 0x61c2a640ad89d2) (w 0x1154322418787ea 0x49e093831c83ff 0xb7a13ac4c9153d 0x1eac47c892f19fe)) (q (w 0xb963698a4a84ff 0x113c2b581670a89 0x11542b742e9880a 0x116c3da42ef8986) (w 0x15a422a84ce868f 0x2442ba43a58ad6 0xa5c14a81ae8123 0x1f0c147803a87eb)))) (q (q (q (w 0x1b0449285690f8a 0xee33b84bf0e56 0x212221c4710729 0x1faa223c1a50326) (w 0x112625b846d0cee 0x127a182c3050ba1 0x12661e181170cae 0x29b224dc4df0a81)) (q (w 0xacc51e87cb00aa 0x1f2c1c244cf800e 0x87c2d3c05509e7 0x13ca1c0c3810f72) (w 0x133c08580550432 0x8661c082091042 0x2084267c2f90709 0x82410c80df0f5a))) (q (q (w 0x21d43dc42198702 0x42a10cc2190fb6 0x1fd21c0c05b0992 0x10b417444f38bbe) (w 0x1f2c17e42e980de 0x85610c821500aa 0x10b649a88210209 0x1f42266c9350999)) (q (w 0x216442a81e512a6 0x13122d5c2190b6e 0x1f2c44f85b595ae 0x16ac3a489e70652) (w 0x85c6238817115a 0xc4c5ed88510432 0x16ae18285b710b2 0x91417d80070709)))))) (q (q (q (q (q (w 0x8742d58663085a 0x36c21640078432 0x8640ed800685f7 0x1d240f680068b57) (w 0x86442782fb0b56 0x69c262810c800f 0x21dc4a987d68b57 0x2c8c30c8b748b8b)) (q (w 0x1fc463787f88ba3 0x8640f485b70b56 0xc141898bdb000e 0x174e637830483d3) (w 0x1f7c369873f0f95 0x174c2d545ed834e 0x75c0ed85c48b57 0x1c10c85ab0ece))) (q (q (w 0xbec182831317b6 0x16dc3fc45ab83d2 0x1d4a2e2c21903b2 0x7a42d585c50b6e) (w 0x31bc3d841e985f6 0x25d44c4886b10e6 0xbee18282d101b6 0x201422d82e90345)) (q (w 0x69c3ef86d30f96 0x21ac2db887318de 0x1db40e181d713ae 0x86410b821d060a) (w 0x1f2c38686c88347 0x31bc0d387df021a 0x16dc071887310d6 0xbec0d1802f085a)))) (q (q (q (w 0x874182800703d2 0x1e2f18219042e 0x89a017c35710a5 0x10b406f87ad099e) (w 0x1e00389331042 0xbe410488210709 0x68e10c8213085a 0x11ec42284cb0f61)) (q (w 0x15ba0e1c1a3000e 0x151426f87cb08b6 0x16dc2f687df0da6 0x68c01787ad034e) (w 0x31f442c41e98386 0x84c637818a8427 0x20841c182908317 0x89c1aa863d021a))) (q (q (w 0x70c0d1802f0f5a 0x1ef2017c2190382 0x16dc0c5887b1976 0xc1410c81cd108a) (w 0x7a426680c30346 0x70c0868199000e 0x7ac0f68768800f 0x133406d8219000e)) (q (w 0x10b2003c02f0386 0x169a003c00701c6 0x1c10d821501fe 0x298412440078432) (w 0xaa406f82fd06c2 0x2ad4110827d0fda 0xbe167820503b6 0x23a207fc2090109))))) (q (q (q (q (w 0x22444a0418b809e 0xa6c67e41a38fd2 0x68c47c87e88383 0x48c4b480848387) (w 0x7a602881048247 0x2dc1b086630601 0xb444b48123010a 0x84e57987f08247)) (q (w 0x29660280a50761 0x1eaa10ac45b014d 0x25dc09642179a0a 0x2aec0af84e70dea) (w 0x38c23a82ed016e 0x1dba05bcd0d097e 0x130418980b718a6 0x2d1c4c782091a1a))) (q (q (w 0x251400382c50eea 0x175210cc67f01c6 0x8643f2421b8bb2 0x1eba10cc213000e) (w 0x1c6a10ec8f71552 0x1fbc10e828b1552 0x2514189829f0a36 0x31944f6867f08a6)) (q (w 0x35bc1b682fd0412 0x86410980e30e7a 0x27d422287f4843b 0x31943378d6f0982) (w 0x1fba10ec21d0426 0x38c39e8d6f06da 0xa2c3d542498426 0x146c12488f70ed2)))) (q (q (q (w 0x17242d883c1053e 0x8644a2821d0ae6 0x319433f84531ade 0x1cf417e820903ee) (w 0x309a10ec21301c6 0x12bc0838539034a 0x3194338821d097e 0x876109867f01c6)) (q (w 0x84c25f80e3164d 0x1540d2810a8493 0x59c1898aa084fb 0x9f449b80850702) (w 0x27d44eb8209041a 0x19fc07184bf0492 0x41a124c21d0426 0x86214dc21301c6))) (q (q (w 0x8740b4832906f6 0x2c5410c429b8536 0xa7e027821d0652 0x38c4a286690fba) (w 0x84c33884750cfe 0x33e42680ce85d3 0x12d4067884d0ff1 0x1fc071867f05d2)) (q (w 0x864109829b0976 0xa7a067c24909f6 0x1f1210cc21301c6 0x33c21e875f1a0a) (w 0x251410c876d0812 0x59c14d84bb0492 0x38c33f82e9096a 0x1fe2067c21d0426))))))) (q (q (q (q (q (q (w 0x2da0b3c7ef00fe 0x87416889750412 0xe4a05bc213019e 0x8344a289750436) (w 0xa6c26080b70626 0x2de10980e30cfe 0x2141af85b50fc5 0x1fe4082815900a2)) (q (w 0x13c19480b702ce 0x13b40db40cf964e 0x87c0f688390926 0x13c00481050f92) (w 0x132a071c00b054e 0x2c9c24b80e31356 0x25dc3e283030ce2 0x33e05b80cf0cf2))) (q (q (w 0x1fe4071cadd0fc5 0x1fa2109c0b702b3 0x14408584c718de 0x84c1b0808500aa) (w 0x1d8c33c81670ff2 0x362085c0b7128a 0x57c042836f00a2 0x19e40b380d99222)) (q (w 0x42c3b482d1115a 0x562067c0cf000e 0x2dc067835f06d2 0xd8436e8104819f) (w 0x8243b48213009e 0x59c06c80cf040a 0x33c1798209000e 0xc2c32a831081b3)))) (q (q (q (w 0x1c0c173837d04da 0x1264466852301a6 0x244448f810f0fd2 0xca407a82e10152) (w 0x2dc10682f303ee 0x15404389770fc6 0x3643e2821702fa 0x194418740d3819e)) (q (w 0x45a085c1170cb2 0x42c08980050af6 0x42426387e90932 0xb8406987690036) (w 0x7dc19480b701ea 0x1544bb87e3041a 0x81406c87c5042e 0x2aa43f74005819e))) (q (q (w 0x3644bb87e3000a 0x41402d84ca800b 0x11c407240cf820e 0x85c14580850ed2) (w 0x50421940d38f56 0x32340bd86210c3a 0x1442908be3184e 0x2dc445873d0ff2)) (q (w 0x1b2c30d85b280a3 0x173405b83c302b6 0x7b401a40d98cf2 0xaac3fa4035876e) (w 0x3646138099006a 0x14433c83010cd6 0x42426387e90b9a 0xbf40fb804f020a))))) (q (q (q (q (w 0x5f405b80050e7a 0x14602a81e8806b 0x1fe4028812301c5 0x1da416883010cf2) (w 0x2dc002893b006a 0x2dc24b80ce806b 0x1fd42e48ad0819f 0x13c08484cb088a)) (q (w 0xb4436587690c36 0x19e4667866f0cd6 0x125c067815b02ce 0x1cf417e81f71276) (w 0x146138035016e 0x186c13986ca81b3 0x1fd42e485730b5e 0x1da43f784cb180a))) (q (q (w 0x19e4180866b05a2 0x33c02881090142 0x24ec01a80d900aa 0x1cf424b82fd03ee) (w 0x33a01ac0b7000a 0xd43d580d3107a 0x1449d82fd0412 0x7542b9831a800b)) (q (w 0x310433782b90fc6 0x1fd43fc86791792 0x118424b80f5001e 0x1fe201ac0b70fde) (w 0x1463f7867918fa 0xf343f48a670ee1 0x3fc11240a1892e 0xf3c3b481ed014a)))) (q (q (q (w 0x16c2f0828112ca 0x30c05b84970142 0x212050c0df01b6 0x1fbc05080df006a) (w 0x172c0f04035800a 0xbd419387f70346 0x1fd406f80db092e 0x1fe400280b70142)) (q (w 0x17040198828819f 0x17240f087e90067 0x37c24b87f7079e 0x28400787f90fea) (w 0x3d400287ef016e 0x279c3b4803500fa 0x2dc061805101b6 0xbe40674035800a))) (q (q (w 0x3d4050800f006a 0x333a01ac7ef000a 0x14633c87c508ca 0x174410f85e70ffd) (w 0x148c028808700aa 0x2dd4250861b0a36 0x1fb415583c303ee 0x30c24b87e90fee)) (q (w 0x1a9c3fa800501be 0x2862f180b70b8e 0xfdc3b4820518b1 0x33e02a84c71352) (w 0xaac0fb82b5044d 0x125c1e780cf0fd2 0x2dc01a800501b6 0x1fdc067c0550fea)))))) (q (q (q (q (q (w 0x2dc00280df092e 0x126c02840d38142 0x13c5c389990926 0x8244f386710ed2) (w 0x34c04287c5199e 0x2dc24b86790142 0xd400280df01b6 0x8243f68226806b)) (q (w 0x1da4637872c8143 0x16c02783cd0fd2 0x28605b84970142 0x34e3b98c6f12ad) (w 0x2b743f182cd06be 0x1406f80db0142 0x28605b80350ff2 0x1ac4166832901a5))) (q (q (w 0x127456e86530fc6 0x1fe429080050186 0x1d0a01ac0b7006a 0x21402a8035019e) (w 0xd600280df0142 0x1fb401785910ed1 0x76c5f28cce8143 0x177c05040cf859e)) (q (w 0x1406d80df006a 0x1da427980ce800b 0x1fe433c858d115a 0x1fb430886b6806b) (w 0x29a067c58d09e6 0x1fb448580cf00de 0x69410b813108b6 0x256c667830100aa)))) (q (q (q (w 0x8143b482d101b6 0x143fc8679006a 0x9f426286d6806b 0x13243a240cf800a) (w 0x142409640d380b6 0x123c091819b0326 0x13142388911020e 0xbc3b482d10dae)) (q (w 0x33c2c6800509e6 0x13cc0504035806a 0x163401a80db01be 0x37c0c98104806b) (w 0x163400284f30142 0xd601a804f0012 0x1efa050c3e71759 0x1fe2067c6710cc6))) (q (q (w 0x155c02880d992a6 0x1f2414180cf091e 0x1fd40e0821f0f8e 0x6940428209006a) (w 0x142628bd7021a 0x13b417b87e280a3 0x2e7424a87c71882 0x2c028883903ca)) (q (w 0x42406d80350fea 0x2f5c08681a5010a 0x1f1a005c005098a 0xb3c12c8ccf01b2) (w 0x36c0d2800b0ed2 0x1fd40848bd7021a 0x2e00284c5006a 0x19e45e488ad1991))))) (q (q (q (q (w 0x254c3fa40518412 0x13c02887f9006a 0x24a2028c7c70016 0x75c11b81cb0776) (w 0x20c3dd8209059e 0x1da4238842a819f 0x131401a8051019e 0x2c027805b000a)) (q (w 0x37c0c9810680a3 0x2c02a8051010a 0xf72005c005098a 0x1436640518e32) (w 0x3d4005800f0ff2 0x14ec21840cf806a 0x1f1433586c30d8a 0x1fe433c8005199e))) (q (q (w 0xd407a800b001e 0x28cc08240cf819e 0xefc2e087e90786 0x1fb422d83cf014e) (w 0x1fbc23084970fee 0x2c00787f9016e 0x15403d803501ea 0x1600280cf034a)) (q (w 0x34a005c2a91169 0x1eb451d40358bc6 0x25f2053c3570f96 0x57427540cf896e) (w 0x36661d87b281a7 0x37e07484b711f5 0xe32071c4590361 0xf3a072c6d30ec2)))) (q (q (q (w 0x8a207fc3f90972 0x33423541058bc2 0x1b3439540b38166 0x42e2c188a88213) (w 0x7f2087c4550ac9 0x48e2d685b104f2 0x832096c4b716f5 0x1cc20a0c1f715a2)) (q (w 0x169405341598da6 0x1b4c22640a7841a 0x1b4c0d3838e82bb 0x5ee28d856682bf) (w 0x9520c9c7ad1411 0x1f1a0d1c6850d0e 0x14dc1e641b19a8e 0x187c2ec86c70646))) (q (q (w 0x187c36541c18d9a 0x160c169867283ab 0x1a7430183dc83d3 0x6400742138822) (w 0x41602d8104801f 0xe8c013802101f9 0x33d429281548043 0x17bc59a40278192)) (q (w 0x55626186f08193 0x150210bc6cd0e69 0x58a0b0c4e702c2 0x2c44b0416391f2) (w 0x5bc1a480268163 0x5be23684d0804f 0x125210cc68f0f05 0x1fc20b7c49302de)))))))) (q (q (q (q (q (q (q (w 0x201a10dc7e1008a 0x42a10ec86b008a 0x115439d410b83b6 0x1c60c78070844b) (w 0x7f211bc4b708f9 0x9ec558425984ee 0x2b6056879084db 0x164a136c26d06f1)) (q (w 0x9ce2b985cf0c0a 0x1dc24f81511905 0x48c5c4871708d2 0x1de1e185ad04f2) (w 0x254c27781c90b35 0x726126858d0c0a 0x9de0b8818505b5 0x72213dc4d50a9d))) (q (q (w 0x2dc20e4c2730736 0x13642a5427d8a3e 0x29ec0fe428389ba 0x135c2a541b98372) (w 0x1a141f3428b89b6 0x2ecc1f342838506 0xe7c0dc865d0516 0x16b41ea82830b5e)) (q (w 0x15cc139839b0392 0x9ec2a841b98b9e 0x5c40c281ae84f7 0x1c645d983dd04f6) (w 0xf541cd81b90e2a 0x9cc2b981c90b5a 0x73c0fe41718b9e 0x9ec30289d10a32)))) (q (q (q (w 0xf540b8871304ee 0x173c0e485ad0b5e 0x5c6139839b0ae6 0x5c414a857304d9) (w 0x29bc3fd41718b9e 0x6e60028790835f 0x1e820e4c5cf0b2d 0x33ca0fec79f096e)) (q (w 0x7f42368791058a 0x926124879f0f42 0x19dc29b86cd114d 0x7f419b846d0f4e) (w 0xca43c9879f0f42 0x9b619b810283fb 0x9b44088331035d 0x12ac3348108835f))) (q (q (w 0x42625f86770a6e 0xcac3f88897103d 0x4244358809098a 0x9240fe8329035e) (w 0x254c08141098626 0x7f625b88e6835f 0x6bc33b85370096 0x5c41e98313049a)) (q (w 0x1a5450f881e835f 0xdc03c87f08493 0x186c2d781f7049a 0x1e636685730d86) (w 0x92403c8679006d 0xca40b885cf049a 0x1e44a9887a80f3 0xf4c1bd8109035e))))) (q (q (q (q (w 0xef41bf407982e2 0x73c03b407980f2 0x173c1bf82970bd6 0x15cc03c81c90556) (w 0x119c065843280ef 0x1e61e18c830942 0x167a065c46d046d 0xab40d841098722)) (q (w 0x72600c8790835f 0xb543b442378fde 0x11b434a87210202 0x39c106871e8493) (w 0x9b63ec81b081cf 0x2e02139ca970361 0x1244247839909da 0x146427e81ba84f7))) (q (q (w 0xa0e5cd804d0377 0x181c3008b9b0a69 0x173c3f4428b8a7e 0x111c2b6429b8fea) (w 0xafc06a83f4853f 0x7dc17882eb028a 0xde41bd84f30612 0x92206ac57f0b1a)) (q (w 0x129c14587ef19d6 0x1ae40ea81c102da 0x15fc34a862d0fca 0x1fe43f880d50652) (w 0x1f940a187e30ef6 0x4b43f740d581ea 0xe641cd839d0a6a 0x194434384ed0b26)))) (q (q (q (w 0x18142e7869f0d4a 0x4b63f28bb30fe2 0x1fe406a80370f21 0x1f94170824d0ef6) (w 0x3563f4812d0fea 0x2bac30384d50b0d 0x28e447e8a4f06f6 0x4b619b8683134e)) (q (w 0x30c19484ed1ad1 0x1b3425686c50076 0x1fbc00c8791097e 0x19dc18985370892) (w 0x4b43fc86950fe2 0x1f9406a813b0fc6 0xec5cd81ba8077 0x193a01dc7e5009a))) (q (q (w 0x14dc362856d0f92 0x14643668455097a 0x1a043438677121a 0x1fe42fe86050c0e) (w 0x13452786a50d42 0x5b6366856481ab 0x1d1c22a81670a6e 0x59e25e86050fea)) (q (w 0x1fe429b845502d9 0x13b425e8167134e 0xec06a812b01aa 0xee3f287f1009a) (w 0x35626484c3046d 0xdec1bf83350b0d 0x5ac4d085068257 0x1fe20b3c149028a)))))) (q (q (q (q (q (w 0x5e447e87ab042e 0x1e440b384330b0e 0xfac3a5812b0b86 0x2ecc01d828307ce) (w 0x59e27687e5009a 0x18143fa890d122d 0x13643f7869f0bfa 0x1c20b6c4ed157e)) (q (w 0x1154366856f10ae 0x1fe43f2828301aa 0x140428287ab0c66 0x354276816d02ce) (w 0xd20b3c7e50506 0x170c2118791079e 0x1fd41f3812b0d9a 0x17f430286070d0e))) (q (q (w 0x293c35286a10ff2 0xa0c24b804d02ce 0x59e3f28bb30076 0x45a0b6c16902f5) (w 0xf0c32886531512 0x22e049808a82f7 0x348430384330256 0xf0c0bd86a10d3e)) (q (w 0x1a5436688790b9a 0xcdc19a87e30ff2 0x2ecc02683290656 0xec14181670fd2) (w 0x32041ee40938fca 0x13d41ed8b990c72 0x59e1bc82971766 0x5160a481451119)))) (q (q (q (w 0x59c01b886d0ff1 0x134049837b028a 0x9343f2803b0506 0x148c688403785c2) (w 0x24e3aa87728077 0x8420a4c1cd11c1 0x1f404f81bb837e 0xdcc04fc43918b2)) (q (w 0x79c0d841c18c9a 0x1e8400c886a83ab 0x85e46081b083cf 0x5c00680150725) (w 0x92615b8648846f 0x1a244508b9b0161 0x293a058c3410576 0x49a058c0b109fa))) (q (q (w 0x166c103412786a2 0x177c28b42ad83f6 0xb9e00287e085b7 0xba63f780190371) (w 0x297214fc455053d 0x184c0d842ed8a12 0x1e9445d879085e3 0x5ac2d042f392a6)) (q (w 0x2cf4026837b02ce 0x1a0c1798793066e 0x301c0b5809085e7 0xcdc3bd88fd06f6) (w 0x29c43c840918d06 0x2443c982f58362 0xce41a2409185e6 0x1ac217bc683180e))))) (q (q (q (q (w 0x15843d142f98b42 0x1ac3b5813f1926 0xb3412e80bb175e 0xcc43c987951772) (w 0x1e3417c8329066e 0x13b42fe82f70122 0x1a0c16086a1134e 0xdfa048c2f30362)) (q (w 0x1a0c02b83ed09c2 0x179c612405785ee 0xdfc0c285490c12 0x1ac205dc4fd06f2) (w 0x1eda0c2c3770a92 0x99c09f87a30146 0x2ee45d7806b0806 0x1e5412e82cd18ce))) (q (q (w 0xca419b83310f26 0x6c405d818506f6 0x1e3427685fd00ae 0x289c5cd86a1134e) (w 0x24634180910582 0x6c2051c5a50dd5 0x184421340bb855e 0x9761e18a0a830b)) (q (w 0x15a2049c0a70125 0x2443cb40a78a62 0xabe450881a84cf 0x3b2160cc910a9d) (w 0x1c240d842f3888e 0x179c282859a85f3 0x1a245cc869f0d42 0x14e40c986b085f7)))) (q (q (q (w 0x12420c9c6d30a36 0x97c0d842fd8722 0x8e611c81b084bf 0xc1604181911031) (w 0x162410182430395 0x16840a980a08407 0xc264c381b08487 0xc2e5d283c10e81)) (q (w 0x8d612888a10469 0x6c2128c2a90361 0x75c0d841ef83de 0x7960f281b083af) (w 0x6c2154c6150361 0x9a40d843118c1a 0x98613081b084d3 0x6c218dc6170361))) (q (q (w 0x9940d8406b80d6 0x98e13181b084cb 0x6c2123c24d048d 0x1a40d8423b8476) (w 0xc8e30781b080d3 0x6c211ec23d0361 0x934037423f847e 0x18e03181b080df)) (q (w 0x6c2032c0650361 0x25740d843459246 0xd4648581b08693 0x6c21aac45d0361) (w 0x1eec0d84357953a 0xdbe1268a4686db 0x6c214ec29d0361 0x23240d842a5854a))))))) (q (q (q (q (q (w 0xa16126828486ef 0x6c2125c24b0361 0x303c0d8437d9456 0x4a612681288703) (w 0x6c21cdc24d0f9d 0x16540d842a7854e 0x77e0ef81b08747 0x6c2016c02d0361)) (q (w 0x32bc0d843bb8df2 0xefe32081b0877b 0x6c21eac43f0361 0x11e40d843ed8fe6) (w 0x8e01181b087eb 0x6da129c2530361 0x1d340d841b7849a 0xfe638381b087ef))) (q (q (w 0x6c2201c5850361 0x24140d844118e22 0x4e00981b08847 0x12a213cd2f0361) (w 0xa1c0d8404b849a 0x78e0f181b0849b 0x6c20f9c1f30361 0x200c0d842878f3a)) (q (w 0x10c63c281b0885b 0x6c221ec7390361 0x62c0d8400b8016 0x6c616d81b08317) (w 0x1daa16dc1ef0885 0x54006843f8816 0xd5416d82dc8893 0x109c009844285b7)))) (q (q (q (w 0x643c943558cd2 0x78a213c7fd100e 0x8f42fd444d8b92 0x5c224423d8b12) (w 0x189412c85ae8893 0x2be05786f688bb 0x3dc2e0803317fd 0x6ec113403380f6)) (q (w 0x1e6c00c884e80f7 0x6ee1788c3681ef 0x68e2258c5f0345 0x1aea225c3db0c71) (w 0x14244be44618bae 0xac0724465896e 0x802072c2b30bbe 0x2e407c4201889e))) (q (q (w 0x54405040b9818e 0x31e12887308143 0x15e20a8c2f10d79 0x10546604467879a) (w 0x127a20acd2107fe 0x135420040a18142 0x269c34186af1472 0x11a620c83fe8803)) (q (w 0x1b7a1aac46f06a9 0x1242235c4191766 0xdda23ac3ad0972 0x11e636983778ec2) (w 0x21220d0c1a104fd 0x111c086810700aa 0x126e288827e88fb 0x2d5a24fc1db128d))))) (q (q (q (q (w 0x120e1d6848308e2 0x15e20cdc19b04fd 0x40a253c5710ae6 0x5ac0b344ad8dca) (w 0x12d6026837b13f6 0x8b408a81110895 0x1a24186830f0d46 0x8b623684748223)) (q (w 0xdfc5cc88990b0d 0x164a186c4b5066a 0x74432883358dbe 0x6d40fc869f0a0a) (w 0x7e65cc8bb30c0a 0x19bc10585d90b79 0xdc3f0444b8cca 0xa0e141880688eb))) (q (q (w 0x167a225c62f0895 0xe4c01a44cd8bbe 0x5c00680150892 0xbce26282f2899f) (w 0x3c60ab80cf01e1 0x191a26bc0bd0fdd 0xadc32544d98c5e 0x126c06744db88b6)) (q (w 0xdde11c837689bb 0x271a26fc62707ed 0x278412f44e78a1e 0x9fa1a2c345035e) (w 0xb3437944ef8a1a 0x92622c824889eb 0x9fa07fc0ff07e5 0x13144b1413f827e)))) (q (q (q (w 0x2d6c16d43f388de 0x19c416d4459891e 0x13ee0d7825e85b7 0x136a0afc2b302bd) (w 0x13b430d87590bfa 0x64c194856b0d5e 0x1b4c22d81a90dde 0x19ac50b41938d06)) (q (w 0x141e40a810289b7 0xffa286c5370205 0x1a7c301858f09a6 0x139a1ffcbdd0d42) (w 0x26e411b840f0cda 0xeb422a85dd17ce 0x1de20aac1550986 0x1b3408144d3859a))) (q (q (w 0x145e6a387ee8a23 0x100227ac47309e9 0x1a0c3508337025a 0x4b445d8806825b) (w 0x145c41b87ef0b1a 0x100668f8c18825b 0x4b408186cd00e5 0x2e6c014846a8a33)) (q (w 0x181429689d1036a 0x145c2e4851902e2 0xc9c1e6402990de 0x93c10683ef0cde) (w 0x4b408184970052 0x53 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,100617394790465),(3,12953510041),(5,110511925698604),(6,128657491853445),(7,1026937271796539457),(8,12147785786),(9,9224353924389826486316),(10,128657491853459),(11,128657491853475),(12,5704785945),(16,97926090784102505085403161),(17,882785250953961516),(19,572010482681241625),(20,8412670161343711182913),(21,8560190076241860485272),(22,574470677118448055489123098668),(23,1044961019913592985),(25,633894216708157554252724945041),(26,110514207400032),(27,105565196312621),(28,9224480051020600803506),(29,436896998114189343),(30,34636696854536),(34,69825498636343),(36,972865490711093381),(37,1148534457574465561),(38,35737819275309),(40,162185079373900),(43,69825498456109),(46,900803498022609028),(47,140751716917332),(48,3984965149814424313933),(49,79724056453164),(50,86321394720812),(51,34636696854548),(52,86321126219820),(53,112710479093804),(54,106115086336028),(55,918820095353978925),(56,95668317429856),(57,17181605972),(58,3837386676579804274711),(59,31133566426178101128306720),(60,2150190462048136690001355865268240),(61,8560109002102114680935),(63,116556756066369),(64,7969952816526467154073),(66,11678236816),(69,468414498118836241),(71,30226724546072329909936153),(72,83571407069208),(73,1031434828539945062),(78,633895425929192633554361434208),(79,574467352129663713993913327713),(80,2555846082366163931532538006831174),(81,1071980970558169190),(82,1031434828875178117),(83,77379370009135779463561312),(85,84023517546409379762479112),(86,10201022488),(87,14757800630218742456341),(88,572010482949873692),(89,119989208389033215431745559),(91,12282175574),(92,391830761713639443),(93,1153052360249057324),(95,7932991763387238834230),(99,1153051260468592684),(100,61030076661810),(101,64987622018051469314842679),(103,120960709206112),(104,69826371133527),(105,75566055071195379098968215),(106,977391632138371137),(107,116561655931021),(108,74658179966225108746682520),(111,74356870965626973914816608),(112,130857253134438),(113,110511657197708),(114,69218382739866198041886816),(115,9076829518543212183654),(118,9445723876418326364256),(119,963857191877664914),(120,66498779211523657947078752),(121,7969957310228610564232),(123,954873082366459969),(127,70125556787483128968052839),(128,9224389968582357172326),(129,2080894),(130,1031434827398938777),(132,70126147164337937719640196),(133,125908377215139),(135,9445732885817342894176),(136,27807581513141479828332560),(139,463924643527991334),(140,110513200857246),(145,88859885128367218314625058),(147,986394433816969375),(148,120409073803309),(149,3320756242577218707488),(150,116556756058177),(151,486444290798067732),(157,4362559543),(159,120957017620508),(160,824250548412547173),(161,56079455576119),(162,391847256132952095),(164,12550840357),(165,38083487868852574695440400),(166,69822948196383),(168,125905088069676),(170,125908377215072),(172,1062960025931481184),(174,12953567328),(175,12953264224),(176,122609909063777),(177,12148162604),(179,29016618026729151119212568),(182,8117540284307367256097),(183,8117526769117149986913),(184,3800484196077745479725),(189,4538362960727824130103),(194,9445804950009323208909),(195,240188780772613882345525837848),(196,35738087776301),(197,1044931880841945132),(199,88521357631584),(201,968380032488562784),(202,106113677910112),(205,88520954478620),(207,88521223315552),(208,106113677393948),(209,26575937633),(210,88520954880096),(211,106113677860960),(212,106113677795424),(214,5940563246247708852321),(215,12953460780),(216,135805525598252),(218,6778748973),(219,125356808568877),(220,100617394069528),(221,8560320693277451386924),(222,77379960309448088193933488),(223,127555161317512),(224,633897239760571841378322800737),(225,13423272008),(226,12282404997),(227,102266661773397),(228,98966247743553),(234,15369281580),(235,11074297900),(238,6778749005),(239,1058471818325942316),(240,38085000704554443385512009),(241,100617461481516),(242,11074052140),(243,963886878691082305),(244,9224480048271284723875),(247,99516876365868),(248,1153051262348558529),(249,8707894651364685422636),(252,3837377677078271729693),(254,9076798001594171441248),(255,9445804952208547586144),(256,9445777926760680521824),(257,1058443780712333475),(259,495452590436966473),(261,11745419366),(262,12282290278),(263,609136623778254805072591405158),(264,819750800901554279),(265,1837535724955205722),(266,6493974569610130817120),(267,1044961022799421484),(268,74357498213433237096063031),(269,963870387896049761),(270,7896161326732772384852),(272,1044961019913699491),(274,954878033189175392),(277,53330676260889),(278,125908511531209),(279,240188176235921611682650202128),(281,6778691661),(282,90068884478223824697204770),(283,128657491853511),(284,102816082649132),(285,102815814148140),(286,9224444023324233981996),(287,129205167022124),(289,20937491106743614927065002408197455896),(290,8412688192243150422181),(291,1053937981793255469),(292,8781713156154645291153),(293,56221544649710708374732844),(294,8707723487087766544428),(295,140202900643942),(296,1450028),(297,1153047412648312876),(298,217710416576588),(300,1324092928687398946),(301,15369461941),(302,495452590638293065),(303,792727003912568876),(304,1062946280492531756),(305,8707655929794820931628),(306,1062946280492335148),(307,105563317854232),(308,1062946280089681964),(310,1153027619761160236),(313,1044961020786016300),(314,110511657263200),(315,1765464384605634593),(317,7969952822019125739621),(318,69826371133531),(319,1277980),(320,1031424930250555494),(321,7822239195716982939693),(322,128654337433645),(323,72242025639121463295442988),(325,436895897461645357),(326,1067482316853887130),(332,1044961021390299300),(333,125357748813929),(334,106114751643692),(335,77379443782593026330927200),(338,106115624075308),(339,91269196980268),(340,15906480172),(341,463926292795432998),(342,20937491124075682171474582873693413415),(343,1053962173263855724),(352,105785658232683075817701406),(353,14966841471),(365,117112149811244),(369,35737819144217),(370,106115624075360),(371,98966314688566),(372,116560514940993),(374,8634071639125399076960),(375,9445723874768790487136),(376,15906676780),(377,77379369982108131633864800),(378,100615514849304),(379,8523358255),(380,106113610285100),(381,567514579903823901),(382,7969952822022749962372),(386,972895729965326489),(388,12550840364),(389,70122383470058209267867673),(390,3542067626367602917405),(392,15906725932),(393,13423403111),(395,3579060210200169652249),(397,130307497500716),(398,104466155389082),(401,130307900350508),(410,17946728136036408525537908886224830468),(415,32439284260889),(418,579414275919358411632326803500),(419,941358437811839072),(420,127555496640556),(421,69825834000443),(423,869297544165146778),(424,15369044012),(426,7859263337738129522732),(427,1058450378587562028),(438,11879563308),(439,131403116462125),(440,69825498636350),(441,1153052362061488304),(443,77378373754335464082112556),(446,140750441922604),(448,127553080696876),(456,108312768168068),(457,109412279795844),(458,116009349562500),(459,124805442584708),(461,619040748924423076706096726061),(464,454910294695854096),(465,53199008586589874149933100),(466,633892403614634591978979000416),(469,1017916331868324003),(472,1031438677367636101),(476,954875284611965060),(477,15368765484),(478,8560320691627646812204),(479,110513066549292),(482,179226167279687),(483,179227241021511),(484,5704884269),(485,968391031362732128),(486,14362935495),(487,14362927207),(488,837769594772398143),(490,125908377215020),(491,9445804950007443751057),(492,314470321581150059905082048537),(493,224853215133712),(494,224307486343244),(495,9076622340864584482952),(496,3837386685926861209608),(499,216061149134924),(500,15369412755),(501,220459195646028),(502,15369535532),(505,120410818682976),(506,1058473471150161964),(507,1153052362329079852),(508,125906228920364),(509,213862125879372),(510,222658218901580),(511,36875964172940826229645340),(512,12147908652),(513,129205166456876),(516,120407396073604),(517,729663412841750553),(519,8634121187518869840077),(520,102815276777516),(521,69825297080375),(522,2150192938532899581043749792825372),(523,77379443782593027605930080),(528,1031445275242553477),(529,129757740843052),(530,436889297707253777),(531,954868686333870134),(532,26575806509),(533,8412688192243150037129),(534,1153051260939214892),(536,9445804952206936621100),(537,3911115109377417396240),(538,1765480877145907216),(539,32040113293503725050454064),(540,941364485729419361),(541,15638241382),(542,1153052361859317804),(543,729666712316706881),(545,117112149655684),(546,125909249630341),(547,95668317397088),(548,1053962173263577153),(549,12013920358),(550,824258244658372652),(551,14027432032),(552,69826370822199),(553,1108003718585311379),(554,14027399264),(555,114912455172192),(556,990910679572979756),(557,14026940512),(558,60818144147576305047976122420916830242),(559,8375790200495499944038),(560,15772082278),(561,6107603012),(562,120410953392224),(563,1017931176953176166),(564,32040076413534074370039836),(570,105565331554349),(571,9224480046622621261971),(572,869299193364873260),(574,972878136504164448),(575,9076748444402929295430),(576,59379802611780),(577,1031448573777617049),(578,1053962173867958469),(579,46733807820820),(580,1031445275242733732),(581,8154420255612885737608),(582,4685927911613991731216),(588,463918595274227734),(589,121510329843740),(591,8560320671284668424328),(593,7969952822025300385939),(594,9076770979995400216723),(595,108863932899427),(598,9445858986051112845408),(600,104465887002726),(601,1044961020584534149),(602,3542067630216564809757),(603,119311441764448),(606,119311441666144),(607,119311441272928),(609,119311307448416),(610,119311307055200),(612,119310501748832),(613,977398781112287329),(614,125909249589412),(615,8634058123378512625729),(616,977398780306587745),(617,855786745819742310),(619,954862078995406869),(620,9445795942806511280230),(621,138001461469350),(622,118211794960412),(623,1153051262750343212),(624,1842025578270933025),(625,9224241334399142281360),(626,3726688208735562776580),(627,8449581680390569566304),(628,1532085),(631,121510733455388),(633,15637839972),(634,9076816018191838306487),(637,869288197577867308),(643,12953264254),(644,121510733455456),(645,121510732996704),(646,122609975935072),(647,121510330736736),(648,17248010336),(649,121509793472608),(651,14227767340),(652,116554675683393),(654,262470491963639815253252096016),(661,237713202851810149244262924306),(662,57181383196717),(663,12913288357382577635358),(664,122610245099616),(665,140202699612256),(666,32040113293503725050454061),(668,122609976205408),(669,140202699120736),(671,7248552021),(673,100067035111527),(675,141304291393633),(681,122610379268192),(682,141302211256416),(683,122610378874976),(684,122610110439520),(685,141302211158112),(686,122609573568608),(687,141302076547168),(689,141301808111712),(690,9445732885817342951520),(691,8191345279406278180960),(692,9445732885817342558304),(693,9445732885816805687392),(694,9445732883617782431840),(695,9445723876418527690848),(698,220701673461628944),(700,124258102992998),(702,15235195044),(703,15369789542),(707,3320756242576816054302),(709,120960709206169),(722,15638012006),(724,1130529415317070011),(732,71335183583371458252169318),(733,9076870068534930620518),(734,9076870068534930358374),(735,1071984267951915110),(736,110514207752337),(747,16577388646),(748,1908838),(749,3984965150914137309189),(756,436900842579345425),(757,56631627194404),(763,1144045712696524903),(772,38387305887873854989656080),(783,17114718310),(786,1648386740300103743),(787,16040943718),(790,16577650790),(791,16040452198),(795,17114783846),(829,129757741342822),(830,572003885880107053),(845,855780697969082470),(858,572004985391734809),(862,129757741351014),(867,1153061708313116862),(868,7674638256168789745804),(870,17249067104),(872,141304358510688),(873,17248559200),(876,1107986125794902118),(877,218255339962372),(879,32039855012065095822385156),(880,999917329072070758),(881,1062977070777794662),(884,3252489),(886,815210913162109020),(894,3252501),(896,3252503),(898,14610226646838981910546),(901,972888033585070176),(906,3252519),(913,9076829505347931750502),(914,6752080344761529720905),(915,8560194570494498078865),(916,968380035039117456),(919,3252549),(920,1153051260469248096),(921,3252551),(927,9445732883614561083488),(928,574464024742419781414476505113),(931,1031445275377049801),(936,1044935730877825126),(939,1026909785281298532),(940,8523710556),(942,262470491963639815252983660560),(944,106114550341728),(946,1071986469257093216),(948,98966919331972),(950,954852191243370580),(952,125907370434662),(953,104465887019110),(955,53332622581777),(956,855784546460942438),(957,69825834000439),(958,1108014716520284262),(959,990909026882699396),(960,990909028560691332),(963,1053962173800874068),(964,986391133604241540),(965,120960574849203),(967,572024229395660831),(972,69822948237350),(980,7248551965),(982,12953460894),(984,12953509984),(985,135802438246554),(986,106115691405456),(992,140750441922718),(996,12819243169),(997,106115691372688),(998,11878793260),(1001,8191327264458147430550),(1002,572010484828872721),(1005,140750441865376),(1007,869299193499557984),(1011,130306423800013),(1014,1450142),(1031,116010624786578),(1036,972895728690266265),(1037,1053962173263855674),(1040,106114550341785),(1043,14295916725),(1047,1053962173263904832),(1050,69825498669118),(1052,108312969625746),(1053,9076856556085707235506),(1054,95668317429913),(1055,8191345281055680061594),(1056,1044931881579372553),(1057,7010587004609114587238),(1059,3837359656632313913361),(1061,138003475005653),(1069,1153027619761291408),(1070,122604070322238),(1074,9224241334399142150288),(1076,130855172620390),(1086,125909316288644),(1088,1031441426146336871),(1089,9076856556085908562098),(1090,110513872101478),(1091,2023605),(1095,100617461874790),(1104,884795),(1106,1941626),(1108,1031448573777617060),(1111,53330676531229),(1112,1153051262348198033),(1115,53331481927712),(1116,15369412786),(1118,53330676531225),(1119,14610298741269008359456),(1126,53332622442525),(1127,128106527227976),(1129,1810540),(1130,1941725),(1133,75318694191126),(1136,12550840484),(1141,9076798002144061595798),(1142,122604070322286),(1143,35737349365785),(1144,100065961246871),(1151,118761551708229),(1156,1153052362061512897),(1164,56631627382820),(1167,7859218299540953260168),(1170,9445732885817342435424),(1173,120960977666261),(1174,15369412771),(1175,1482915),(1178,106115154436246),(1184,12282405028),(1185,125357748953229),(1188,8560320698775009566884),(1190,864790645331607616),(1191,753723),(1193,8523653165),(1194,9445732883618118344800),(1199,69826370871351),(1200,69822948237334),(1203,120411020501088),(1207,1107991623756079254),(1209,124809335472341),(1213,572024229395619902),(1214,120960776331477),(1224,8707908163813708046537),(1225,1044940128723001480),(1227,59380540940324),(1231,468414498119122961),(1233,69825297129531),(1235,1040492),(1243,1062978720045375689),(1244,129208187396292),(1249,1044961022799683717),(1256,59380608049188),(1262,83015275585556),(1266,752158319288533062),(1267,135252682399907),(1269,1153051262549885121),(1275,486445941273698372),(1277,35738288889881),(1278,8523620381),(1279,50583374045204),(1280,53330676416541),(1285,60480052568134),(1287,391847256133091353),(1292,972894630655205540),(1295,6778478637),(1297,1112510068736827588),(1298,9445800448059164459184),(1299,8188076061),(1300,6510043165),(1302,999917878962077875),(1308,8523595838),(1310,12953567392),(1317,140750441922720),(1319,1040476),(1320,1062975421309100233),(1321,1941631),(1323,67626139820100),(1324,6174711876),(1326,128657491853492),(1328,129208187396260),(1329,15772459172),(1332,140750441676945),(1338,131406605836410),(1339,1941563),(1340,131404458352762),(1343,1810559),(1352,38387305910397901178519568),(1364,6510256187),(1365,38387305919409498815537198),(1372,67077457846357),(1373,999917328065290387),(1374,130300315967573),(1375,745557),(1376,64684393799417097904922632),(1391,69825498406943),(1398,35738087579673),(1401,1499317),(1404,53330676416537),(1411,328780366661976081),(1420,4686022466316049661978),(1423,8191327264458348740791),(1426,486447590608248900),(1428,5704736797),(1433,8523522077),(1438,572024229194113079),(1442,1071986469256953937),(1445,38387305919409498479984711),(1446,69825498456095),(1448,53330676473887),(1449,102266796204086),(1452,1876149),(1458,100617395003524),(1462,959382182840967301),(1466,4058752127208035762198),(1467,4058752127208505663558),(1470,51682885673030),(1474,53332622417945),(1479,118761551708282),(1480,59380608049220),(1484,745501),(1485,794715),(1488,391843406298685448),(1490,391851654649405465),(1492,125909249663177),(1497,876589),(1499,1153052360450842800),(1504,9076667379610173989008),(1505,9076798001594171465926),(1508,140200014921903),(1511,468430992672432175),(1514,8523620437),(1518,876645),(1527,117658147291287),(1530,7084364974254185283648),(1531,55531511914569),(1532,114905475432540),(1536,999917878961954963),(1538,125907571703941),(1539,572024229798092847),(1544,127555161342085),(1546,1031449123533430937),(1547,53331682893849),(1548,12148048019),(1550,8412688192243150422148),(1554,8523726942),(1555,855784545118765200),(1556,1107986125593821343),(1558,3837359656632179630088),(1559,120960574849205),(1562,436899746289295377),(1568,135252481073327),(1572,1044945627421900945),(1581,4990037328446152376214733440073880),(1583,6778789965),(1585,1482885),(1588,1058452027854962863),(1589,38387896255756103330775116),(1591,6752080344761731047497),(1596,1572928),(1601,463922444504809545),(1604,436899744678412305),(1605,69823350923296),(1612,75565759788164616591442071),(1619,1053962173263970376),(1625,1053968221517553861),(1633,990909030104375495),(1639,1148518522240049296),(1641,1153052362330144913),(1646,9261296970277639069883),(1653,1031443076219551877),(1655,589330793883374830065117896774),(1657,7969952822025300385970),(1666,86321931665553),(1677,7969961801734012739720),(1679,12148056108),(1690,10200907800),(1691,12282404908),(1699,1482796),(1704,91813382119446),(1712,391847256401567769),(1714,3837283095438648614929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa405b804b0f3d 0xa628b812d0206 0x40c03982830d99 0xa4193c517025a) (w 0x1b3412782828053 0x15fc096810307f2 0x93e03987ef0052 0x12e096804b0205)) (q (w 0x1db424c80a5109d 0xc040fb80c301b6 0x125c1e782ff13ce 0x20f40244283816e) (w 0x29445784cb04fe 0x2f2405b8497079e 0x19e466782830652 0x93c28c812d0206))) (q (q (w 0x76c1ef40498052 0x333c02a8679040a 0x22bc682827e814b 0x124052876d01b6) (w 0xa466782830652 0x4b40818679049e 0xb143f740498a32 0x1fba024c049014b)) (q (w 0x29401481ed05ae 0xa449687ee814b 0x75460c87ee81b7 0x29406d876d0052) (w 0xa6024879f0096 0xc9a024c54304c5 0x9bc13b40298052 0x6e43f0404b85d6)))) (q (q (q (w 0xde41f3804b0032 0x1954342841b06f6 0x1a845cd853f14b2 0x32241ed404b89f2) (w 0x2d44199843709c2 0xf7402582e90fc2 0x2e6c29f8a590836 0xa427c86a10d0a)) (q (w 0x1eb40c88d1a8097 0x36e203840e814b 0x4b618d83230891 0x12ba0c8c5090891) (w 0x3ae33f80eb0a72 0x40a0dcc4150d41 0x143c22442058a66 0x3d409681f2849f))) (q (q (w 0x9fa137c0190052 0x125c1e6407180e2 0x120a141c0b70ee2 0xa441842d7982a) (w 0x1fe03f802885d3 0x1dca007c00f0051 0x19fc2294301858a 0x6c617881b08637)) (q (w 0xa62191c2c706a9 0x1c01542998bba 0x8e03180228057 0x932031c25104a5) (w 0xacc0ac424d8f92 0x4160f5810482b3 0x4a017c5df005d 0x347c27d401385a6))))) (q (q (q (q (w 0xc9e34c847684a7 0x1aba1aac4710945 0x132414f43798d06 0xf764138cf2853f) (w 0x512073c28301cd 0x1c0724145828e 0x51e331847e81cb 0x8c21efc5730bb5)) (q (w 0xad40194231846a 0x83e167820e8067 0x23aa11ac4c512f9 0x1a5408142b58972) (w 0xfbe33c8102859f 0x40a1fcc6770205 0x1a4c081440f8d22 0x10de31b81028837))) (q (q (w 0x40a229c6cf0205 0x1afc081436386c6 0x11de30f810288d7 0x40a23fc6290205) (w 0xd6408144838c62 0xd4e1a9810286b3 0x40a24cc53d0205 0xda4081436b86d6)) (q (w 0xd6e1ad810286d3 0x40a1aec35d0205 0xd94081436786ce 0x128e31a810286cb) (w 0x40a257c6d10205 0x1b1c08144cb8a76 0x13ee361810289c3 0x40a28cc6c50205)))) (q (q (q (w 0x1b2c08145238d82 0x149635385f68207 0x9fa299c6a70a8d 0x47c13f411d823a) (w 0x4ce099827e823f 0x9fa08dc11b04fd 0x145413f41218242 0x1ae035827e8a2b)) (q (w 0x9fa0ccc19904fd 0x67413f4197832e 0x1a6034827e833b 0x9fa032c06504fd) (w 0x142c13f418d831a 0x144e289827e8a17 0x9fa0cfc19f04fd 0x4e413f418f831e))) (q (q (w 0x4f609e827e8273 0x9fa09bc13704fd 0x4c40374135826a 0x6ae09881aa80df) (w 0x1212098c1310359 0x56c10287ed144a 0x115417785e30aca 0x186c12e8476835b)) (q (w 0x9fe24184fa84bb 0x2eda29bc3110861 0x142c2b545398fda 0x132c042453b833e) (w 0x72e33381ca8a7b 0x40a2a0c61b09c1 0xc92081c2cf06c6 0x4e11d80130242)))))) (q (q (q (q (q (w 0x13ea2a2c49b0929 0x13bc495454786c6 0x7fe2d281fe8a97 0xfe428682b50fa5) (w 0x4a15ac46d096e 0x10420e5c23b0396 0xcdc05f423b92a6 0x81c1bc86ad0fe2)) (q (w 0x156c41f40bf8d06 0x192432385330a12 0x1e242b880bf0c36 0x7a43f483130722) (w 0x9441ea83b70b3a 0xdd41f682f10362 0xfd452e846f0d32 0x7540a881d5077a))) (q (q (w 0x5462d283d6817f 0xe3a0f4c5d913d5 0x91c09343d78332 0x1362093c40d0106) (w 0x59406942a38546 0x103c11b85ba81a7 0x59621b86670836 0x13661f783590a31)) (q (w 0x24222a7c449105d 0x156e2f184550da6 0xd6e1ae835b0109 0x91641382451431) (w 0x149403d805506b5 0x1d8417c435d851e 0x541ca82fc85f3 0x1424262800d002e)))) (q (q (q (w 0xbf61fc8518802b 0x7f21cac3ef0a8d 0x320a2a3c50d07f2 0xfe429140a18142) (w 0xbb403945618a1a 0xbb60ba849a80e7 0xa604880190051 0x11622bdc943027d)) (q (w 0x322c3f144598936 0xcdc26987e08b0b 0x15ec2a244d38652 0x82406c8c408a8b) (w 0x8e418f40d9859a 0xd64257838c8b13 0x11dc22984fa8b1f 0x16ec2b083cc8b23))) (q (q (w 0x1e2c06a857a8b2b 0x5a424d8421091e 0x19c44fd837b117a 0x15ee1ba801905d2) (w 0x2464288847709f5 0x1e2c3fa839907fe 0x19ac33282b90842 0x1f8c34486a109da)) (q (w 0x139410342b985d2 0x7cc27d87f508ee 0x2e417d85870a22 0xae40ba8b9911de) (w 0x35425b87e90fe2 0x6c33586650cde 0xcc4576832d0652 0x228420e85fd0af6))))) (q (q (q (q (w 0x1a2435084ed091e 0x6417486710fc6 0x10c616401b86ea 0x2f743f4829b0866) (w 0x1e2c3fa8399075e 0x107400d8b9b0842 0x228434486a109da 0xba43f1832d15da)) (q (w 0x6e2bd83750032 0x1ddc0468ba10a5d 0x317c1f384330e9e 0x13bc21040b997ba) (w 0x2be405c87f504de 0x19bc0c1822b1736 0xdd423a801905d2 0x1f84199833705c6))) (q (q (w 0x3562bd801b059a 0x7ce04280870ae9 0x13ec28c84830996 0x19940ba837f0a22) (w 0xdd423a83290cd6 0xcdc06a833305c6 0x6c2bd82cd0fc2 0x158c2ac85188573)) (q (w 0x1a424d813f091e 0x11d419b80d50572 0xca400d82cd0fc2 0x19c433586650af6) (w 0x6e1ba801905d2 0x35616a82d30ed1 0x1f8c09d8b650fc1 0x13bc09e42b981aa)))) (q (q (q (w 0x1f9c1888319001a 0x794128826904be 0xae20f2c0690ce2 0xf14505401b8036) (w 0x18142e78b9084bf 0x203215cc8171046 0xb1415c8a1f0312 0x1e2c1d783990842)) (q (w 0xb2c21f801905d2 0xb1c1ba80f50592 0x229413442b98036 0x10841d7894304a2) (w 0x1e2c41c80f5087e 0xb241ba801905d2 0x1a2400d82b90596 0x17f44fb844a85ab))) (q (q (w 0xb2416382690496 0x250c41c839904a2 0x1e2c1d788170b9e 0xb2c21f84211046) (w 0x6417480f50592 0xb5400d82c706ea 0x7d4266424b8572 0xbb20fac66f076e)) (q (w 0xdd400c82e90306 0xb56125837b0573 0x34288847f09f5 0x208c05c85090a1e) (w 0x1a1c5a9868905c6 0xf441bf82710d42 0x19ac33282d50652 0x10fc27682c5058e))))))) (q (q (q (q (q (q (w 0x6c07a82c90596 0xae41ba801905d2 0x8ac284400d8496 0x19bc006826f09de) (w 0xb24165843f0496 0x64174801b01ea 0x7d421f400d86ea 0x6417482c90596)) (q (w 0x6dc00d80f506ea 0xb1c12584ed001a 0x143428c400d8036 0x2e626587ac8037) (w 0x16420dbc2b30209 0x10dc23b835b02ca 0xf3c4bd803483eb 0x184109424b892e))) (q (q (w 0x149c54883db0c06 0xbc467740618a52 0x1f940b383ed04a2 0x59e07a85df02be) (w 0x22c1bd815f0fc9 0x59c3fa857300c2 0x186c30e86210a52 0xf0c1b883790d62)) (q (w 0x22e12587e90b9a 0x59e25b8a2303f9 0x1f843c880cd0941 0x138426587c08427) (w 0x106c17e87f08497 0x21452e82070996 0x7d4241847f0ae6 0x9be30d86d306b6)))) (q (q (q (w 0x9bc3418a790715 0x18fc22d86d30fea 0x1f82137c4550fd2 0x3343fa832901ca) (w 0xf0c5ba8a0b06f2 0x1f8a072c7e90b9a 0x1f84092883f08a2 0x1b8c33d87711072)) (q (w 0x18ec13780850d7a 0x11bc22d86430c7e 0x1d840398a5d0ad6 0x1e44072862f0c4e) (w 0x1b4c26184c5079a 0x4963f8847b0c36 0x189c3b080730ad1 0x15a2137c6d30c5e))) (q (q (w 0x39215cc6d314fe 0x18ac3c88073021e 0x9bc15c8761034e 0x11ec30d86d3024a) (w 0x186c34188ed0fe2 0x43e032808480e7 0x1622092c11b0641 0x492137c2cf06ca)) (q (w 0x2e3a092c2cf06ce 0x318c3ab42b98646 0xbfa164c2c90596 0xb2416c42cb86d2) (w 0x181c14b84328593 0xdfc138832f0c02 0x60c45e88a11736 0xbb6075811885ab))))) (q (q (q (q (w 0x5e40b583c90865 0xc3402686870d0a 0xa2e14585030d42 0x2120d4c1a914d1) (w 0xa7442d42fd833a 0x9b6136818d033a 0x7d218cc51b0a81 0x11dc326837308b6)) (q (w 0xcb605884528647 0xcbe432811b0109 0x600080030181 0xe28a806b027d) (w 0x138427d83f902c1 0xb1c137406b859e 0xda6235856a82c3 0x13ea1b8c3530a31))) (q (q (w 0xb4c00943c986a6 0x126c26285448027 0xffe1b1835687b7 0xc8a164c2c90fe9) (w 0xd4c1724323895e 0x1764191441d8342 0x18945ba44218566 0x10fe0668a0f0786)) (q (w 0x68415986d3071d 0x67415883848897 0xb361668c41065e 0x1c2a1c2c4cb053d) (w 0x31c02d88d5035a 0x11ae46a8564835b 0xb4426c850d01dd 0x82449a82ff09b6)))) (q (q (q (w 0x1c1f781950ec2 0x7d2077c359095e 0x114c2d2815106e6 0xb3c1b2827e832b) (w 0xa3c1b3808484ff 0xbfe28882ee85a3 0x494137810f027d 0x5840928084821f)) (q (w 0x4c08e876882c3 0xb3c0094367859e 0xe5616783948027 0x15dc1fd870f03a5) (w 0x16642c98b25004a 0x4be1ce85cf025e 0x2354267847f0861 0x15bc26582050a26))) (q (q (w 0x74e28884550ada 0x66c28882ef07b5 0x67c09f43db8936 0x9bc092808500ca) (w 0x20c1c243fb8fc6 0x132c2a98536870b 0xaa42a744cd88fe 0x136e227854e899f)) (q (w 0x2ee29b80bb0a9d 0x1386207847f0ac1 0x34c2b489250355 0x13842a7841b0a12) (w 0xad423684b712aa 0xaa421740d38a1a 0x2ec23f854f090a 0x56c0d582050132)))))) (q (q (q (q (q (w 0x2120d5c2ef08aa 0x143c00a42b586d6 0x297428782f2802b 0x10dc256840304fe) (w 0x14140ee42f3859e 0x1214287849483bb 0xdae26189670892 0x93e102824f0355)) (q (w 0x93c4aa81910ac9 0x11220c8c4c308aa 0x1202127c41b081e 0xe74231812f0a02) (w 0x5861638160825f 0xb2a217c47707ed 0x351c3f242cb8412 0x1206470881288c7))) (q (q (w 0xb3c2b082d10a31 0xe92168c50d07f2 0xb2a1d2c18f0996 0x115c36442cb87de) (w 0x9bc1b6808500ca 0x8521b6c19b024a 0x9440cd806500aa 0x494137808480ab)) (q (w 0x21408d8134824b 0x199406a827f00d2 0x1f8409d87e3024a 0x46e6a380550336) (w 0x1a943f485fd0e61 0x46c281825117ee 0x13240e9411b9a8e 0x351c00241d38336)))) (q (q (q (w 0x4ba08dc2e90236 0x38c13480f70bfa 0x1e540b0819f00ca 0x1e4468f813b04a2) (w 0x31a097c0190f26 0x2fdc35280f70bfa 0x4be174812f0a06 0x30a4326861b0281)) (q (w 0x3dc08c85e308aa 0xb1422681e303c2 0xfbc12881c91a3e 0xba408d81e7025e) (w 0x4ec40d41198a22 0xb44400850b0a26 0x66c02a81d30ad2 0x125c05b84bf0a1a))) (q (q (w 0x11ac398405589c2 0x69439f411b88aa 0x15a42768bf6825f 0x143425f819b00aa) (w 0x200409d881680ab 0xb4402a850317ee 0xba4128811b025e 0x125c05b84bf0a1a)) (q (w 0xb2463c81190a22 0x1546a381c880ab 0x11da02acc7905d2 0xe1401a8539079e) (w 0xe74296411988aa 0x17ac1e341418b9e 0x90c39981cd16fa 0x2afc5ee842905be))))) (q (q (q (q (w 0x20041458233009a 0x4640a0801910a2 0x70a08cc51108ea 0xb14165844704ea) (w 0xb2408c8141000a 0x287c40b411998f2 0x46c150829e82c3 0x144409782d102c2)) (q (w 0x12fc28682c90282 0x46602a82e90232 0x17ac12b81cf0461 0x161c1d083c70112) (w 0x90c0a2871d16fa 0x2afc09583fd0e66 0x8cc026842917ba 0x50430287930516))) (q (q (w 0x30a429c404d8032 0x2261f7820d08ee 0x13b428183a50109 0x17241e786ed0066) (w 0xb2c28884550112 0x1e440f3804d058a 0x640a080f70c0a 0x46416482e900aa)) (q (w 0x234c2b2403398f2 0x12f4302851108aa 0x50407b80330a1a 0xba416480550232) (w 0xc44063403398f2 0xdcc01c404d8322 0x10dc23b85d90efa 0xf6c0194055895a)))) (q (q (q (w 0x46626281ac8113 0x45c5ee8b990559 0x15cc18985470fe2 0x1f8c3f482f303ba) (w 0xb24019813b0232 0x11d42888c790112 0x221c291408985c2 0x157c2ab840f0946)) (q (w 0x123c0868015088e 0xcc26288270856 0x5404482e6802b 0xc243ca401598f2) (w 0x31e400a87910276 0x27440a487948113 0x18143cd85cf0312 0x63c23f85388233))) (q (q (w 0x4ae22a82ef06d6 0x466288849b0232 0x1a140bc816b0eb9 0x1a7c18684b509ee) (w 0x46430286a503ba 0x31e4170808908ea 0x22600a82c90066 0x1e4208cc49b091d)) (q (w 0x54044879315e6 0x58c09d83fa802b 0x1fc2044c00d0936 0x144406980431742) (w 0x5d407a87e90aea 0x10c560412f8112 0x205c2ba851101a6 0xccc195812f0612)))))))) (q (q (q (q (q (q (q (w 0x5d44fd82e306fe 0x6aa097c0f50112 0x144408d8191099a 0x4bc261808904a2) (w 0x11a4296408981ea 0x1a7c34381b51766 0x13a40b0412f8c0a 0xdc23d812f0b9e)) (q (w 0xcc63c82c90112 0x80c03882fe828b 0x11c440783af0efe 0x130c1b58119092a) (w 0x3407a849b028a 0xcc63c8089006e 0x5160ba830c8233 0x14e446a84cb0ac9))) (q (q (w 0x1154288847703fe 0x5242e481f88293 0x4620a4c3d30986 0x540198089028a) (w 0x22841fd408998f2 0x253c3f141198936 0xf0c12e8415072a 0xa6c18985470fe2)) (q (w 0x1444063842f0fd2 0x1f8408c85fd0bfe 0xb24019847b02c6 0x31e40448015001a) (w 0x20041ca8816818f 0x4bc2e485cf08ee 0x46628886051142 0x464288849b0255)))) (q (q (q (w 0x11ec63c82c9018e 0x22400a80f50066 0xbec1038578818f 0xe5427d87e30cce) (w 0x1fa41e6825d094e 0x34c02687f107de 0xdfc19482710a22 0x5d407a87e113f6)) (q (w 0x1dc428404d9a8e 0x54c0a78055093a 0x1a7c0a586810ca6 0xa4c14a829713f6) (w 0x341e6837f1142 0x524288860502ea 0x13428880d308f6 0xcc1648c790112))) (q (q (w 0x56063801501ea 0x3b2019c2cf06e1 0x6841c5404d8a1e 0x226241855a80ab) (w 0x541ad84af0351 0x31c0ae8014818f 0x31e0d78054802b 0x163a00dc3f90035)) (q (w 0x2e625784d90172 0x2972076c1970249 0x48419041198242 0x3b6076810e8257) (w 0x8a087c3630255 0x19c42218125075e 0x4ae00984c704f6 0x17ec032866f0249))))) (q (q (q (q (w 0x6fc41c412f84ca 0x24bc5fa82dc828b 0x1a613480690293 0x53e2a885fd1689) (w 0x5ae28a84ef0a9d 0x1fa409d812b0fc5 0x1e4a095cd4705ce 0xba20bcc7950276)) (q (w 0x351c02541898a7e 0x3b40f280d4831f 0x1a9427681918fc6 0x65e3d48d471142) (w 0x65c3ca83090f21 0x8fc09741979142 0x14542778a5d08fe 0x4ec3f18191059e))) (q (q (w 0x17f4097c25105ce 0x54c2ba4197832e 0x233461a82710337 0x13fc0be8a01115e) (w 0x67c6a38196833f 0x1ea409541979a6a 0x351c097412b9a6a 0x15d2095c12b0bfa)) (q (w 0x9c427f8b511912 0x4be0be837f115e 0x347c1df89411001 0x65c095812f05ce) (w 0x2972095c18f1a6a 0x1454277812f8806 0xb9c09d81910fc6 0x1ea20c8c5c91a8e)))) (q (q (q (w 0x13fc23b8251029e 0x17242e3819102fa 0x34dc1848178829f 0x63c095814f0f22) (w 0x4ae23180150592 0x53e28a84ef0891 0xe0409ec367027a 0x5e603285d90806)) (q (w 0xe8c153823f0279 0x5e42b985c90422 0x4c092826f00ca 0x944170813b0fc6) (w 0xba400680f502c6 0x12a43bc40138032 0x40e1f783630206 0x2f745cd8aed0a39))) (q (q (w 0xf3408187e306f6 0xf4c2e788b7108e 0x40e1e08183001a 0x40c3f4814f1985) (w 0x8342de85bf0cda 0x3d42ec847708c2 0xfbc115801905d2 0xd9c1da80228207)) (q (w 0x43c1ff832114ba 0x34167812506c6 0x117400080fc8047 0xf9c219875b011a) (w 0x2f3c37e871518be 0x2f745cd81a315da 0x8c3f18af906f6 0x1f8408185730b92)))))) (q (q (q (q (q (w 0xb2411581630026 0xba400a8183001a 0x4e231812b0032 0x8e25d8c631839) (w 0xc941b285f9048d 0xb3c08e86730642 0x4960028474821f 0x43a095c6050311)) (q (w 0x25344cb8471086e 0xb1c49782dd039a 0x4ac30288a11026 0x4c00a82c90fca) (w 0x4ae0e18800821f 0x15f209ec4f90369 0x176423b85bb039a 0x5c41e689d1086e))) (q (q (w 0x18140b080230b9e 0x4f4174882709d2 0x54009810f024a 0x228400840238592) (w 0x209c302802316da 0x43c092813d05d2 0x4616480150026 0x11d43f480770205)) (q (w 0x8e01b87910306 0xcd203bc1030f21 0x744343868509fa 0x17242f5869f0d4a) (w 0xf4c3f080770ae6 0x12c23d80370046 0x117c24840238c0a 0x1de23684b90146)))) (q (q (q (w 0x2e6c62f8bdd0a69 0xba40a080f68147 0x13b41cc816e81ef 0x3dc2e781b50a5a) (w 0x102c074888e8207 0x7340ec84d10bd6 0x340e282df07ba 0x3dc081879b1002)) (q (w 0xc0402c82b481ef 0x1bb416585c90db2 0x109c27c83ef058a 0x2284056405985d2) (w 0x52c329803a815b 0xa5c18088090d3e 0x22841bf8329052a 0x1dc0568183117a))) (q (q (w 0x1b7c296403b88ee 0x744343868509fa 0x18142f5869f0d4a 0x16423d803b0b92) (w 0x8c05180f707a6 0xb2408780110c0a 0x1ea008c013002a 0x18143d440239326)) (q (w 0xb2400880130077 0x56c17e4011802a 0xd4c13f838b0a32 0xdba009c453059e) (w 0xc7c035832f0482 0xe2c33287b3033a 0x114c1a982cf0026 0xfbc16640138566))))) (q (q (q (q (w 0xd6a02cc353059e 0x1ae1c3838f033a 0x1eb41ad818d0711 0x114c01d806b0562) (w 0xee1648011002a 0x1de23b82b30329 0x1f8a03dc2cf0791 0x2b600980a39142)) (q (w 0xf5a07bc18d05f9 0x6bc0354103835e 0x1ae01d801108a6 0x26c12985f50689) (w 0xd4c1ad824d0132 0x347c0d7837d071e 0xc7204dc01108a6 0xd4c1c3410f8266))) (q (q (w 0x540358a290fc6 0x44229803b035e 0x1462008c03b0136 0x561fc841b0932) (w 0x181401dc9a70021 0x26e06c80f680d7 0xb242e488850535 0x1ae03582c88267)) (q (w 0x10aa09ec9fd0021 0x10d451c4141904e 0x1ad40658832829f 0x49609287e482b7) (w 0x1ca20b0c2890a49 0x2f5400841719892 0x626527801082f3 0x63e18d82c31575)))) (q (q (q (w 0x64603581790a2d 0x1b4c287844f0139 0x1f8c232812e813b 0x4425b80cb013a) (w 0x1a6a04ec5d900d6 0x1f8c194847906ee 0x1fc41e686b50e82 0x94400885d9013a)) (q (w 0xc7a04ec6d300d6 0xddc62d86650cbe 0x32c3f181930f6a 0x44369806b096e) (w 0x12843558ba48197 0x3341e180e5025f 0x27418980cb0fe2 0x351c3f080110fd2))) (q (q (w 0x351c3c887b100d6 0x29d408d409d80d6 0x1a0c04e84c30ab6 0x1b4c03582510022) (w 0x44c08a852a813b 0x19740a6830f0d62 0x44e18884de8197 0x133a04ec15f0139)) (q (w 0x1ab430d864b0a6e 0x12ac28d855d0a62 0x12dc236867f01d6 0x1f9208ac06b0022) (w 0x1ac6a3811b8b0a 0x35920a6c1690022 0x2e641bf8609012a 0xb242e4837b03ba))))))) (q (q (q (q (q (q (w 0x8e414841958022 0x18740ca8071032f 0xaac10381f70c36 0x1ac3f287e90786) (w 0x5a400882c90ae6 0x99c0358d470fe2 0xe8a0cfc14d0022 0x2354237883f062a)) (q (w 0x116c04c84310176 0x1ac4042861b0a36 0xca41b0835f06f2 0x1a0c08a814d033e) (w 0xc4c2b9806b04a2 0x26600882c90b92 0x186c29b855312f9 0x146c29886ad0a9e))) (q (q (w 0x19fc02680eb0956 0x4403584b708da 0x268c5ee80608177 0x46c3f2817f180e) (w 0x4434187f10fc6 0x34dc16485c90ae6 0x3ae008826700d6 0x1e20a6c1750329)) (q (w 0x11041f1804300c2 0x1d642fe86030c96 0x186c30e814d082a 0x1fa460383c3040e) (w 0x15cc34187f10fca 0xc2416485c90022 0xc4c04c80bb01d6 0x1ac128868308f6)))) (q (q (q (w 0x2172021c01104ce 0x2660748c0109a6 0x8ec53f802d0726 0xb243f2811b022a) (w 0x176400882510d06 0x10c106806b03c6 0x65a05dc4b702d2 0x55c0f9411586be)) (q (w 0xce4269833b11de 0x186c317837900e2 0x2ec08d83cd10d2 0x78c13381690fca) (w 0x44021820d00d6 0x142405340bb813a 0x13625b804d0a9e 0x1f8c2b5883f09b5))) (q (q (w 0x2fbc3f2834b14fe 0x1ab4194851b060e 0x19b4337861b06f2 0x1341e6857910d2) (w 0x11842eb820d0176 0x1ac341804303c6 0x1f92021c011013a 0x13600887e30662)) (q (w 0x11b458f8555091d 0x6e2053c313096e 0xf0c103861d029a 0x15cc34187e50fd2) (w 0x1fc416485c90022 0x29c07583090177 0x44133847b00d6 0xb404c8768814f))))) (q (q (q (q (w 0xd2c3f1841114fe 0x44341806b0fca 0x176412884b7041a 0x210a04cc06b03c6) (w 0xde4194804d1932 0x21a4333866f0c36 0x83404c83cd0af2 0x1ac02180a703c6)) (q (w 0x204a021c011013a 0x27ea026c7fd02b6 0x29e026809987a2 0xf0c10380cd025d) (w 0x3ae41588330ffa 0x1f943f083370e81 0xf3400882670fe2 0x2384026412f8bb2))) (q (q (w 0x1360358d1f0022 0x250c47880f1026d 0x146c4fd81670fa6 0x1f8453f8b3d066e) (w 0x11b425b86830fca 0x3c600882670626 0x3c422c82b9014d 0x44133868300d6)) (q (w 0x35442de40f1896e 0x1f4c30d80c312e6 0x2cf419b851b06f2 0x1a0c3f287e114fe) (w 0x176423684b70022 0x29a078c0f10c5a 0x12dc07884590612 0x29e008826700d6)))) (q (q (q (w 0x3ac00681630175 0xb2423d806b0ae6 0x58a05dc01104ce 0x2ec097804d001a) (w 0x99c0358043014e 0x1212021c011013a 0x130c5e183f10a62 0x1c41048114809b)) (q (w 0x1ac430d851b0ace 0x44341806b06f2 0xe4c0eb81ca80e3 0x7dc183802d01d2) (w 0xd5c02683c10b62 0x268a026c0710652 0x29e3f1811b02da 0x1924399861b04bd))) (q (q (w 0x2f740ee85fd04aa 0x4416489a71732 0x3453f80a7009a 0x99c03582510fca) (w 0x130c22a83d30022 0x15cc33f84970bc6 0x13616483cb0b92 0x11b40268d1f05d9)) (q (w 0x962026c4c300d6 0x1ab40d9852700a2 0x192430d83790b5e 0x164c2fe85ff0c06) (w 0xf3c1f883991232 0x1a0c16485730b92 0x212c19040518022 0x1440f187e4814f)))))) (q (q (q (q (q (w 0x115403582511066 0x13417085e30986 0x3ea05dc09d0086 0xcec2ba80c3011a) (w 0x27ec47782f709a6 0xd2c3f1806b02ea 0xca405340e98022 0x102c0748071023a)) (q (w 0x1f8c53f8411005a 0x1fc4028820d0696 0x13405d800d1a6e 0x99c035825105c2) (w 0x130c22a8011013a 0x32a016c0430bc6 0x120434183410576 0x1ff43f28d1f08b2))) (q (q (w 0x125c261806b08f6 0x4416483cb0ae6 0x135420c86de809b 0x17f434e859307be) (w 0xde430d861d0c92 0x1a0c3f08b3d066e 0x4416485c90ae6 0x27ec15c83d080a3)) (q (w 0x134028c05108b2 0x944341847b0796 0xf4c008826700d6 0x1362f184c308aa) (w 0x204c03583090fc9 0x20cc00887fd0d6a 0x11ec035805080e3 0xc2a028c0110d06)))) (q (q (q (w 0x99c3f887e1066e 0xc2404c8458814f 0x1340388051014e 0x115426185e3005a) (w 0x944133804307a6 0xb6008809d00d6 0x187403088ff133d 0xf0c39285ad028e)) (q (w 0xb242e784c50d06 0x18bc2df40438022 0x9ac10480430bb2 0x129c262882b08fa) (w 0xb2405b8497079a 0x351c170809d05ce 0x1c2a021c02d00d6 0x16c005891f028a))) (q (q (w 0x1ac12880430bc6 0x122a005c02d098a 0x9140a08a2d0aae 0x13143f280810b16) (w 0x3ca021c09d005a 0x10c3f283550282 0x2c01684c50626 0x5041144043813a)) (q (w 0x10c2ec87e51a3e 0x131404e806b04a2 0x29fc11a4043805a 0x1dec173404d8022) (w 0xcdc04540518022 0x4434182e70fe2 0x1762026c04d00a2 0x87c46a82630a86))))) (q (q (q (q (w 0x209c24789430692 0x13468f82450282 0x131403582510086 0x1f92005c00b005a) (w 0x88a021c06b077e 0x172448c81cd13ca 0x259c52e404d8ae6 0xb9c09d87e30806)) (q (w 0x10c1df804d074e 0x27401a83c10732 0x1ac12885e30592 0x2c262805b0e16) (w 0x23bc20a400b805a 0x18841bc402d949e 0x2ccc17440438686 0x42026c0110016))) (q (q (w 0xa3c2ad40519666 0x17a030c15d05f2 0x144005804d0da6 0x112c028800b0fde) (w 0x1460358d46809b 0x2c007804d0fc9 0xb72005c01100a2 0x64c3da400f83de)) (q (w 0x1460bc800a809b 0x432038c1910015 0x1fc425d846d0856 0x351c03680450332) (w 0x1c4008806b0016 0x1c040c06b1a6a 0x206040806b05ea 0x21411c810f04c9)))) (q (q (q (w 0x6340ce829d0f6a 0x104c13c83d8810b 0x4400584510f32 0x2c6405987048117) (w 0x22c2f880c9018a 0x14415d845112c2 0x4400580270d06 0x9601280fc804f)) (q (w 0x440c08549029d 0x2bc07c408b8016 0x351c08c40998166 0x100c04280030272) (w 0xc6a387e28007 0x13c4013803b0bfa 0x2c035818909da 0x7c07d40038102))) (q (q (w 0xf1401080751232 0x44005804500a2 0x246200fc2c90b92 0x7c1cf8041004a) (w 0x197415e82bf0db6 0x1cbc399808b0132 0x1441f5825507ce 0x15cc00880450d06)) (q (w 0x2c27e84f10592 0x865ee82c8803f 0xc010801f0311 0xe038806d0102) (w 0x19409a80b50605 0x1f2c1c187510ed2 0x12c42ec820f1822 0x6bc00885d7041a))))))))) (q (q (q (q (q (q (q (q (w 0xa9200fc06b04da 0x48a012c34d0136 0x10942f480011696 0x63461380c301f2) (w 0x1bfc38b87cb054a 0xfac1fe80870302 0xb8403580510866 0x15cc00880810016)) (q (w 0x13c427e80018592 0x1f8c010804315be 0x4cc03580f5004a 0x9e00880810016) (w 0x153419481690549 0x1ac008851f106a 0x1d6430180010016 0x2b7c0218021004e))) (q (q (w 0x4cc00f80250fc6 0x20400582c901ea 0x1ac69b80110d06 0x1b843f440018006) (w 0x27744b740038fe2 0xc244a18286803f 0xc16d8c2f037a 0x186c0688c250a36)) (q (w 0x1ac089825107ee 0x14400082e90016 0x1ac089816b0022 0xe028800105d2) (w 0x186c3f2895f0fc1 0x14cc03583f71a8e 0x17f400080110016 0x347c03440218076)))) (q (q (q (w 0x17f403587e50f9a 0x9dc1bd40278002 0xcdc41a8c0707ce 0x1ac0138d470fc2) (w 0x17fc01086830016 0xec00882c90c06 0x134c06184248043 0x186c1bc827d0c12)) (q (w 0x1ac3f183f70006 0x180c2ff85fd0a66 0x24416480010696 0x78c00580270022) (w 0xb9a001c02100d6 0x1ac00180419a8e 0xe013802105c2 0x1c0404687d50155))) (q (q (w 0x95457c8b4d091a 0x60c30185ff09e2 0x10e164800b0022 0x2aac579842d0fd1) (w 0x10c2a685510882 0x1ac0488183180e 0x2c299802105c2 0x17fc2fe80110d06)) (q (w 0x41648003004e 0x84170806b0082 0x2a000c03b004e 0x1634000c001027a) (w 0x2e1dd80008007 0x20ec339869914b9 0x44e1825b01aa 0x865ac80008023))))) (q (q (q (q (w 0x1f8c236862d0021 0x11405880210fe2 0x42bf843b01b6 0x126415740118896) (w 0x148c1e685fd0c16 0x16ec15b8cd302a2 0x114c0fa807b02ca 0x1b4008843708ee)) (q (w 0x42bf843b01b6 0x7ac03987648023 0x146c3b08569096e 0x17f463586bd0546) (w 0x141427b89a71766 0x27f436986a109da 0x15fc21d80db0d06 0x305a013c0010016))) (q (q (w 0xadc191864d0882 0x9c23b845303ea 0x15fc21d80db0022 0x337408040118002) (w 0x9e000857f096e 0x4b201dc41d0fc5 0x10443b48437064e 0x10ec4e180bf0846)) (q (w 0x11d43f180010afe 0x3d43f287e10276 0x10e00682dc8083 0x10ec4e181eb0292) (w 0x4402080010afe 0x106c2078a5c8023 0x37410587228083 0xc1408388190f5a)))) (q (q (q (w 0x431684bb0332 0x57c02287f113fa 0x2a028c5070fc2 0x1e44028806988ea) (w 0x24bc08440118022 0x10ec4e181eb07d2 0x44028c0010afe 0x175c04980e68023)) (q (w 0x1b6008806b8002 0x29fc013815508cd 0x15fc1a580570fc6 0x2c3f28791001a) (w 0x11dc070400b8002 0x1400580278002 0x16008806d0fca 0x2005c8b10001))) (q (q (w 0xeb400040118bc2 0x1c61d4800080db 0x2039c1eb0001 0xbc400040758bbe) (w 0x21610b80008103 0x2043c5810001 0x168c000408b8b06 0x24e2ce8000811b)) (q (w 0x204cc3b70001 0x1844000409b8766 0x29e0f68000813b 0x2055c1db0001) (w 0x182c00040af8b3e 0x2d600188ce8167 0x205bc3510001 0x22e400040bb9386)))))) (q (q (q (q (q (w 0x30e1398000817f 0x2062cba90001 0x301400040c99322 0x3461d880008197) (w 0x206dc9490001 0x26dc00040dd83be 0x39e3a3800081c3 0x2074ccb30001)) (q (w 0x298400040f199d6 0x3e61ea800081e7 0x207dc3ed0001 0x12cc00040fd87ea) (w 0x18e03180008203 0x2083c5a90001 0x88400041098d7a 0x23e001808e821f))) (q (q (w 0x2089c57f0001 0x220c000411594a2 0x46e4dc80008233 0x2091c8810001) (w 0xa04000412d888a 0xe00184f2825f 0x2099c4890001 0x10f400041359152)) (q (w 0x4e60c28000826f 0x2082c1050001 0xbc000410b8216 0x4f61de8000805f) (w 0x20a0c1b10001 0x127c000414583aa 0x5261168000828f 0x20a6c2010001)))) (q (q (q (w 0xb5c000414f8376 0x55e531800082a3 0x20adc1f10001 0x554000415d8506) (w 0x58e273800082ab 0x20b3c2990001 0x6dc000416990fa 0x1602880048003)) (q (w 0x134408f849909d5 0x106c277854b0812 0xd4c2c840518886 0x5ae04c816e823f) (w 0x17f4084c0730211 0x47e167811e82db 0x30e06180d704d1 0x1fbc3f0867d0fc5))) (q (q (w 0x5e65ea87ee82eb 0x426084817f800a 0x11cc34c82c70ce5 0x2cc4508787103a) (w 0x44c3418ab9013a 0x17f4316817f000a 0x5b43ac41098212 0x424002821d09f2)) (q (w 0x12c3f2410982fe 0x20720bfc00502db 0xacc03d864714ee 0x10dc002847708a6) (w 0x1f8a0c2c1090bb2 0x61421b8aa9023e 0x1c404641098212 0x23618b808e80e3))))) (q (q (q (q (w 0x2ae2084c0210211 0xe642fe84f914ae 0x5fa057c0af0126 0x44c057411f8212) (w 0x1764039800505d2 0x562084c11f0212 0x5fe084811f94a6 0xd412885b90445)) (q (w 0x514040805b08aa 0x1f9423a80190122 0x5fc00282e90bb2 0x1de03b80358212) (w 0x1f8c1b6812d01a9 0x1f8400c87910286 0xba408987e508ea 0x42401a8077000a))) (q (q (w 0xb941a381e88033 0x6844d385fd0da6 0x18b43f840358212 0x1f8c1a0830b0432) (w 0x176408987e10f22 0x1a4084815f006a 0x1a60e487e4806b 0x1de23b8511026d)) (q (w 0x44c23b85110b29 0x4e40b24091886e 0x24408984770a22 0x4242ec8019006a) (w 0x1459987ee8033 0x42421040198032 0xd423a8076806b 0x30a00cc0190212)))) (q (q (q (w 0x8400c40358102 0xa43f2806b0033 0x9c00c4005800a 0x16c0974005800a) (w 0x1600c800502ba 0x160028af30031 0x19bc01c84ef0265 0x4f407e86610cce)) (q (w 0x66008814501b6 0x4cc24980a70885 0x86c53f80e6804f 0x9a03bc45300d7) (w 0x28a013c10b00da 0x3842fe85f300f6 0x9c28a84ef14ba 0x2b203bc07700d6))) (q (q (w 0x44064806b0bfa 0x6600c80770cc2 0x17f4051875900b1 0x14542778a5d01c2) (w 0x6600c802709da 0x199c33780870071 0x6601080188073 0x51400882a900e1)) (q (w 0x21942a1872680b3 0x643f7406b864a 0x2074196880680e3 0x1c402f84e915e6) (w 0x48403540198032 0x1984333866f0072 0x1640028011015e 0x9400c81af028a))))))) (q (q (q (q (q (q (w 0x1c9c1428324804b 0xeac169832f0562 0x1a6420680110116 0xa141a7405f8242) (w 0x1eb402982230422 0x4402f81270812 0x140908129081a 0x2ac053840880a7)) (q (w 0x2ba029c12900a6 0x59c0088a5d010e 0xdbc124405f80a6 0x31a4146832f064a) (w 0x2af408a406b8d2e 0x29741cd86670d02 0x1da406a811d00d6 0x29c05580530022))) (q (q (w 0x96012801900be 0xd3406c80f71479 0x1ae33380c480bf 0x62012c05f0049) (w 0xe5a012c025038e 0x1004337808b001e 0x2fc33780ae801f 0x64012801100e6)) (q (w 0x28f415980228033 0x664002801100b6 0x9a00cc019000e 0x14c0ba40258936) (w 0x2742b58a5d040a 0x115436988d50166 0x18401281a102b2 0x8400c87b10032)))) (q (q (q (w 0x1fbc04787e08033 0x6424b81490f22 0x28a400f87e280a7 0x19fc3c88177017a) (w 0x52402980190fde 0x14e0398134803f 0x28a440e808d0ff5 0x1e7c594879480bf)) (q (w 0x13a400c805f00e3 0x5c203bc149003e 0x1dc162801100e6 0x236c07f401f803e) (w 0x1fc43f08441019a 0x140368177182e 0x20c5e040778f22 0x32c1c687690262))) (q (q (w 0x1b415984530b82 0x27f41ac83ef0216 0x7c03b8005079e 0x1fc203bc0110032) (w 0x1e4427f84d713fe 0x6400f80770fde 0x1cc2be8052803f 0x13a44a0805e80a7)) (q (w 0x1c400c805300e6 0x7c02984e90032 0x14e0bc8506803f 0x130402d80a50209) (w 0x14e00f815100a6 0x141a008c011029d 0x1c00f80530436 0x600f8001003e))))) (q (q (q (q (w 0x46263806d0021 0x8da00fc001023d 0x19a420784ab00d6 0x105c1ad80150036) (w 0x12bc25e850d07f2 0x38c29e40158002 0x1d8404e806f0ad6 0x64044815901a2)) (q (w 0x422a8061095e 0xf3c000815911aa 0x600f8005002a 0x88a00ac0ef0171) (w 0x984032854300ba 0x3ec0a282690132 0x1415980010102 0x8c04b87b48033))) (q (q (w 0x141598a3d027e 0x138c2a18226803f 0x41c00f819d00ba 0xacc000816b0f02) (w 0x474192401f800a 0x2ac41c836f01aa 0x46c34b86490176 0x29742fe808702ae)) (q (w 0x14542778759013e 0x1f8c159801f09da 0x400180190162 0xe4fe80050fc2) (w 0x17941f28aab030d 0xe6401f826b0f1e 0x2064276851514ba 0x162c2a58491021a)))) (q (q (q (w 0x1fa42e683750332 0x12ec07a846d0002 0x86c00189fd000a 0x1d401a40038d06) (w 0x7e00081af028a 0x1ca2001c0030fdd 0x1da408080bb0cde 0x1fa463787f1031e)) (q (w 0xacc08780010626 0x1fbc001800500ea 0x22c0eb80928007 0xe5ea80028047) (w 0x7a01ac47b003d 0x146c01940198032 0x114c5148b850fc6 0x4f421c401f8f22))) (q (q (w 0x1d40a280630016 0x1fbc22980810002 0xbaa005c0350006 0x604219833d03f6) (w 0x1d6c220843f0582 0x181c1f3815b0e9e 0xcfc5cd8bb30bfa 0x4c3f180a30576)) (q (w 0x43f485cd0f22 0xc3f0800508a6 0x5ec507400b8016 0xfe451387f10caa) (w 0x1fa43c887e1003e 0xc00580050002 0xe3401580f68017 0x114c00080750566)))))) (q (q (q (q (q (w 0x4e005800306b2 0x13640ad851b17f1 0x289c35286810bfa 0x2c009845309fe) (w 0x11fc1ae400b8006 0x1d4159838d0382 0x4e00284530002 0x4c0e084831041)) (q (w 0x114c00080750566 0x1c0058003000a 0x1f2c00c40038016 0x116c03a8103018e) (w 0x121a005c6d300c6 0x146c0fe87ef09ae 0x4e34187910d5a 0x1c3ef815706b9))) (q (q (w 0xe6430d800b0026 0x3ec0a081450eca 0x1d400083130102 0x152003c0050566) (w 0x1b4c33e87e3009a 0x2c3ed87e08017 0x68426e87ef0566 0x33c3f7400b8da6)) (q (w 0x2c35084ed0a06 0xc3f88683000e 0xf9401f80b6800f 0x3ec03183990882) (w 0x5cc583400b8da6 0x84c35580e48027 0x1e443f083c3174a 0x1ec400280010fd2)))) (q (q (q (w 0xc0af80070006 0x2e001800a800f 0xd6c52e845b0a75 0x12bc286801b09c2) (w 0x186c12540198082 0x3346b08b750652 0xec00c87f10786 0x43f485cd095e)) (q (w 0x1402080150fc2 0x1f8c15d81108033 0xcc19485030026 0xfe400d87ef09ae) (w 0x12bc18985470a1a 0x4e00280010fd2 0x84c5ba83290631 0x1fc41e180cd174a))) (q (q (w 0x1f8400580190026 0xacc0a68041002a 0x1fa43c885cd00ea 0xc00384af0002) (w 0x23541b44001800a 0xd6c22d815b0c9a 0x1d452582b3095e 0x400381a7095e)) (q (w 0x2ddc00240018006 0x601080008007 0x3ec128841f013d 0x1403a80f900c6) (w 0x1c0008474800f 0xe2003c0010a66 0x5040a2809312ce 0x12dc0b180750102))))) (q (q (q (q (w 0x4003847508da 0xe6401f83e08017 0x4e00280fb016e 0x173400587f108ea) (w 0x400381550fd2 0x1a41744007800a 0x1e00080070017 0x191c21c807d0a49)) (q (w 0x94407c809b02ae 0x20403180fb028a 0x1f9200ac00500ea 0x5402b80198002) (w 0x45a00dc0010a66 0x37c3f883e11082 0x26404983910ae2 0x51412880230732))) (q (q (w 0xc4c04080fb0282 0x1d40aa87e90b9a 0x2a4403c401f800a 0x1fc41e1802d052e) (w 0x2ecc34f8607019e 0x7c00c8a7f180e 0x1734341847b000e 0x99c00d81550fd2)) (q (w 0x40058001000a 0x1ff40588480800f 0x27f4000807315e6 0x3416c401b800e) (w 0x413380070036 0x2bcc06780ea8037 0x13b42fe80930ae2 0x40398a4f134e)))) (q (q (q (w 0x1c1338075000a 0x6e000801b02aa 0x1cc00d804304cd 0x21200dc001000e) (w 0x19f4240400f801e 0xa417489410ffa 0x1d400780730036 0x3a2003c001000e)) (q (w 0x31e2007c09900a2 0x8c007401b8002 0x51407d80f901e6 0x3e040800700ea) (w 0x4e00285cd0025 0xc4c2a3801f8fe2 0x3c01287e9000e 0x8ac3c8400f800a))) (q (q (w 0x96007801b0047 0x14443f480d3003d 0x3c012800702aa 0x13d43f8400f8002) (w 0x2a403c80e902d2 0x304023816f02d6 0x7401386e90dfa 0x54c27684fd117e)) (q (w 0x8bc5d9803d00ce 0xa5c3f181190296 0xdfc16a83ef052a 0x22f423a80371736) (w 0x11ec003800d0306 0x14000800f0036 0x3600d80230f22 0x194c34386070141)))))))) (q (q (q (q (w 0xf0c20a86a10d4a 0x1fa42a385cd0fe2 0x1c0aa8bb30626 0x14007800d08f6) (w 0x186c28d8002803b 0x93c27d85190786 0x53419485cd0fe2 0x14444fd87e901a6)) (q (w 0xa4c1f7807502aa 0x3400388ef08ea 0x1400e801b001e 0x400587910002) (w 0x1c943fe40038042 0x162c41980450a42 0x48c4158a4f09da 0x1e00080050006))) (q (q (w 0x14cc00380570029 0x103c11e40078002 0x12441c880e908fe 0x12ec07884a50a96) (w 0xc4c04083f908da 0x2e00280030022 0x19bc40b84ef01d9 0x55c049813b194e)) (q (w 0x3ec0a2812b0136 0xc0408011016a 0x1c00587f10026 0x66c46640078032) (w 0xdfc2a8809504e2 0x1c27f817d115e 0x49400140078032 0x84003800b8002)))) (q (q (q (w 0x5140ab80e8800f 0xc00384c5029e 0x1c1f980750016 0x5b4003c0210006) (w 0x12411140018002 0x140a2804f0062 0x16c0a3400d8006 0x101420683b90a4a)) (q (w 0x3e00380050006 0xee4131840702c1 0x16003800501ae 0x1402c80dd002d) (w 0x18c3248511001e 0x40068391044a 0x1d40a2825101f6 0xe42000c0070102))) (q (q (w 0x94407d802f0316 0x2c000800300ea 0xe003807e8003 0x1c07d822500c5) (w 0x400480030a22 0x2c00380190096 0x42 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z942 u3 3) u20 20),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z328 71),Z4152,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z579,(R Z1390 u92 92),(R u62 Z2346 62),Z3425⟩,⟨Z776,Z1641,(R u121 Z2519 121),Z3922⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1933 101),Z2824⟩,⟨(R u71 Z368 71),(R u120 (R u84 Z1215 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z635,(R Z1496 u94 94),Z2388,Z3545⟩,⟨Z800,Z1729,(R Z2592 u122 122),Z3952⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,Z1060,Z2011,(R u120 Z2894 120)⟩,⟨(R Z465 u26 26),(R u57 Z1253 57),Z2258,Z3258⟩,⟨Z705,Z1566,Z2430,Z3689⟩,⟨(R u65 Z843 65),Z1765,Z2644,Z3974⟩⟩,⟨⟨⟨Z284,Z4118,Z284,Z284⟩,(R Z1124 u94 94),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨Z526,Z1341,(R u101 Z2307 101),Z3324⟩,⟨(R u71 Z746 71),Z1591,Z2479,Z3824⟩,⟨Z899,(R (R Z1842 u44 44) u164 164),(R u84 Z2689 84),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z948 84),(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨(R u7 Z336 7),(R u71 Z1171 71),Z2145,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z596 u74 74) u92 92),Z1447,Z2356,Z3449⟩,⟨Z780,(R (R Z1655 u92 92) u94 94),(R u121 Z2532 121),Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),(R u120 Z2834 120)⟩,⟨Z387,(R u120 (R u84 Z1221 84) 120),Z2214,Z3226⟩,⟨Z644,Z1553,Z2401,Z3610⟩,⟨Z804,Z1750,Z2607,Z3961⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R Z1073 u69 69),(R Z2034 u56 56),(R u120 Z2908 120)⟩,⟨Z499,(R u121 Z1270 121),Z2267,Z3262⟩,⟨(R u7 Z714 7),Z1572,Z2439,Z3703⟩,⟨(R u65 Z856 65),(R (R Z1791 u3 3) u33 33),(R u60 Z2649 60),Z4000⟩⟩,⟨⟨⟨Z290,Z4131,Z290,Z290⟩,(R Z1128 u94 94),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨Z535,Z1358,(R u101 Z2320 101),Z3353⟩,⟨Z758,Z1597,Z2484,Z3868⟩,⟨(R u84 Z904 84),Z1846,(R u37 Z2706 37),(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1905,(R u120 Z2791 120)⟩,⟨(R u7 Z342 7),Z1177,(R (R Z2167 u74 74) u122 122),(R u121 Z3142 121)⟩,⟨Z602,(R (R Z1471 u30 30) u157 157),Z2368,Z3496⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),Z2560,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),(R u120 Z2841 120)⟩,⟨(R u1 Z398 1),(R u84 Z1225 84),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z652,Z1557,Z2409,Z3644⟩,⟨Z811,Z1754,(R (R Z2618 u59 59) u179 179),Z3965⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,Z1083,Z2052,(R u57 Z2923 57)⟩,⟨Z512,(R u121 Z1277 121),(R Z2274 u124 124),Z3300⟩,⟨(R u7 Z723 7),Z1582,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨Z883,Z1817,(R u120 Z2674 120),Z4005⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4135,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨Z544,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2332 62),Z3384⟩,⟨Z768,Z1604,Z2488,(R Z3904 u26 26)⟩,⟨Z908,Z1865,(R u37 Z2716 37),(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4054,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1002 84),(R u37 Z1910 37),(R Z2804 u126 126)⟩,⟨(R u71 Z362 71),(R (R Z1205 u20 20) u56 56),Z2185,(R u121 Z3150 121)⟩,⟨Z626,Z1490,(R Z2380 u126 126),Z3506⟩,⟨Z796,Z1712,(R (R Z2567 u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z2858⟩,⟨Z441,Z1235,Z2251,Z3251⟩,⟨(R (R Z701 u74 74) u94 94),Z1562,Z2415,Z3665⟩,⟨(R u1 Z825 1),Z1760,Z2639,Z3970⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4113,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1101 u30 30) u150 150),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨Z520,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),(R u37 Z2284 37),Z3319⟩,⟨(R u71 Z739 71),Z1586,Z2468,Z3810⟩,⟨(R u84 Z892 84),Z1831,(R u120 (R u84 Z2680 84) 120),Z4010⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4142,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),Z2112,(R u121 Z3038 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1384,(R u62 Z2341 62),Z3390⟩,⟨Z772,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3914⟩,⟨Z932,Z1870,(R u101 Z2745 101),(R Z4033 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4039,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z944 84),(R u101 Z1890 101),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z330 71),Z4153,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z581,(R Z1391 u92 92),(R u62 Z2348 62),Z3427⟩,⟨Z777,Z1642,(R u121 Z2523 121),Z3924⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4059,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1019 84),(R u101 Z1934 101),(R Z2829 u56 56)⟩,⟨(R u71 Z369 71),(R u120 Z1217 120),Z2201,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z637,(R Z1497 u94 94),Z2389,Z3548⟩,⟨Z801,(R Z1734 u33 33),(R Z2593 u122 122),Z3953⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1062,Z2022,(R u120 Z2895 120)⟩,⟨Z493,(R u57 Z1254 57),Z2260,Z3259⟩,⟨(R u7 Z707 7),Z1568,Z2432,Z3696⟩,⟨(R u65 Z845 65),Z1773,Z2645,Z3975⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,Z1125,(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨Z529,Z1352,(R u101 Z2311 101),Z3327⟩,⟨(R u71 Z748 71),Z1592,Z2480,Z3825⟩,⟨(R u84 Z901 84),(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2692 84) 120),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z950 84),(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨(R u7 Z339 7),(R u71 Z1172 71),Z2154,(R u57 Z3116 57)⟩,⟨(R Z597 u92 92),(R (R Z1468 u30 30) u157 157),Z2359,Z3469⟩,⟨Z785,(R Z1656 u94 94),Z2537,Z3938⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u101 Z1939 101),(R u120 Z2836 120)⟩,⟨(R u1 Z389 1),Z1222,Z2217,Z3231⟩,⟨(R Z647 u69 69),Z1554,Z2404,Z3613⟩,⟨Z805,Z1751,Z2613,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4102,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1075 u69 69),Z2048,(R u120 Z2909 120)⟩,⟨Z500,(R u121 Z1271 121),(R Z2270 u124 124),Z3263⟩,⟨(R u7 Z716 7),Z1579,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨Z859,Z1799,Z2650,Z4001⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,Z1129,(R Z2086 u33 33),(R u121 Z2941 121)⟩,⟨Z538,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,Z3372⟩,⟨Z761,Z1598,Z2485,Z3896⟩,⟨(R u84 Z905 84),Z1848,(R u37 Z2710 37),(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z997 84),(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨(R u7 Z343 7),Z1182,(R (R Z2168 u74 74) u122 122),(R u121 Z3143 121)⟩,⟨Z605,(R Z1473 u157 157),Z2370,Z3500⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1971 7) 37),Z2843⟩,⟨(R u1 Z402 1),(R u120 (R u84 Z1226 84) 120),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z680,Z1558,Z2411,Z3645⟩,⟨(R u1 Z814 1),Z1755,(R (R Z2619 u59 59) u179 179),Z3967⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4107,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1089,(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨(R Z514 u3 3),(R u121 Z1279 121),Z2276,(R u120 Z3310 120)⟩,⟨(R u7 Z725 7),Z1583,Z2463,Z3756⟩,⟨(R (R Z885 u20 20) u26 26),Z1818,Z2676,Z4006⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4139,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z545,Z1378,Z2333,Z3385⟩,⟨Z769,Z1605,(R u57 Z2490 57),Z3906⟩,⟨Z909,Z1867,(R u101 Z2729 101),(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,(R u84 Z1008 84),(R u37 Z1911 37),Z2806⟩,⟨(R u71 Z365 71),(R u84 Z1209 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 Z3166 62)⟩,⟨Z628,Z1493,Z2382,Z3522⟩,⟨Z797,Z1724,(R Z2588 u122 122),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R u120 Z2888 120)⟩,⟨Z444,(R u57 Z1248 57),Z2253,Z3252⟩,⟨(R Z702 u94 94),Z1563,Z2418,Z3666⟩,⟨(R u1 Z827 1),Z1761,Z2641,Z3971⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4114,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1108,(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨Z522,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u37 Z2287 37),Z3321⟩,⟨(R u71 Z740 71),Z1588,Z2469,Z3820⟩,⟨(R u84 Z894 84),Z1834,(R u84 Z2683 84),Z4011⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4146,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),Z2117,(R u121 Z3039 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1386,Z2342,Z3413⟩,⟨Z773,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3916⟩,⟨Z935,(R u37 Z1873 37),Z2748,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4040,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z945 84),(R u101 Z1891 101),(R u62 Z2771 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4157,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R (R Z593 u74 74) u92 92),(R Z1392 u92 92),(R u62 Z2349 62),Z3445⟩,⟨Z778,(R (R Z1653 u92 92) u94 94),(R u121 Z2525 121),Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),(R Z2830 u56 56)⟩,⟨(R u71 Z370 71),(R u84 Z1219 84),Z2203,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z638,(R Z1498 u94 94),Z2392,Z3550⟩,⟨Z802,(R Z1735 u33 33),Z2594,Z3954⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4090,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1064,Z2026,(R u120 Z2906 120)⟩,⟨Z496,(R u121 Z1265 121),Z2262,Z3260⟩,⟨(R u7 Z710 7),Z1569,Z2434,Z3699⟩,⟨(R u65 Z847 65),(R (R Z1787 u3 3) u33 33),Z2646,Z3979⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,(R Z1126 u94 94),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨Z531,Z1353,(R u101 Z2313 101),Z3328⟩,⟨(R u71 Z749 71),Z1594,Z2482,Z3854⟩,⟨(R u84 Z902 84),(R (R Z1844 u44 44) u164 164),Z2700,(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z952 84),(R u101 Z1901 101),(R u120 Z2783 120)⟩,⟨(R u7 Z340 7),(R u71 Z1174 71),(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨(R (R Z598 u74 74) u92 92),(R (R Z1469 u30 30) u157 157),Z2362,Z3472⟩,⟨Z787,(R Z1657 u92 92),Z2541,Z3939⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1025,(R u101 Z1940 101),(R u120 Z2837 120)⟩,⟨(R u1 Z395 1),(R u120 Z1223 120),Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z649 u69 69),Z1555,Z2406,Z3632⟩,⟨Z806,Z1752,(R (R Z2615 u59 59) u179 179),Z3963⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,Z1076,(R u120 Z2049 120),(R u120 Z2910 120)⟩,⟨Z503,(R u121 Z1274 121),(R Z2272 u124 124),(R u120 Z3298 120)⟩,⟨(R u7 Z720 7),Z1580,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3750⟩,⟨Z864,Z1813,(R u60 Z2655 60),Z4002⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨Z540,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3380⟩,⟨Z764,Z1600,Z2486,Z3898⟩,⟨(R u84 Z906 84),Z1855,(R u37 Z2712 37),(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z999 84),(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨(R u7 Z344 7),Z1184,(R (R Z2169 u74 74) u122 122),(R u121 Z3144 121)⟩,⟨Z609,Z1487,Z2373,Z3501⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4072,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),Z2847⟩,⟨(R u65 Z424 65),(R u120 (R u84 Z1227 84) 120),Z2222,Z3245⟩,⟨(R (R Z699 u74 74) u94 94),Z1559,Z2412,Z3661⟩,⟨(R u1 Z819 1),Z1756,(R (R Z2620 u59 59) u179 179),Z3968⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4108,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨(R Z515 u3 3),(R u121 Z1280 121),(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z728 u143 143),Z1584,Z2464,Z3757⟩,⟨(R (R Z890 u20 20) u26 26),Z1819,(R u84 Z2677 84),Z4008⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨Z546,Z1379,(R u62 Z2335 62),Z3386⟩,⟨Z770,Z1606,(R u57 Z2493 57),Z3908⟩,⟨Z910,Z1868,(R u101 Z2736 101),(R Z4028 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1009 84),(R u37 Z1913 37),Z2817⟩,⟨(R u71 Z366 71),Z1210,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z631,(R Z1494 u94 94),Z2383,Z3524⟩,⟨Z798,Z1726,(R Z2589 u122 122),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R u120 Z2890 120)⟩,⟨Z453,(R u57 Z1250 57),Z2254,Z3253⟩,⟨(R (R Z703 u74 74) u94 94),Z1564,Z2420,Z3668⟩,⟨(R Z833 u145 145),Z1762,Z2642,Z3972⟩⟩,⟨⟨⟨Z189,Z4115,Z189,Z189⟩,Z1121,Z2059,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z523,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u37 Z2290 37),Z3322⟩,⟨(R u71 Z742 71),Z1589,Z2470,Z3821⟩,⟨Z895,(R (R Z1839 u44 44) u164 164),(R u120 Z2685 120),Z4012⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4147,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1158 71),Z2124,(R u121 Z3040 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1388 u92 92),(R u62 Z2343 62),Z3415⟩,⟨Z774,(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2511 u33 33),Z3919⟩,⟨(R (R Z938 u3 3) u20 20),(R u37 Z1879 37),Z2753,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z947 84),(R u101 Z1892 101),(R u62 Z2773 62)⟩,⟨Z334,(R u71 Z1169 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z595 u74 74) u92 92),Z1393,Z2351,Z3446⟩,⟨Z779,(R (R Z1654 u92 92) u94 94),(R u121 Z2529 121),Z3928⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),(R u120 Z2833 120)⟩,⟨Z386,(R u84 Z1220 84),Z2207,Z3211⟩,⟨Z641,Z1499,Z2394,Z3608⟩,⟨Z803,Z1749,Z2606,Z3959⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4092,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1072 u69 69),Z2029,(R u120 Z2907 120)⟩,⟨Z497,(R u121 Z1268 121),Z2264,Z3261⟩,⟨(R u7 Z713 7),Z1571,Z2435,Z3701⟩,⟨(R u65 Z849 65),(R (R Z1788 u3 3) u33 33),Z2647,(R Z3999 u26 26)⟩⟩,⟨⟨⟨Z288,Z4130,Z288,Z288⟩,(R Z1127 u94 94),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨Z532,Z1355,(R u101 Z2317 101),Z3351⟩,⟨(R u71 Z751 71),Z1595,Z2483,Z3866⟩,⟨(R u84 Z903 84),Z1845,(R u37 Z2703 37),(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨(R u7 Z341 7),(R u71 Z1175 71),(R (R Z2166 u74 74) u122 122),(R u57 Z3118 57)⟩,⟨Z599,(R (R Z1470 u30 30) u157 157),Z2366,Z3488⟩,⟨Z788,(R (R Z1658 u92 92) u94 94),Z2548,Z3941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1028,Z1957,(R u120 Z2839 120)⟩,⟨(R u1 Z396 1),(R u120 Z1224 120),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z651 u69 69),Z1556,Z2408,Z3635⟩,⟨Z808,Z1753,(R (R Z2616 u59 59) u179 179),Z3964⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4105,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1080,(R u120 Z2051 120),(R u120 Z2911 120)⟩,⟨Z509,(R u121 Z1276 121),(R Z2273 u124 124),(R u120 Z3299 120)⟩,⟨(R u7 Z722 7),Z1581,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨Z871,Z1814,(R u60 Z2661 60),Z4004⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨Z541,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3382⟩,⟨Z765,Z1603,Z2487,Z3902⟩,⟨Z907,Z1858,(R u37 Z2714 37),(R Z4025 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4053,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1000 84),(R u37 Z1908 37),Z2798⟩,⟨(R u71 Z361 71),Z1196,Z2170,(R u121 Z3149 121)⟩,⟨(R Z621 u5 5),Z1489,(R Z2376 u126 126),Z3505⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨(R Z436 u74 74),(R u120 Z1228 120),Z2250,Z3246⟩,⟨(R Z700 u74 74),Z1560,Z2414,Z3663⟩,⟨(R u1 Z823 1),Z1758,Z2636,Z3969⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,(R (R Z1100 u30 30) u150 150),Z2055,(R u57 Z2926 57)⟩,⟨(R Z519 u3 3),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2281 37),Z3318⟩,⟨(R u71 Z736 71),Z1585,Z2465,Z3767⟩,⟨(R u84 Z891 84),Z1822,(R u120 Z2679 120),Z4009⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4141,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨Z547,Z1381,(R u62 Z2339 62),Z3388⟩,⟨Z771,Z1614,(R u57 Z2497 57),Z3910⟩,⟨Z917,Z1869,(R u101 Z2742 101),(R Z4029 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),Z2821⟩,⟨(R u71 Z367 71),(R u84 Z1213 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z632,(R Z1495 u94 94),Z2385,Z3525⟩,⟨Z799,Z1728,(R Z2591 u122 122),Z3951⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u120 Z2891 120)⟩,⟨Z455,(R u57 Z1251 57),Z2256,Z3257⟩,⟨(R (R Z704 u74 74) u94 94),Z1565,Z2427,Z3670⟩,⟨(R u65 Z840 65),Z1763,Z2643,Z3973⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4116,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1123 u94 94),Z2064,(R u121 Z2935 121)⟩,⟨Z525,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),(R u101 Z2304 101),Z3323⟩,⟨(R u71 Z745 71),Z1590,Z2477,Z3823⟩,⟨Z897,(R (R Z1840 u44 44) u164 164),(R u120 (R u84 Z2686 84) 120),Z4016⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4148,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),Z2135,(R u121 Z3041 121)⟩,⟨Z577,(R Z1389 u92 92),(R u62 Z2345 62),Z3417⟩,⟨Z775,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3920⟩,⟨(R (R Z940 u3 3) u20 20),(R u37 Z1880 37),(R u62 Z2758 62),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
