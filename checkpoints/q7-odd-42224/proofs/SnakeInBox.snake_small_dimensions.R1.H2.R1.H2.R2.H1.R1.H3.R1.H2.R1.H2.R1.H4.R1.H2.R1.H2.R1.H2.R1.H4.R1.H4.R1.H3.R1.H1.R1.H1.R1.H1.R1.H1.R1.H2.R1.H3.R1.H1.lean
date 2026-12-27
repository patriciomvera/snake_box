import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 131953475846196) (lf 141839281831940) (lf 141839281831940)) (lf 100617059377319) (lf 15705260236) (lf 132507192107217)) (node (lf 1204243) (lf 11879702695) (lf 6241869851) (lf 140754468946140)) (node (lf 87971199107220) (lf 11363464594523139899412) (lf 9445746397716005126304) (lf 3326251)) (node (lf 88521223381137) (lf 4362592315) (lf 15906726115) (lf 3457381))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 3288670245) (lf 1712209) (lf 1007667)) (node (lf 46731190542357) (lf 26941055115281) (lf 53332555767885) (lf 141304157438144)) (node (lf 981871590655615122) (lf 1107989974220062870) (lf 57731139264581) (lf 3440955)) (node (lf 11476967587) (lf 864796144299262110) (lf 68726792429645) (lf 3457393))) (node (node (lf 756688309946753156) (lf 32438613270563) (lf 1522266157712302098) (lf 2023543)) (node (lf 99516071190661) (lf 106114751766697) (lf 123709890863261) (lf 3547567)) (node (lf 4228128799) (lf 94905178124558541550600218) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 55528894341157) (lf 1153027620231053472) (lf 139104127590605) (lf 3539325))) (node (node (lf 148437157003280) (lf 90673421238059478307651620) (lf 120960574963860) (lf 8255135803)) (node (lf 100615582834835) (lf 3557187603) (lf 15101321375) (lf 3522841)) (node (lf 1318945) (lf 33539064504349) (lf 62129454243881) (lf 3391829)) (node (lf 125906229502117) (lf 1026937276964839556) (lf 132507192090855) (lf 100066832859176)))) (node (node (node (node (lf 10872832132) (lf 116560447045686) (lf 10872832132) (lf 10872832132)) (lf 127005338427555) (lf 7315497029) (lf 9445818464107210014928)) (node (lf 10403094675) (lf 12819226795) (lf 14832853203) (lf 1720442135784570974)) (node (lf 1269787) (lf 99517749035156) (lf 6913040483) (lf 3522863)) (node (lf 123708011454621) (lf 4228341815) (lf 16040943787) (lf 3408231))) (node (node (node (lf 13745036271621) (lf 1867876) (lf 13745036271621) (lf 13745036271621)) (lf 89464347790445215167578120) (lf 1513262256791060496) (lf 13651140118577370775602)) (node (lf 29139004465157) (lf 62125695672337) (lf 68725718556701) (lf 3227907)) (node (lf 18143888236565) (lf 3691421721) (lf 13134550210374361710628) (lf 3375425)) (node (lf 12013854883) (lf 4362592317) (lf 132507057873125) (lf 3391859))) (node (node (lf 24740957888517) (lf 10994736881380318601250) (lf 1794259) (lf 2023655)) (node (lf 117108525670533) (lf 132504104607917) (lf 139103053717661) (lf 3244301)) (node (lf 6375858207) (lf 102816351084699) (lf 131407143526567) (lf 3293515)) (node (lf 99517145063587) (lf 55530505150469) (lf 8855504637150434525356) (lf 3441023))) (node (node (lf 11678236816) (lf 130304007577765) (lf 14161600663) (lf 16846250171)) (node (lf 12282175639) (lf 3959840787) (lf 53332690051153) (lf 3391773)) (node (lf 53330676293663) (lf 68723570860061) (lf 128108608659625) (lf 3342681)) (node (lf 8412490009117514285188) (lf 13356277897) (lf 131957436268718) (lf 131952670539816)))) (node (node (node (node (lf 9463472261) (lf 1490998) (lf 9463472261) (lf 9463472261)) (lf 1035923583082487970) (lf 15906513101) (lf 9445818464106941382832)) (node (lf 7748434236364146507923) (lf 16040583343) (lf 16846151899) (lf 1720439936224313406)) (node (lf 50029859659795) (lf 93696104730988573316399126) (lf 15504023779) (lf 3375413)) (node (lf 123708011454609) (lf 4228309023) (lf 68726792478821) (lf 3359083))) (node (node (node (lf 9731907717) (lf 2064508) (lf 9731907717) (lf 9731907717)) (lf 792726454291169416) (lf 132506252353741) (lf 2023603)) (node (lf 99516071190675) (lf 91882494649641645491191848) (lf 123709890977949) (lf 3326211)) (node (lf 85837127663781805736230924) (lf 4362510377) (lf 125909316706469) (lf 3522881)) (node (lf 24741763391523) (lf 11806208975238779502624) (lf 130307900350637) (lf 3187075))) (node (node (lf 95117487743109) (lf 102816082649251) (lf 48933972369477) (lf 1024123)) (node (lf 7822230220957885309074) (lf 132503030800529) (lf 9298154428528259072156) (lf 3244303)) (node (lf 14966595743) (lf 1126004372998078618) (lf 9076870068535266394278) (lf 3244369)) (node (lf 125906229436579) (lf 14295867589) (lf 7584211051) (lf 1245208))) (node (node (lf 82209907429036952849055752) (lf 1062946280693907596) (lf 135254024700054) (lf 1711436586065690684)) (node (lf 819742003801809042) (lf 12148170899) (lf 12986944728738600517664) (lf 3457315)) (node (lf 35736342732817) (lf 68723839311917) (lf 16175145189) (lf 3375457)) (node (lf 56627600613411) (lf 1044949476048404616) (lf 62129856716849) (lf 105564659515436)))) (node (node (node (node (lf 10000375941) (lf 126456722931776) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 15906611405) (lf 974931)) (node (lf 46730922074131) (lf 35737416622125) (lf 53332555817045) (lf 141304224555201)) (node (lf 102814874558611) (lf 855784546461073558) (lf 15504007331) (lf 3522869)) (node (lf 2617548835) (lf 106115691372719) (lf 62129722662989) (lf 3342703))) (node (node (lf 92919001391241) (lf 1044931881915957384) (lf 1080987069898653840) (lf 1859795)) (node (lf 117110136283283) (lf 132503030849709) (lf 123709890928845) (lf 3482023)) (node (lf 720662262378037388) (lf 1531963) (lf 1062975421309026468) (lf 3211591)) (node (lf 29140078370853) (lf 106115624206496) (lf 132507057823917) (lf 3416479))) (node (node (lf 95118293049477) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 1007723)) (node (lf 1237015) (lf 1466419) (lf 6376087583) (lf 3358995)) (node (lf 12819095703) (lf 35738222026797) (lf 9076870067985174806694) (lf 3227987)) (node (lf 99517145063557) (lf 14295801989) (lf 7449960551) (lf 102265050841116))) (node (node (lf 11879456905) (lf 7449485359) (lf 189122443157528) (lf 141304224768237)) (node (lf 84628054144109948558278664) (lf 12550824099) (lf 123709890896033) (lf 3424553)) (node (lf 106113677910173) (lf 68723570810909) (lf 1925227) (lf 3539297)) (node (lf 56628540203047) (lf 181426532859980) (lf 13577312605488242360368) (lf 102266661453876))))) (node (node (node (node (node (lf 1204357) (lf 1474612) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 5436448837) (lf 132507192107185)) (node (lf 1812127763) (lf 12819243183) (lf 6107586587) (lf 139105000063196)) (node (lf 84122707067016) (lf 12148162724) (lf 1153045214564843680) (lf 3440941)) (node (lf 106113677893785) (lf 4362592311) (lf 16846266603) (lf 3506533))) (node (node (node (lf 13221798021) (lf 1835104) (lf 13221798021) (lf 13221798021)) (lf 7046766629) (lf 62128917192781) (lf 811091)) (node (lf 29138736029701) (lf 62125695672361) (lf 68725987057749) (lf 141303352131776)) (node (lf 981886983952629915) (lf 9076653868811560468630) (lf 59930430971973) (lf 3522875)) (node (lf 12013838499) (lf 864796144030826654) (lf 68726792429613) (lf 3482023))) (node (node (lf 1155085) (lf 58826892337187) (lf 1745107) (lf 974951)) (node (lf 117108257235077) (lf 97318390276241) (lf 139103322218653) (lf 3178761)) (node (lf 6375612447) (lf 94905178115550791936065562) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 55528357404677) (lf 140750441808032) (lf 139104127590573) (lf 3359103))) (node (node (lf 1302673) (lf 90673421238059478307602444) (lf 117112082825364) (lf 16980599019)) (node (lf 10268893331) (lf 3959873587) (lf 14967070879) (lf 3195163)) (node (lf 18144022470681) (lf 68723570860085) (lf 62129454227497) (lf 3424597)) (node (lf 125905692565637) (lf 1630279) (lf 132507192090799) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 5167947789) (lf 9445818464107210014896)) (node (lf 12013707411) (lf 16040452267) (lf 16846135515) (lf 1720442135784570942)) (node (lf 32437673631771) (lf 12148048020) (lf 7181475939) (lf 3178801)) (node (lf 106113677861009) (lf 4228341807) (lf 9224444023324234498218) (lf 3424615))) (node (node (node (lf 1188972292932182020) (lf 131956831289446) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 97318121824421) (lf 1513271052884082704) (lf 2056439)) (node (lf 46731190509573) (lf 62126769446953) (lf 68725718491165) (lf 3252619)) (node (lf 18143888236557) (lf 4362526761) (lf 13134568224772871192612) (lf 3408193)) (node (lf 15235080355) (lf 4362592305) (lf 139104396091627) (lf 3424627))) (node (node (lf 42334217805837) (lf 102816082665643) (lf 1728659) (lf 16577781943)) (node (lf 117110136348821) (lf 132503030833297) (lf 139103053652125) (lf 3326221)) (node (lf 10805829787) (lf 138001260044443) (lf 135805726941351) (lf 3342667)) (node (lf 125905424130211) (lf 55531042021381) (lf 9298240007368015970476) (lf 3473791))) (node (node (lf 1187857) (lf 130303739076749) (lf 135254830104774) (lf 16846119099)) (node (lf 100615985488019) (lf 12282405043) (lf 53332690018385) (lf 3440925)) (node (lf 18143888220177) (lf 35738221977629) (lf 16175145191) (lf 3359067)) (node (lf 8412526037914533249156) (lf 15637995657) (lf 131957436235950) (lf 1376296)))) (node (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 1035927981531660455) (lf 14832738501) (lf 9445818463007429755056)) (node (lf 1220629) (lf 8781505959783715651750) (lf 14967070875) (lf 14093861976347205419070)) (node (lf 10404368998033204142098) (lf 100617327796375) (lf 15772459235) (lf 3424565)) (node (lf 8264866511433774596240) (lf 106115691405495) (lf 59930565189677) (lf 3539307))) (node (node (lf 92919001325701) (lf 1044931881915957412) (lf 16175079633) (lf 2056419)) (node (lf 117108257235091) (lf 91882494582086001678942224) (lf 139103053766869) (lf 3350935)) (node (lf 88521223397525) (lf 4362510361) (lf 1062977070778040516) (lf 3547567)) (node (lf 55528088969251) (lf 141300197744817) (lf 139104127639725) (lf 3219847))) (node (node (lf 95118293082253) (lf 129205167055019) (lf 46734814781461) (lf 8389615723)) (node (lf 7822230218758660702340) (lf 132504104607889) (lf 1826911) (lf 3293455)) (node (lf 10671579287) (lf 1126004372998013082) (lf 8781695141208057757862) (lf 3293521)) (node (lf 99517413531813) (lf 15369609413) (lf 7584211047) (lf 92369446043676))) (node (node (lf 9731940489) (lf 1062944631225090188) (lf 135254830006422) (lf 1711436586065559612)) (node (lf 1253401) (lf 12550856883) (lf 12986944728738600452128) (lf 3211559)) (node (lf 53328528777233) (lf 68723839311901) (lf 132506789388457) (lf 3408225)) (node (lf 56628003282983) (lf 127556637982856) (lf 62129722499121) (lf 131952938975276)))) (node (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 3288670247) (lf 14832738445) (lf 974899)) (node (lf 46731190509587) (lf 62125695688749) (lf 68725987057755) (lf 141303419248833)) (node (lf 120409073885339) (lf 1107989974220161190) (lf 15772442787) (lf 3359031)) (node (lf 2886000675) (lf 106115691372703) (lf 62129722662957) (lf 3375473))) (node (node (lf 10268844169) (lf 1044931881915941000) (lf 1728595) (lf 1859763)) (node (lf 86321931657349) (lf 106114751783081) (lf 139103322218709) (lf 3490053)) (node (lf 990879889489084564) (lf 94902964506261946789871642) (lf 1062977070777794724) (lf 3227975)) (node (lf 55528357437477) (lf 140750441922736) (lf 139104396091597) (lf 3441021))) (node (node (lf 112711552966797) (lf 1417261) (lf 12544200349672429617172) (lf 1007707)) (node (lf 30238247673875) (lf 3691421747) (lf 1576312652513886238) (lf 3211543)) (node (lf 14966579351) (lf 35738222026781) (lf 1908841) (lf 3277139)) (node (lf 125906229469349) (lf 15369543813) (lf 7449960495) (lf 1277980))) (node (node (lf 11879587985) (lf 7449468971) (lf 1794139) (lf 141304224653533)) (node (lf 88520954929301) (lf 12550824083) (lf 141302345474209) (lf 3162411)) (node (lf 106113677910169) (lf 68723570745373) (lf 7449960491) (lf 3375461)) (node (lf 10846928735012546469922) (lf 1794253) (lf 13577312604388730732592) (lf 105565196386356))))) (node (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 6241787981) (lf 141303419363537)) (node (lf 82814444134824463330082835) (lf 16040468655) (lf 104576584825608357357961242) (lf 140754468831452)) (node (lf 87971199107208) (lf 12148162708) (lf 1153045214430625952) (lf 3457325)) (node (lf 123705863938201) (lf 4362592303) (lf 15906726059) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7046832169) (lf 53331750395921) (lf 811059)) (node (lf 46730922074117) (lf 35737416605713) (lf 53332555767837) (lf 3187075)) (node (lf 981886983952621714) (lf 4362526773) (lf 13134568226422340206660) (lf 3326269)) (node (lf 15235063971) (lf 860289795624386718) (lf 59930162339885) (lf 3506545))) (node (node (lf 24740152582149) (lf 58827831877675) (lf 14698586323) (lf 974903)) (node (lf 117110136316053) (lf 132503030833321) (lf 139103053717709) (lf 3211529)) (node (lf 4228112411) (lf 105015911211163) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 55528894275589) (lf 1613893) (lf 130307497500845) (lf 3383707))) (node (node (lf 1433745) (lf 97318390292645) (lf 990909030104334484) (lf 16980599003)) (node (lf 100615985504407) (lf 3691405331) (lf 123160269373598) (lf 3244315)) (node (lf 35736342749213) (lf 33539064438813) (lf 132506789404901) (lf 3490133)) (node (lf 125906229436549) (lf 2670663) (lf 132507192058031) (lf 125355600674856)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 14161191059) (lf 12819226791) (lf 14832853147) (lf 1720442135784439870)) (node (lf 32437539397651) (lf 1499191) (lf 6778806307) (lf 3211569)) (node (lf 123705863905425) (lf 4228341791) (lf 1941613) (lf 3506535))) (node (node (node (lf 1188972293469052932) (lf 1884262) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 92919941079177) (lf 15101206733) (lf 2023651)) (node (lf 46732801187861) (lf 62126769446929) (lf 123709890978005) (lf 3285391)) (node (lf 15944730714125) (lf 4362526745) (lf 13134568226422339960868) (lf 3440961)) (node (lf 8338730055520019054755) (lf 4362592289) (lf 132507057873069) (lf 3252619))) (node (node (lf 9887797112474236461060) (lf 102815948431523) (lf 14698569875) (lf 2023607)) (node (lf 117110136283269) (lf 106114751733905) (lf 8265136760400524181660) (lf 3162383)) (node (lf 10805829783) (lf 855786745484361882) (lf 131407143297191) (lf 3178833)) (node (lf 99517413499043) (lf 1459212463857246212) (lf 9298226494919463764140) (lf 3506559))) (node (node (lf 5435957261) (lf 792728653582860428) (lf 122059885166742) (lf 2072701)) (node (lf 12282159251) (lf 12550840499) (lf 53332287299617) (lf 3522845)) (node (lf 35736342732825) (lf 68723839311925) (lf 132506789404841) (lf 3277151)) (node (lf 8412526040113556504708) (lf 127557309087940) (lf 131407344877742) (lf 138549740404776)))) (node (node (node (node (lf 11074084997) (lf 1523770) (lf 11074084997) (lf 11074084997)) (lf 1035927981531652258) (lf 15906480325) (lf 1007735)) (node (lf 15944596496403) (lf 1450033) (lf 9224371956933029675162) (lf 141304224686305)) (node (lf 87421711769747) (lf 105015642742935) (lf 15369789603) (lf 3473717)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 68726792478765) (lf 3211631))) (node (node (lf 10268778629) (lf 8560081976655523119240) (lf 15101206673) (lf 2056403)) (node (lf 99516339626131) (lf 97318524526761) (lf 121510733455517) (lf 3424517)) (node (lf 121506840682651) (lf 3557105689) (lf 1062977070778040484) (lf 3227973)) (node (lf 55528357404707) (lf 141300197744801) (lf 139104396091621) (lf 3375485))) (node (node (lf 112710479126669) (lf 1053937981860438178) (lf 12544200349672429731908) (lf 8389615707)) (node (lf 7822230220957683957892) (lf 8855234388183685070992) (lf 6510338139) (lf 3326223)) (node (lf 12819095707) (lf 1126002723126591642) (lf 9076843046387410583718) (lf 3342673)) (node (lf 95119098552453) (lf 13758931077) (lf 62129856897071) (lf 94568469331996))) (node (node (lf 10805715085) (lf 1062946280693858444) (lf 1108007568218308758) (lf 14020088513050138345532)) (node (lf 48930482233353) (lf 12282388643) (lf 12986944727638820388896) (lf 3227943)) (node (lf 53330676293661) (lf 33538661785629) (lf 15638241449) (lf 3490145)) (node (lf 56628540153895) (lf 127557309087880) (lf 13577312605488510992464) (lf 1409068)))) (node (node (node (node (lf 13221601413) (lf 1572928) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 15906480269) (lf 1007715)) (node (lf 15944596496389) (lf 62126769446959) (lf 51133398294557) (lf 141304157569248)) (node (lf 102815008776339) (lf 1107989974220161174) (lf 1053968771944571042) (lf 3359035)) (node (lf 87650737709102135901454371) (lf 105015911309487) (lf 68727060930605) (lf 3408241))) (node (node (lf 11342585993) (lf 1400875) (lf 6107603027) (lf 1728691)) (node (lf 99516339658901) (lf 132503030849705) (lf 123709890928797) (lf 3514795)) (node (lf 990879889489084556) (lf 94905178124558541550665770) (lf 1892455) (lf 3260743)) (node (lf 55528894308389) (lf 140750441922720) (lf 139104396091565) (lf 3473789))) (node (node (lf 918820095555379332) (lf 26941055131685) (lf 121510330671253) (lf 1007675)) (node (lf 1252017190694215698) (lf 3959857203) (lf 15101321435) (lf 3277079)) (node (lf 14966841503) (lf 68723839311931) (lf 62129454243941) (lf 3342675)) (node (lf 125905424130181) (lf 125908377247941) (lf 7449927727) (lf 94569274638376))) (node (node (lf 14027071633) (lf 91277957943850287122169894) (lf 6376104027) (lf 1153060609606910172)) (node (lf 720660063086346376) (lf 1482805) (lf 1153045214564942032) (lf 3244331)) (node (lf 123705863954585) (lf 95507501207548606221221916) (lf 109412288176133265261609002) (lf 3391845)) (node (lf 100616656707747) (lf 1925325) (lf 132507192107241) (lf 125356405981236))))) (node (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 7315529805) (lf 141303419347177)) (node (lf 10134659219) (lf 11745452199) (lf 14967087323) (lf 7449862207)) (node (lf 87971199090824) (lf 99517749035156) (lf 1859683) (lf 3522861)) (node (lf 106113677893777) (lf 4362592287) (lf 16846282987) (lf 3359079))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 7046766601) (lf 62128917192721) (lf 679987)) (node (lf 46732801155093) (lf 62126769446957) (lf 68725987057693) (lf 3195139)) (node (lf 1286173) (lf 3691421737) (lf 13134568226422340206628) (lf 3350935)) (node (lf 11476983971) (lf 1581121) (lf 68726792233005) (lf 3359091))) (node (node (lf 24740957921293) (lf 10994736874783114616866) (lf 14295916691) (lf 7986798647)) (node (lf 99516339626117) (lf 106114751766673) (lf 121510330736797) (lf 3178765)) (node (lf 6375596059) (lf 138001528610971) (lf 108203214782563297027211302) (lf 3260747)) (node (lf 95119098552483) (lf 55531042086981) (lf 139104127393965) (lf 3408255))) (node (node (lf 1433759) (lf 130303739125925) (lf 120960574849172) (lf 16980598971)) (node (lf 10671562903) (lf 3959840803) (lf 1843297) (lf 3375389)) (node (lf 53328528793625) (lf 68723570860077) (lf 15638257893) (lf 3227993)) (node (lf 6641602578041397330052) (lf 1892551) (lf 131957436268774) (lf 126455112319016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131953610063926) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 819750800968704162) (lf 14832771277) (lf 9445818464107209818288)) (node (lf 10403111059) (lf 16040452263) (lf 14967070931) (lf 1720442135247568958)) (node (lf 50031738724379) (lf 4228309031) (lf 6913024035) (lf 3309873)) (node (lf 123708011454617) (lf 4228309039) (lf 62129722712165) (lf 3539303))) (node (node (node (lf 92918464454789) (lf 1966192) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 16174948557) (lf 2023635)) (node (lf 86321931657363) (lf 91880723694654925561987088) (lf 139103322218715) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 3691323417) (lf 130307497681061) (lf 3506497)) (node (lf 1351717) (lf 4362575921) (lf 139104127639781) (lf 3449251))) (node (node (lf 9887797121270329483268) (lf 129205167038635) (lf 1744981) (lf 2056315)) (node (lf 7822122132367603810436) (lf 132504104607913) (lf 9298167940976811278492) (lf 3211535)) (node (lf 12819112095) (lf 1126004372998078634) (lf 9076870068535266394310) (lf 3211601)) (node (lf 125905692565667) (lf 1459221259950268420) (lf 1957999) (lf 3539327))) (node (node (lf 5436219409) (lf 1062946280693907620) (lf 135254830104726) (lf 1711436586065690716)) (node (lf 12282224791) (lf 12148170915) (lf 12986944728738600517712) (lf 3359011)) (node (lf 53328528777241) (lf 35738221912093) (lf 15638257833) (lf 3318163)) (node (lf 1368103) (lf 114362498449544) (lf 1974385) (lf 102266124582956)))) (node (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 13758931085) (lf 974947)) (node (lf 29138736029715) (lf 26941189365801) (lf 1810525) (lf 141304224686273)) (node (lf 102815008792731) (lf 135802505322663) (lf 15772475619) (lf 3506485)) (node (lf 1335331) (lf 106115691405471) (lf 68727060930661) (lf 3285391))) (node (node (lf 11342520453) (lf 1044928033423917192) (lf 16174948497) (lf 2056371)) (node (lf 117108525670547) (lf 106114751783085) (lf 139103053766813) (lf 3449251)) (node (lf 121506572230805) (lf 4362412057) (lf 1044961022799544484) (lf 3342661)) (node (lf 55528894275619) (lf 141300197630113) (lf 132507057823949) (lf 3391869))) (node (node (lf 112711552868493) (lf 1053944578930204834) (lf 12544200349672429731860) (lf 8389615675)) (node (lf 7822230220957885309060) (lf 8855301943827497287824) (lf 6510338079) (lf 3490065)) (node (lf 14966579355) (lf 9224227823600260169882) (lf 9076870068535266164902) (lf 3195219)) (node (lf 125905692598437) (lf 15369674949) (lf 7584210991) (lf 100066027552796))) (node (node (lf 10805715081) (lf 3288719399) (lf 53332287332377) (lf 1711436585126035516)) (node (lf 5972959257) (lf 12282388627) (lf 141302345490593) (lf 3375401)) (node (lf 53330676293657) (lf 68723570810925) (lf 16175145129) (lf 3514795)) (node (lf 30239724199971) (lf 127557309071496) (lf 13577312605488510992432) (lf 100067638165556)))) (node (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (lf 7046766631) (lf 8707854109071898083468) (lf 1007699)) (node (lf 29139004497941) (lf 35737416605737) (lf 68725718605853) (lf 141304157569216)) (node (lf 120409073868947) (lf 1107986125593821334) (lf 1876069) (lf 3391803)) (node (lf 11208532131) (lf 105015911309471) (lf 62129722466349) (lf 3441009))) (node (node (lf 11342651529) (lf 32438747504683) (lf 5704933395) (lf 1126035161941164210)) (node (lf 117108525703317) (lf 132504104607919) (lf 139103322218701) (lf 3522821)) (node (lf 990879889489035404) (lf 94905178124558541550665754) (lf 61029942616135) (lf 3342663)) (node (lf 55528088969221) (lf 1153027620231053472) (lf 132507057627309) (lf 3506557))) (node (node (lf 918828891648401540) (lf 26941055131661) (lf 120960574963908) (lf 8255266875)) (node (lf 87421443301523) (lf 3557187619) (lf 123710025195679) (lf 3490073)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 57731273498665) (lf 3375445)) (node (lf 99517413499013) (lf 125908377182341) (lf 13503521126143666995246) (lf 98967321215016))) (node (node (lf 7674638256168252833928) (lf 11879702699) (lf 6241869907) (lf 140754468946156)) (node (lf 720660063086346376) (lf 4094074917) (lf 1013431976714698912) (lf 3309867)) (node (lf 123708011454623) (lf 1564735) (lf 16040960235) (lf 3424613)) (node (lf 127004935774371) (lf 1925339) (lf 141303419363565) (lf 126455917625396))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3a3cac03b10ad1aa608980010d521b923a1c3f90bbe1d0c3d98794936f1934077831c936b106420d82709367075411849b1929a19ca4d7c0e908d926b601f810693570bcc334824f069d26a620784190c1d269e0de8826934b16e429d49a3835218fa4d0c12106a111ce0328063074911b6236862f08e5267e328867286a719241f38472869b0d4c31b834c933b0b240c38856933712344cd813900b2237a4cdc48b091a0d4242bc43710ad2666071846e932f03a4237498987c626224cac2010635264e3088613083215fc20049918912121c235498f8826103c1f6498d8c7a11ba4c5c39b073201a24c4c3c507d9261e16688aa930b03a408244d187fa13424c1c6170a4d26062b8853292ff134c237497d8a22144c2f6497b8c9a18fa4bcc58904a925de0e3824d04d925d612681ac92e7046409d497185a225be01e823892db0b741b1830092d71eec33749698ca21a3239ac7ad0e69259e01f823892cb11c4239844909c9258e16083ba92c3195c25386728e971d2c1fc48af863e0c7414688ae92bf19a4495495d86c623324adc3070c7a118a4acc6210c4a19d44abc7810a4d255601f83f292a7128c22b49518c3e115a4a7c675129b1d9422b494b8ce221e42fd4949830e22e2461c3b90e170b1c15b8068855f0abc3858060916705bc27a478191861e0236fc8b30dbd1b862cb86708d831b0437046cf8d9e01824a3c5090a8120fe41f8300928b055c09248478c6e18ac0038087108e0c7c146831c8df31ebc37c494383b60c0a4a0c0ed063d1d163a283f88e27023c389493f81d20c722b4c5690a6924f61e9853280ab015409e493b8aee184a3a3c1fd06350f761ee85388d5b0fe43568746927307bc2a24937850e069c12c471382a6049235cc3db0a6d1ade38987150d6e1ae43dd87810cea1874293493585d60c7a42ec17d10b924ce288864907ce159c2aa4931869e0d343358153024124be348867f125b104c475492b85e60e4c1a849298112123409046a580c21b34352874d0851249e0a8892580f601a2491c51107ae159c29b492189ba1124235491f81ca01a2431c8630e391f0e3e187c50e21247615e8068923716a448cc5130a65245e0618462922b00d41ec83f292270b4c15f80688e831a943a083f8922303a41f38470921f1944338490d85ba0d8c18088510ce123a62bf85e905220a2c1a746918d0a1a042d585bb11d11a3e0f78205105a142432185428c2b1a4430a868e9217197419e461b8c36188434648cb900606f441446bd89461af418086210c4e19cc22c87658f761d8e3d787628d7b1c4c38b86b70d7a1eec3b288ca91eb0b0447a490991f201a408b839f06a123e612588f8920f0a3411c490587ae14ca481c5d30be92406326831c91ff0f9c23a48fd8a2a14d247dc74307f123e61ce834e91ef0bac18248f5838e08c2479c24d06a923c6221846091730e5445c48ef82960d441aa88dd829e237215ac2b500d123b6100839d063123ae33188e98cca1002473c8710f69239611c819f0475238e25184f491c30e4c18e48df85f60be400448dd851201a246dc1cb046d2366288853291af073418146e98f721ba2192c3250fc12356162823a8cfb1054209867c8f2f081411b46dd8dba1cf63cb873c91a70f9c324847091a319442d18670919f02cc2238462919b195c33948cb88b2187c33948c98c5a14d2463c31d118b18ac1a8470584c61c1433848c38f461ef2460c2c103a608ea45fc3d70a6d22f60fe82f5063d22ee41f852891730e5c03448b7840222b64568399064318c419048b583fa0bd418c48b38eee1efa458c283115f053c03448ad87320c62376c6c10dd91c163de87a30e0922ae15d806891531e743bec7b90ef9229e11d8239033e07b2452c1c90605228e1778302881b0fd41f9840d07c122860588090913f0de42538130911f18e428a888f08c522761bc84a90ce9226e1f385548db71b6c371c7b30dc51fce17880b106091fc63f882c1058a206a3f8c7f1059e1fca44cc2c103a608c2375c6eb0261225e2e1867e912b02cc081489385da0c0a448c4330a09223e05980088eff1ebc3bf488d8aea076c11b488b859e1842444c8710ee1221e1788304910b18ec29b488387121a32440c06107f21b3c3d9874290ff199c26486808eeb1ddc3ba487d89e21ede3db87b90ee521ee221847090f321243ce487790e21e6a43ac2f101720c123c5c7af0f1521ce252817509e121c63e287c290df1e2c3d787c890db199c31f486b85e20bbc004486982a6023c07848678ba617da38cc6c10e312196221846a8f4f18a433987a710c71f143da48618166111c230485f895219ca42ec18d00d11b0e3d386288057018401586cd0f621b0a42dc0cb0611216602982748dab1cfc359c0610d661b5242bc05300fd21560d3821490a716e40f0853490a320e43dd484f8d7a1d92426c27504e2068412c484b8e5621263dc87b68f0f1f143c3471b8f8a1c6a423c0090422021c18f48458006001c0f44843826204bc024810d0216210600080610d4e1ecc36746c9826204bc027810d0d921aae00086a98d561aa241fc715107b1e8c3c047318d821cc23b0c7b90ec120ee00083f90d521eb43a244d187fe134241cc6b70e2520de32b86708e171b343d8870a868b0d1413845d583f217542a1483587ae117a419c3251005) (ReplayFast.packedGroup 6 0x18e423147d9921e21e42fb47d786da0dc41b987f90fde1f6450581df039a1f5a516ca250b4628ae41e87bd0ce128a633888790be9284e05084a914262832513c2c9078528962d189ea94470a3c1074a218a2a214a4a5c59d0546252a442c1e1110a28223eac7d50faf243400440c7818e1f5a50fc0ed0896234a50ec4770946284c3374a1b85d60c1a0b1c10b02c604ba50cc98b0779271617589df060a077c0e689c492a711dc4a94a17889a0bc431f4a15821e050a509c7bb0ec6116a508c50b13d5283e2698968941b195c1b4885e8e8b1d1439983e48aa3192c28c820b0aa1282e181830b05e20bbc0634a0983c20c0a42cc85907710d0e1c4868a828b0d0c19e81450225176e2ed868a940f17443454a05877226dc38541b38a1a06ca501c5110ace14d247fc64911fd216642c898a93f30f0c4fc83bc93af145429c439189a61a321c7c391071e1b3a0d9c1b30a4d05ce0b984f48bf717ec4eb84270d9d031e0638008893312642784405880a100c22d449d887a043c24e847d09092766324856713b111f621e847d08ad050e21e849909aa12120a0c14102861a320d2c65d09ae06924ebc5fb0bee108c4eb4a018cba0e2c2eb868a80ab01543f540258262116c02183c5004927fe0ef830a93fb16643a249fb8cba1b0a02ac055106127e61cd891293d30dfc3454055939e01542e049c9866a1f424c0c64310591c9e2e986430d1119e61f385588b831f44297c335100512561e98538834b0e34346405787a6260202ac7d100ae1a043318665080218ac40882eb0d0a23142e08337103a0c14181801f03d2015400380ce80af204417588150fa220844fc881d0d2e0c14181882f003e197402b81a50c6618ac33186650cf2100402a80cf000e211c0f4846987a6159c299405585d6271c0cf831b063e262c3898054834b0bac18183050d06193400f82eb034a033c003808d03d214bc31f41a58b1a06bc17589c7034a07440cf863f10520c6c18f856306fe1c9c2348559105a275428489e90f8d015e34c882308ee0bac1828303003e1a5c41788551392078400487db1052021c0b784a50ac6125431586630cca19e4423831f063a100410683b31316015c426449585d60c14181801f10aa0024044808d03c220a40d788230d0616342d985c70802125426984f10c9a1dcc31f877d0a0e149a4fcc3370fa10b5e033806305ad27de43b85f693eb0f0c1de839b0e1527ce1bf89e293e30e141c386ba93df14242af85268e8310ac3a0874c93db17042d7840093d706ec29349e98efa149a454c8a90bed279e23b80a1094a115a4f2c28d0421278e32e89d493c30f6c29949df85d60c0a4eec54f0aaa276e14785e893b30f9c28889330a9e0a3c2f4820f0afe067c29a48678efa1e7443349d78ba21c7a4eac6430ba61a2a323c64703ea157c284854493a7199434049d18b7a1a124e7c32f0fa1273626a84d71101036e120850f0339021621f80db01090a86150804704c5272e21f8456939321544e38305061604fc31b826b0d05271e06389c5816a0022486c2f1016a0c1236dc4231101000600086ff048d020e04181130db6037247dc3e70a9e18e423548ed90e21a2a462c6810d0a198c33285c7080121061f383ee8f8b08fc420435b854617ea1acc35b0faa0d643ec47b98afe17a21adc35b06de1fba3d9c24112151ec6029826c856b0b0c15a47af85e609340e381fd035a18b418f831b01ca0e740348039058608c206fc0b301c2037c07e88ed0f5b00e403447a987261eac1dc82b70e1603943d447ab85820ee23d4c2f306320c74315864b069e093410847a3849a215c20042e1807610dc03f42df85be0b8435547a18f4226d4138841708c91e8620c841508c91d6e335875b06a11e4e08b839f069900be017807e8f230adc163876e8eef18c446240df85f6111c06f811d01211dbe45c8069022e0d323b5c2f906a91d9e31a84628ebb18f423245538aa618b42ab475b823e00223acc2710eaf16b420047538cae2432393c29113891ac639386b08e4b1c9c39247018e4e1c02365c7270d950fe63b783f880c31dbc03040018ede00023a4c76f0ea511063d684408e771eb43b346f58f5a1bd2399c7ad0e751b463d986d08e3f1ecc47d46a78f661a9a35fc7b10d7d1bee3d886fa84fb1ccc13e400f8e66003a383c7330e0d18a63d786288d6b1ebc35a46ef8f721bba384c7b90e3d01c63bb80708d5f1ddc35746cd8f461b32378c7a30f4115f63e2857c890b1f14242419d8f8a0672042c7c5010918a63d586288ddf1ea4314457d8f2215f236cc7930af912163b5848488831d6422046d78eba1102369c75b08811b463ab844087f31d241fc427d8e1209f20cec6ef03391b36378819c810b1b6404240718dae01c2030c6d300c11afe36680608d771b44030400f8d7e003a35ac6b5001d1abe35d800e80031abc00046b18d6200024e2c57f0bfe17a2421c365108524261798908918f0bcc46345d58c8e17524b8c57712e123e617988f891db0bcc476488d807e223242ac2ef11ad0a1e143885492f30a2c4bc4929826e24a24e1c5d30a12150a4e0c9510ce526fe32483e70a9d25561f389548d4f1a9c00048b1805e08c2391c7330e451c763e2871c80f701ec45849bd81da0c724ddc2c300d11b0e3e286c285730b2c15c8068937309341a748578cd2)) (q (ReplayFast.packedGroup 6 0xb7419c85ef04ae0bd43a381cb0a2a0dfc4c581ad13c60b3411e87cf04621c8c039890b06c60d7c41887f50b8609d212bc32100120774347898b063203bc18d80690c761a2412b468f859a22c212bc1dd05760e641498231002e14e42c282570b861a741dd468983ba17ac2f382bb0afe08c400b853881930324004451d87260bcc18d44e983aa22c20a9c333103a13a42c7882d0c86174c2ae898d0ef62bb43fa882d0c86147c326876f03fa1a3c3c587c90d121854327865d06fe2054179892b11c226ac0a989b7011e147409084490c7d26363c388710d1e1a2430a865d06fe205417986d58c9a0c6a2c7c56f0c9608144c644e989ae19342c784e90ede1fd436a882d0ade26361f3889b0aaa0b3415d8af68dab174c2ae8aed01ae1dec3bf84270f0e1e7c4a38afb0da913a632684d30a3e07bc10281fd105a190c2e9855d155a1e243c3877d10921e6c55c8aed0bea0bfc3fa84e90cee20c43a28009131a16cc2e384010a3a1994224846f062618fa3a2c0ed089611ba2c7c64d09ae1354269858d0b3616642c787f50e8a1d2c160889b105a251c3c5876f040207f44c687c90012190c07680eb11c201ac40a8a010d65263610082c103aa09d4028806915ea03bc4c6476f85820c843b78009006e26ca3b7c7470ede23d24afcadb0466071c004489b840a15bc4af889a8e8b13543a2495f8c7618b4102856f12bd2bee2cd829b0bed24661eb857512312be63c587c913c52bde31d8af481af166c06b8aec95eb262c4db806895e70bcc100839d06352bc622f84610042021c0044aef863618f42354aed8382166c55c4aeb90060ca4408480b8fca1ff4193880a95d300140098a77004208ec29b82810a220852473c8e713c52b9e22580ed08e92b9618f815906352b8e00b8230907f166c0e0883f15712b861bb81c106012b7e2238add0c7a0c1a56ec1c903b20022538c46308c20f1424b8a710a491ede0b784a70f6e13d2515c59714562af256dc233002a08e2565c1d504751d1e17a874693632b2c4d84aa388ee0b7405384a31545257e18d82390edf00f44c5415385e60e4c18e831b040207f456682c1059a01a43b7815312be09522bec6430ba6165c2ae8a870bee0dfc3cd831b0f0e07bc55644f38d0e13ca0cdc5090c861e1c32888810d7616442ec857d0dea151c0cd81fa870b190c1c285dd0d152b6601b81dd047510e62088438943305d42528a18950f19442cb8a86914b0bbc4524ad78b2e1f6255fc0a109522afa56ac66705da0d42569c37111a12b4620a83e0959f165c53d8abc959b2a2c1dc4acb8c4e2a8e551830095930ee41498a8a958f1f1c424866e958b1184561c0b900110a26144825495830e4c1dd4abf8ca2253a55ec59715712aee322838f0d9e135c34644538cde1eec3bf852b08a61e9a55cc5090aba149a50cca1909e12ad62cb865115692ade32189c281d70bdc0754ab58cde2ac63218ab081d7262c07580688dbf1b7c07c4ab38afe17b2558c5d30f6a1e1c5564aaf85c60e241884aad8a1215742a140eb81d60c72555c03f04752aa601e823a8be31b6c2f8857c954f0bd4105831e84a309440d648ed8202004c08243ab8ca2190c2e9890f0fb21ed41d588ec864b201c19287e2900f0cc41938806954b005c1f04aa38e2e20e442787bb138126ee1198079046d250614189ba86430bdc4a0431986420c62550c14b12492a7e2dd85ab0801155e324856f07ce155a54ec289051a06b2451c1d111452a6e1b2833e9533188c2924a9781d2193443d4a9581260c024abc95711a1247e325891e952703940824a91820e0534081427784f209dc2a14a8b830e2a2a547c5e10a2e26fa546c2cf04652a2e0bc806880bf04ec09c841b00bd2a262888933144626fa543c55d15012a162cb890e81e3056c0784a8388ee128c27848898d1a222427849f793ee1a2a540c9d50ba627da53fc87113a929ae0c38179131629aa53ec5250c3a19ba53dc77f0f76243a53cc5d70ba2220243ec87d0ce529de009801f046d29d600b8023046d09662c28258943328643b947b78f6e19da539c46f063e0a340ae83a0928f157432185d3128d270e2ae89c294e31e0433b4a6f894e267a536c5d30fb129ae38583ba94d311c4235815b010e03c2533c41307c129962f886db0cb21a2a4b2c46d08e2259431e815d136d298e0e9830294c3081449a4a5f8d7e1b1c0264a598cb229624fec58f13f92976221845e94b7174c4ea86150cb2273252cc65b1101295e05e830494ab030c23180170205294e259846094a3196c3444a4f87b2117a48bc3d9122d1b6e21386da949b188c2954a4b8c26182414285ec9493184c304828512f927be0de89ee948f166c2fb4a198ec2115a06bc77f0f3e240a068c0d10006035a455ca471432262c0bc88ab0775291e0c382cd07852916331867e948714540e888be925f16d433f892f0c6614ca520c30712b60bc41778a3f87be002251ec6290f751f5e1ae87d694770414081818101a9253605084a9129a2832425c2a70b3a0ec442586709473186421f85450d4e1ce41f249b985f226e248ec2d1123928de0e98892946b074c4ef4a33803e033a518c3c507dd28be175831a91c30bcc47045418a8615040f986d58daa0f92508c14d01e1282e21983f6923f262c18d831d041a247a43cc59314211fe61eb85370fdf) (ReplayFast.packedGroup 6 0x1ffa2f4c3a70bd119e6135824d000a237c200876b022e0d1c0e785ad018e2c342d883a70b1a1e8c1bf81af039a17a658883310ffd09a62b181bf07962c1a063c24d04d60b0c14280c70eb209b2063c007024e09a419580c70fed0b0e142843905860c92142c2c30fd62104126800511be09ac0e78439050a0cc440b4285849a1e4c2f482b9105e16c412682f90a32082c0d6864b0bd209a43c982b9052a06bc40382850cf1210612682f90a32082c0d68759839a200a2f4c00511be093417c8519041609ac3ac82710c960f9c2ac88e90bd20a4418d48138c96082c18d4439826609ac126800511be001c3c8826d039a10e440983930f521e8c06989b5027d204e16187eb049a09ac3c8826d039a1a7a21cc00511be09343c882c304d61d640e7813304e22b440c48183030e10e40208840900f158c2cb86691356162c1bf85cf0bee19443ce89f70efa260a402c24d04d609c400288df16121e8a3f6cb09069d1a8e40387fb06561fda2d8c26b049a001446f86a30eae09cc13881cd038e0ae42d887930cce204c40283270fd91a8e00288df0d462c4c418485b8ac6219c4f7481f883204f2351c6a304d609341398271039a20140e387ed0f220cc440f45e98cd217a2142c2850bd11a8e3338683049a09ac13887910cce130c351867e826f029c3e8413385f2216c09982c3026e1fac4018331103a0e4c26348c390220cac40e413785f2216c401824d02660b0c3f581371372001446f824d0c6a1e8c09982c30fd61e8405f89c890ff0b6c408426b800a237c02d826b0f450b0e0ff89748267093400288df05861e8c1a6805b022e04cc1a387ea882b0a543c882b90fc61fa41b683dd8ba62b5a1a3c2b512ed04ce12682c31372001446f87a30c6a0be442d8803105a04cc3d081378f220cc440e4133937218cc00288df0f460f7417c885b11962c544188803105209341a6811700b618ac0998347026e20741b6831b159e067c41782b904d904de126834d022e001446f87a300b626e431a870b04e2105409b434790220cac461881c858709ac58a82c3000a237c12681cf05f2216c1a3827104da1d642c681af16320e4c3d8c7eb0d3f200c263c32710210d1e3d8824d04d62c5403d8791098e0d1c2d8869e858709ac4bb82c300f60a0c58b84c68f6309ac43f87b1098e05544a4894112ed252617c885b04d6001446f824d039e252446587ea934f1fa44d3880092930be442d826b10fe1ec426383470b62055400288df049a073c4a48b1b905220bc2cb8830929321fc58c870b07851ec600288df049a09ac0e782f910b601ec3d8827104da1d642c681af12922c661bf8831161e2c34417882d162319444ea8a810f8e0aac3be8abd102d242640d832b101d17163f287e9150e1f9a0e7c1cf074609ca2d8c2f9049a0d3c1aa815504d6001446f82b90eb10f760e785c507b9131e126800511be04f43b584c708010e8e2d88b1084d7093400288df05f2016c02984011172146c3b5866902aa24241d18a9d052209ac2c547b1849a001446f82f9038e25dc3d8805b0802146c3b58a9d162f05540344b15800a237c33384c90d062c4e2e385b308011d6613885bf0eb1216e0e6885a962317142004b0f8fbe1f8c3f287ed0fd21f9c1b68ace96130a0c5844b0d961a2c3c4128561104d2c3e2af856310552c363f287e90aba1f9a585c24d05f22a741368b098f220e8a09bc45f026e118a583c5970a59272e33f84190d0123ce176830491bf046c33588df11e5026604c89ca960b10ec22b40c786160c0c17780c695ef128c57b4b038946116a580c2dd15c12bfe2d181bb0e092bf63348253872a094c1a74afb8ae214d257bc3770b460704573476b8cd21daa578c5a30ca219d2573c65712da214433a4ad9839a002242bc58510ad2abe2d5867e955b0bbc1824999889626624bac2f90a32071c4ba47578b7e1d5a54ac6390a651fbe3f78532947318c452b41538c56054a425c371109524463268910810b0264042489b8c4628e20a9c63102a51986325889a893b198424e4a8f8c722bc202ac21700a91e8e17c87a292c30da44b04a898ace2a2250ac6611429036e17380da810b0b9404248478006211a144c66b051113a616184e893a315d456c49b38c8a2aba0a1c65b028511a6288846880af16dc02b48ef80c623ba190c64d064126363268ae68a5f14bc3f548b18ad62a3a3bbc69713a11d6e12783548be716cc33f45f18f0219d220fc3d708c5099e2f985f084cb110c410405180a2000c011801504ca099c1a8807f083e04d40904313872a0d540d082548513047c17d800700060ffc3ad828906a9054e3bb8355072a0952039caeb0a5e1fac4018333103a054c4148073102a0e4c179864d0e8e0c7457980ed001207743b7425785ee0022039c2570cba200c575852f0fd6054c4148333103a139c326858f105a01cc393820103fa1f3c38c872306261dbe32685750d1203ac57a80090c761ae2344c2cd15510c4e32682dd035e07740eb80090fea0bdc076844b06be0c741bf833f02122a54048425790062bac29787eb02a620a4199881d09ce134c326858f00e607f412b81dd0e8a002212bc52f0fd62bac2738803066620740a988290c9a163c039820109a6095c57a863d062611ba12bc52f0fd62bac4018333103a054c41482cd007a15d411d4073905a))) (q (q (ReplayFast.packedGroup 6 0x20521c8c43b0c3e0e4423a49818d160e142ec89cc91af12940ba88890c3e235a4bac2f30bce279418e49538b6a2bea4a4c16502e21aea4a0c64b154d05a60b484f0927f02c4490c0c100112426333867e91d32294182881f0605201628c880491bf00cc11848db81d2295400448d7815a2862454c827041a22b2415c205063119863308980903f007c00447fb8b3e012c13146618c821fec33087d10c8a2044074881f0316262c415486785a6184a42dc3790fb521060f18538903f207c4154011802203f2415c31d0632095c10688ed104f062c0bd8068903f262c01d8104903703a447047578eae1fd240cc5b70b52100240bc4cb0fb5203e0718102901b07740e580088f5b040408380e70f59202e05d8807815e00223cac31f06321ff412b42cb87b2118a0c0c2cb03021e52402c20b0aa920060fe88da832b01940ca47ff807601a23fdc7fb0c8a20423fdc6610c821fec3e88643105a0814074831f0c7a24423fec03311da040c03d801f04611fee40e83310fd51fb622189108fd3095c4de8008819302dc06444cb896e132c20047e78b5e14e2277c42b09dd1f9602b84008fc70b4c21b89928fc31a044e584b30801119e1ec846684af0bd412b42c389460b0a3efca6b13e91e8e0cf820e81e303c4235479389a621f23b5ca9510691d9622188348eb3016c13689b5003e04fa330c6451022190c41683350fd6190433083d5840a15bc50f83e71242155428b851908020f5400446618c8a2044321882d066a1fac3ac882f0666207416786608eb3208c17e80728deb12cc262840085870b0c4a946b1916215ac1f38865131e121c2004491892218fa33cc3b50639185e30b86788d47158c29346798b36158c4f543d587aa10b41f645eb905a24cc41445e98cce1a0a2f3c2f3063d171617589428b7f1df457645b18dea27c2223c64d05e624fa0b9c42702e510e604b80a30d610f762ae83dc882b1674338431386260d42208c18307710d1e05e88f6864b07440f28317888e002216bc5d30ac20a8c2ce87d885871d9433742b9817a0c2a142c64d127d09ce1768a5684d7075400c82748427277c51988f6839f005401183f0835b0db448741338b362bb42ae88a881a72b945798068818f0be446b80c70586200a063c0d3042616c412680d304d6031c3c9827307fa179c0d68133000a237c0e78347050a093400288df04d6073c2d880d30f260d1c0638273161a04cc46587e50fce10543ef4285852a2c343368b0f050a0b5c19882b90ff90b5e403828485731ffc2cb82ab90ce2ae2142c8171032206c14287fa8267093413580c701a61e4c139813306fe26e431582f904da067c18d4273857216fc138413384d609340698793068e031c1fe85b1000a237c0e785e7035a04cc109c1cd13bd04ce3368213161e04cc2c68271052a09cc40b8819150e206a139c8070b2e0cc43fe4213835e269c136829504261d644064133961a19b458781330bd2209c415880113de0db453d41ad872609ca099c8191622206a069c0c707fa04cc002824d04d6001c0d6879104e209b44da85bf082207342f382731172061c03f813f0076034a139c24d04d61e44136819f159106b606385b1000a237c126826b039e06b416b82ab00f60c5c0e3834704e6045c40f431785ae09ac00288df049a073c2d880c7035a0c5c2df8273039a0c943ef431785560a541bf85c4855709344bb82710fc616fc15542d7835a031c2d8866d000a237c126826b039e0d3408b83470fc61f841c1821304e209b42df867884270a5415c85c4835b09340d682d704260d3408b82b912110b5e126826b05ae09b2109c0c7049a09ac109827305af07343514213842e16fc16b8b08835b085c126826b05f217bc35181cd04da0b5c10981ad0c661fb2109c28104250a162cb885a818f001446f824d04d610043d1851b0ed619a408b80c704e2162c15c82830bd6031c126800511be10043b58117050a2012063c26b049a001446f84010ed6045c1a387a306fe16c40e780c70fd20c5c3f287e30f2210e413687e7035e203a18bc26b049a202c0e6826d0f220be4126800511be100428d880b039a06b43d1826b04da0a543b58117018e1fa40e785b1102e2c2c17c820b062e15f440c480b84d6093400288df08021dac08b83470b5a031c3f48841039e20344054841800a237c126826b039e2c342b18439102d20360d7826d0f22205c0de87fa90171fa4063858d000a237c3d1837f0b62093413581cf10161fec1618b111031202e3f4800511be1004135824d0ed6045c1a387a306fe16c40e784390726202c4068825864e200a406c80d101f2af43288a7f0ef51fa6063800511be10042d6826b049a1dac08b83470f46206c3f48791072609b440781cd064e2002063c00511be10042d680c704d609343b58117068e1fa42d881cf104e1634412880105860db44158a7b13dd2096135824d000a237c200876b022e1e8c28d81cd138a2c2a403c331065620044e2880e818f001446f84010b5a09ac126876b022e0d1c3d1851b039e16c406382ab050a0b0c3ef81cd16150aae1d3866d055619e60d781cd161d0aae1bf824d04da0a542e240c78b62001446f84010b5a1634135824d0ed6045c1a387a306fe146c0e782f90556031c5868679035a2a7410989df0bd21d663ac8331150e1ff23acc825037a) (ReplayFast.packedGroup 6 0x26e440a87af056a237c004472b87fe19a44d046eb8376166c15546a195ba1faa2edc5090abe27aa287c0130042282a20dc59d07550206040882284f3074447e4081874e27bc401808104f206bc19689df1021101e449881487030e041aec81505da06bc1814299938e1f6a12fc7f504be1f6a13cc3a7146102061d3808082d30dc41b9861502d21f5a0bbc6510c22184c2e7858d158e1a2a040c08113de02bc401817706fe0e0c1c083ad07521f4423b83371062204440a87eb0ca2128c43e82eb133e1a1c32687b50f7626dc18d874715e61e1c3b1806903de08143f4809900d620b400589f10d561ccc28783e50a8d05de3508279146211dc0bb833710621fac32884a306e22224425899f09ae20bc3da87c10f7e21c439887750d160ec427a85cf052a0a641528421080e106c3084279946211dc0bb833710621944251888909aa135c1ae827910290d763fa8a370fd509e61ae899f0f6a1f043df88710e621dd434582790761106e2b98828880f1acc3aa84a30ca213d421585a1080e25aa145c9b5083626a4145884c810302044114455808e04c20b4c455114a28dc0b4830288ab1f4c3ee825f818e271a0b4c01f0fa902065198a3101020dfc1c18381066e204440a87eb15aa0bac479808911d10206518817708ee28cc22a87db01421294196833710221fac1758a6311d20c0c3fa808103b60dbc414832103de081441685090bb61f3c3e387cd0f961cc437687610eea0ec4098845702d20a64152804904be189c36786cd0d4d176e1b784a50bb60ec4395872f0dd21d843ba813108b62544439840b008e26022edc36f094a0a942ed87790ee61bb43b0813108b6254420589811111176e15282a706de129424c816909ea176c02584070dd511565198a3108aa0cb4486881105d623a222aca3b0fd5101e201840708a9176e215874f0e9a1c7c35f86590bb528ee19b8a30946727bc4014a31815e1f424f7c9ef103913be35989cd0eaa13ba220c5cf0c190b7e16f84410d85288e21f86c294330f1c22d49ff8b8e1a0a4f7c0af06661f4232dc65b09aa1a32192c3d712460c9423149e58186223a11ac1c703fe08d24e2c2f101620c1a3f3c5130fcd269e2228a52924f076c520492183de26ca46dc0c51359235e08180d91365230e419881088ab1dfc3b18a4d08a92006408880110571e64401480185fa20ca057c81d015e1e6440042b3807e08c20b4c4d702d109e627a827905651e66452893f0e870c2c18282f115b904ce2e981328db70d3c41583548bbf1b6c2ef87430f32109435948bd87b614ea204c5d3081121b653c8a590d1520ae0aa81208e1f03044ff40af815e2072159c06f00c2299438782b28827103401183f2865706fc20940af8fd60cac0574801906602ba3fec2ed0c3f24fc18240af815e204230ac8f30fad179e46187ea8a870cac40845318aaa153c0cf8a2289d70bb44364413879614a21f5c1e503a2002203bc64d01d201dc2378093160903fe2108a30815f03fc01f864d01fe02bc0ca83ea88131e1c43885430c3a1c9a1f5c0e9134e22f44904195816203840814175923a0b4407288af152502be411881d032a1a8407f880307d620c41b6882d0ca2193407480af08ea1f6c01f817514de04143da87c110e21cc44b489d50d160ec4269882f0b9e0a5423785770c2218f44f24195903a03fc0ca83eb840a192c0748321105622f43fe8008832b19340ca436b818600220cac80301fe2004074803f020a179c10081ef0a62147c45e88db02c20fac1f189a7012611d441688210fb614241b584a50826065418e87e90c7a007c23784d3124e054446b823b00d201ac2044413807e03a445e88db104212941b58475020a058404982f30cce111c457807b00d601f44e2840904760fdc00f83e115a2104c34144098ab615dc2a2882f0f1e1e243c3878b0ba61cc43b0879b0f921a2c30a83b10c3e1964275829d08b227342048902938b129404988d709a611bc21d844b0012115c00f875f04761e1c2ad85448bcf179c0ca8318900303fc057c03f015e2712298c0ff100214c24f2c07d115d14c64d385311051236e0748443112a236a298c03f01d204144f2819500f614c44e888950355279601f80e9020a0c7418c863d04ae0804237892713a114c62ba803f01d204141798667088e22bc03d807d13a208ec1fb80d50a62023431f480181fe200441449c581d2269c45e80bb0011200601f857510022712057c0e1015e040a4e2c80b134d25d61ce806892cb10dc1fa43eb81d2259207fc81d01fe20b44dc835985d603a403b8941127d03fe411881d06b20fac07f80c30df121ee0f281d102021cb607080088df31934074844304ae29cc18e43eb86b221ec06289b883570bcc32680e90886179c00481ab10d90fa6284855f14490d664ba89a7102a0e043f5864d01d225944dc82eb127e0d1c49a831d10aa1f6c0f781ab033e06543fa835902ea041414f802707d60fa41d885370e5a20a437c855f037608a24dcc7eb06630cc440149ab832e091a4bac53d05e6193407489750bce0c740038005040e067c1cf80690ffe0c0c51d49a781d201dc081803504ad21ee17980778c9a03a4081810100ee22ba07fc0e90c9a21ec221846f08c2118c24383e909ca054407f449989aa12620cac14f032a0e824c1c93f060d11d61bf8381088e)) (q (ReplayFast.packedGroup 6 0x1de00588030cc201dc410417780660206061810680170bf400583a706b21f444108811018a19140578081106212ec2308adf030902063e882fd001620841ac88110c8a0e0c06284550fd6249c1d380af018a1fac56f8461092e18543288829007e041c339816110ba13ec27c87b50f8221c4398868b0762173c14a8081105e05dc307855b0ada20b42c6850914e102063f586510102212c41687f50406074c14f445586b2150a204c64301010f561bf85cf13ed0ebe2af85090a521e04339435985fa002c3e888f7018a2082005c00b0c8619141ac43a1812218bc45742058d420c2a0b8c90d11d1034e005840900161914408800b0c8619041d382eb105a0ebc3f5820506420c6c5728add01a60e84148855681a708140b880d2875f0cdc1d743598fa2200c416835910210ebe00586450c8619043e883af07aa1026330880287ab20b440887eb01d229821d7c7d10016190c19881650a850a76405829c85130a241f54195878e16640ca42b58fd620ac3e8405187f60142117c22f0569076615181d881a70bcc06943ad8ade25521d5c697125d0ea6326881a80a3018c02842b5840a0ad2155c55d05550e4630c8390870f192435843858c8610221c0c64d0fd10dce0ee8ae881af157406b437186c62a8a1b7c36315cd0d7617a8812868f192c40242ad8c461162152c0ef00d10a7609f8059001107ee2de8908833319f455240818ba6165c328890f159e0f743da82ad053a1e1c43889c30d1606641c1808083b3158437540818b6207ea005c08100160a940ec42b5840208ac15342a58d2a0a92153c6110c2616ac2f641d980ee0cdc3f5832d102202044178347066e1fac1998803065a204451a87f505d6250c15388290b361574155838106b9066e0098230801701dc19688110666200c19b87eb0b8a01dc15a882f065a2044199880305d60cdc3f5800b0c9615b41028ae5123a08cc091c3210d41002e03b8829065a2044199880305d60cdc3f5882d0016048c0e98306824720b4005883102461fd20b6c577123a05a4100823282d315dc48e8aa900d1048e03b8ad30f6a0cb4408833310060bac19b87eb060e072435081d90c9a21c432887e906fe1a342698744801701dc19b87eb10620cb4408833310060bac0b48a6300ee0ad441783370fd615dc4188651065a2044199880301021fd456987b50f8221c4398800b01ee143c326802b06fe1a341d884d3052a1d1456e800903fa08ca015c64d0e8e1fa2005c0770fea0cb4408864d00ee20c43288ad30f6a21c41c287bb0efe1d8c3e086ed0d82024c04082b5105e10cc19b87eb0aee0cb4408833310060bac005868b0d1a176423e802b0a7e048c3ed89c703fa0724572891d0465048e3288ad30f6a21c41c287c10dda1cc40b684a9024604c4097804b028e066a015c5a30a12149c29281b5078e1c7c37981fb09d5002e049832d10220ccc40182eb066e1fac1bf8387075a0c743a380d9010e271c07c80090fb6002c254845500550ad603b82b5065a2044199880305d60cdc4a187ea856b01dc2f78831065a204419b87eb010220a458d82b5068f20b432583d4856b15741d783a907550a7e183829f04610a9634884bf095e100454f8a44853f00cc435427f8c9223ea0caca9908b101de03b819510021f4213ec577007e08dc11d8281123a21740f9c0e70209065603b8185874e179a01cc039020d01de03b87d10c9a00fc04080e90f2a0414100885c82eb201c3ed407780ee26e20b8c56f137501de3e8807702cb0d6441640e183be2b6203bc7d1056a020403b80e082470dbc0b8818481c320c43cc87eb054a038432e881511261fcc1f540e185d605d43fa829f068e1f6c1b784e702ca0c1c47983eb01c20654080803b02c205f445783b10c5e1ca4048887102462754249882f086609fa0b2c29f06de02c449f83eb0a2a224c4a98815105e174c4ea85610f9e2a042cf816503e608fc13e42a585d605d43fa87eb053e0d1c3ed836f105214242af86eb105e1a54219827f09a60a9434687cf0f8e1cc43be83b113d605842c68891097e12bc5228400854b1a5432786910cfe12bc54f427f8d2a13f428184bf095e21742008a9f0bc6198c3078281050609fc18d862d0b15061615283b082eb215430f40778fa20ad42a2807705d620bc01f8577032a2b7411d864d02e901de15a87d10d4a151432882eb01021fac03b85f90fb60614397407785d620bc2b883730fea0a7c1b886510f6a1f043dd88710e621d8c1c2807707621f6c0b0872f817a21ec183437383c228844c1407786e612a44b484d30102139c14f83b112921cec23c80768d4b20a4352855f0fd51a96414865101021a942fc8ad30fea1cbc3ed46a58a121ed43c3887112d2134c352472f830a02f415c810103be073439646a58c9a03a44d7893507c624e22a2c65113aa1f1c42485f90a890ebe2ae8597075d17e61b9885e8a8b0d1c3ed43af8ca20eac1d78a8082cb1f3c3e587310de20ec42fc816502e21a921aec2a70b362a04155865d06b913ae284890f0f6a1eec3c3877f0a8a2624292447589d6224c479808d103d111e22387d0856b0e0c15a8810883702241a842b588ea1f42128c9b9102a0bcc18d83190c5a192c07080e5056a106c019803900120944034441b937208c411b891d0ab620b43fa841b105d0ad618c80e501c2) (q (ReplayFast.packedGroup 6 0x2228ac51500111b6e1b188368d6f1adc18044678fe60314182830b0c7a0bbc14f8462864b119c05c832487571b6c109c17b122503ee4ef88f7003e0eac42281e9042603ec3ee43ab8aca0eaa2f8c3e70be11fc63338ac1072624ac1de82bb15410e7e37a839e8fdb0a7c57145af8b5e24623acc36b02690d4645c83508db727e41dd8399104d16fe1b083008b6f16fc3c444f1840601a2238c37914dd0a061de8281029a2492207c6eb0bce05ec385434b800e093406386da8693110c324863e868b22e403488ef077104d61b285b6822f095c07488ec80a3103c20c8059022e04d4385875904ea0d14125834b06920144034414189ae050427841b18aee10dc0d840f181e211c23f4c4a9015a0de439a83010e2e20e442787bb12a219d239ac6210c4e253a29ec53d0e691a8e29e86a2882f105c416453f8a7e20b2233c46710590e0e1c1882c854f14f4153427f84fe20b2192c325105908d611a882c8a6314c441647e18fda20b23eec94110591f5e454882c868f0d1c41643ad875a20b21aec35d10590d4e1a9882c8b1f163c41647d591fe20b23e9c91110591f3629e8a4a8f9726fc41647c593ba20b23d9c8d910591ebe544882c8f2f22c44164795923e20b23c8ca1f105911a6234882c8ef3280c41645518aa220b23b5c9d910591d6e29e88468e9f248c4164745926620b239dc8d310590826104882c841b08344164203840620b22a6c54d105907fe0ff882c8417082c41643e787ce20b22f2c5e5105917862f0882c8a33146441646498c9220b22b6c56d105915be2b7882c8acf159c416456b8ad620b2143c53d050d084629e8210842b14f410a45598ab220b22a9c553105915562aa882c8a9f153c416454b8a9620b22a4c5491059145e28b882c8a23144441645ed8a7a17b22b2c56510591cde2ad83c50a4a15bc284882c87c302241f042cd8bce0ef416688b8882b195c20a4735852217b2398c03f01d2261445b88268e5f199c3d488f9104d1cb61c982f3069d1ca625188cc8df3060c4d646f38c9a265a375c3c3077a0b1c45c46b1877a0f0c352c2d311711a8e21b80650aee184455983d085bf198416f41ab87ae06aa346c5711209126e32a849b0cdd19f62ce835a8ca71974441441586ce1052042c10d0109193e17688f311260e5c4948331062505ae0b581308c970bb44a146418efa185a30dc4a5116518561e183bd0736261a250c1bb09410db61c6836c8ad30cfc4318670882f14442b443e18926251200ec01d082e0f822fcc66105ba27ea2f8c44b01c611c22d8c5b107d1111e34884470cc61bd22f3c3c30776062c45c45b78cba0cfc485810b021a1f122d8c5a30be116ae07d80871421169e1e682490e021cda28dc6390a360e7a205c5a504c6102c29643438cba0d0a2cfc1af03821fc411d45998ae224ba165c8bb0601033606682ca8b2b0f1450e4591947a19d22c5c6530b2219ba2abc7350ea1151621d846e8a871d8442489c08a7f1924221863f05de030a0a3c38d067e051c346453b9172215a294c28d04610e2e127879104e109ee1c5833d04f61a2a287c3010efe189435144eb8cce1a02250c16f094e0d942d186570cea1f0437687070542210c14bc23f052e09821fdc3fb07fe173223ec78710e22adc4a389d50e4e07bc1f1837f09a62bba1c3c2eb070d119e1f5892288c3067c0d1831a88b315c44b240af831a209c057445585ee26f2223caaf0fc1102620c85ca87a310dc49d417190061fac3ed82eb02e107c62508a18836300f41f840db836207c406d43a387461fd203fc91d00fd0e1e076890086d70b9c3d9407f807a01fa198c66906610cce334875a84fb0f4c13e40d3870e20b2005c00b0666034c1b5800a81a7034c41043b184f20fac45e800886670ccc401432d865a20421cfc45f073b0f4420043838c721464061436d8cba042c26b861b15350dae19b836b0fd505de175817686d70cb40bb82eb10210d66010830a866316141aa427d8b6e14ea128c0cd158506162d385950e9505de43a88e881bf19844f740c3949e2b1203bc5a312ad002e061882f01be06bc3e8800b100619841d380af00ee05dc1eb8571030a223c29b41778016200c061882f01be06bc3e88829119607043f587f5007e15dc46a40b381660daa061c00b02ee030c461417781be06bc3e8800b100601dc418836d02ee1fac01f81ad1052102441688330ade1e5c40841ad87ae15d40d5c8bf13ca1fe20bbc00b0661037e00588c301be030e3e880770016200c33083a7015e12ec06186f90fa201dc00588030cc20e9c05784bb10c206ac061c0c308cd037e00588c30fa205dc01f88310ca2002c401836d0cc20e9c057807704fa0f5c2ba83f7086a037c40a82dd04a206b4339858d092e1daa06fc0df073e25d213ec7d102ee00fc0058803106219841d380af00ee0d641c1881505ba09440d68b1b086615dc13e83f700461be21c1c7d1007e002c4018661074e02bc1ce885d13090d66418817710521f4401f800b10060db433083a7015e111c40a82dd04a206b44688b1b0fea10cc2bb82c504fa23941fb8023070109463e88177007e20c4005880306da1f0438c8301012603a40814177801626e206fc33902ee037c0bb825106320774396417783fa072c12840df8402217406f817700110a7e0118008830b15c401a83db1415) (ReplayFast.packedGroup 6 0x2dc0c880c9086a1412064c651072620541bf866d0d3620bc4f987cf0f8e1c8c424833d0ce208f42c681d7163502de3fa866d0526129c3ed87df030e014c273813f016e03244af81c70c0d0a4e3fa84e900d60a4a16fc3930fea262c274806b06fe125c149c81506c60b74328866112ba1ed438e8871028e0cf413d868b0af6018419086ff13560022051c0970fea193418d863d04ae07541188013002e118a04bc097014620a20a2c8e70829028e12d866d1006193419084430a3a203440a8233046215cc417859d0db61ed443889f3063200ac18d80ef00260f7c347863b00d214e423284090b0a15fc149409790060ddc22786610fa214242d1864d0a3a205416e86570eba1dec3c2877f0e3a1b0c38c87bb160219d404f80a3012e11fc16f86d70dca10e412081448ebb200c0e085090a3e096c293855b04662b6c3a2846103d9072634d8acf105d048e09181c8860f233c41841c985d61fac11583a104620724183875d138e004c19080ce839312543f5864d03911b7e0b786df14dd08ae24a87eb0456163a3b7c6a113bd08ae4c3839b05821fd416782bb052a23b445a8319045624043b78828920320bc09989df100523b607789868ebb094450d458f892a163c3f5419b84ae1d7400f819a8e8b0e6c4c5898712dd1aee4148803102a0b7433085ef10621d1448788ed0a1a1ed405180970e3a21c4355827b028e1aea3c0c36502e11d1641485ef10622c6c29387810db505a62bb816883bb18ec0ee82568c43008408343a18fd61cc424a414b80c6052c1d04169807e1d12011c1b1004605a21a0c10f0216220219dc33b0c420d0247fc033159500be00d802e91fb19444d8483f85ba20fa2dfc2dd0b7d23ee01f810491f31a6c41745438952150a41fc35f107d23be12b879491db200c40a883116361d4a0c6c18d02fa01a246fc51903fe15520aac1551225237621985048c1310cc30447f98576209a20dc08b083507760ee87f891b31a5c2cc481b91ca206a46ac245047e2202469c69b031e0f02467c6990c2a230c0bf898707750d4616783510d360eea1a8c69b11850ab60498ae0823b0bec1a8811d00d102ae05583cb055a0caa30ec58b036619bc30e852506560f1c41d48cd8c7a0bc407848c78aea22fa43bc64d1316265457a48378d36289a3ecc57708660fda057c98501d202bc45746a391720d3a343c5350c160a3c4be462582fe1384281461785a21a8a242c367106d04d6481887713c50036438871d06ce19442cd81bb0546158c4a58a2d15fe185c43c81b3081614b43ec86250c4601b4500800d028e29e452f8135117a127c34384849187262c0c88614917b0434087883a91630eec1de817f130d01d613a826f00ea237223ec64d08f921ce32483e713211a761c986eb07761a74385485782fe0644034474588660fd2248c57710ad11b648e861084130824074874507ce11b4106887287a703a40c78105022e0a1601d898b050908262b584330f2e19241f388830e8a1ebc1fa83d3041210043ff899102fa1242249c49309c9218e219856b07ce212c441850507ea263c552484b8d3606440bf884a90bb111425688348edb110c32483e708d615ac4314095821a0254097475b85d625ea39ec73d0ed914fe324844310b90e0e1c1853e88d311a424ac00b103911a6458875b08d2272209bc137104111a63ad88b1098e11a44588217092a18ac31b80e911791d6e3ad8802917b0c7c18e8747873222ea234c74708d223aa45dc19f042110c62188504916f000c00381e6916323ac3f585750e8e18cc49e48a993160c7242cc69910b122460c8898a8eb7224424a81db07d61fac3f985670fa20cbc408875b11ed22463a386650cc618cc29983d308011d1e33289ec892b199431989ed092a23aa26fc1d115850eae1d589f88923137c27f448f891e12420e4c2eb039207f43a38ae51316261c01e823091070f9c1f6487b83b62712439c4e100d21ffc21a83f490c710cc26e83e70f2e0e741f6423783fe08da42fc5670a22241242ec3e708d5216625f868490af10cc309439f873e12ec340484d89fa14140a88191109701a448985e50c21211e0c7850490570d943ac45698cae15a213dc65d04f5051e32e814680ff018c03f48238aee211a34ec14f10550d0e32283428ca7191432940af80ca02ba06fc69701bd139e273869c8327139c0c944cf89ce133a266c4e70999139627384e48a07140c41144ff89fe208a280c501104513f627e88228a0b1414411418d831a208a0c8c191104505f60be882282ff05fc41144dd89ba208a258c4b1104512be257882289f713ec41144ad895a208a0c7c18f104513e627c8822886b10d441144338866208a270c4e1104513de27b882289bf137c41144318862208a25cc4b9104513062608822897f12fc411442d885a208a25ec4bd1045130e26188228d371a6c41144bb8976208a34ac695104506260c488228d331a6441140df8d2a037a1cfc6350cc619941cf45558c920f9c2aa4847859e259a2a7c54f0f8a15fc3d9482d87ae223a35bc9590d6d181e3038858905705340a588c683af075c137481f8c920f9c534481b851e0852409c5771555201e326851c900b0c841cc8210900307240ff856d15190f3620183cd0aae10a23fcc5750d7100e60c580388397062c3ca41ad87ae06b40e581dd119e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd21c5c38b0fe90fee12d83fa8f0b096c422405f84b6017a199c3330fe90a7614e87f481c303843fa418183021fd2063c0c70fe909ae13587f48627096c189415384b6054a3c0c9630fe91dde53187f48edf289c3fa4767910a1fd23aeca090fe91d6650287f48e8b1eac3fa470b8e161fd2372c8c50fe91b663d087f48daf1ea43fa46bb92ee1fd235cc25b12f11a3e4cd87f48d0f23d43fa467191821fd231cc8990fe918ce12d88a680a7014c3fa42b7856e1fd2127c24f0fe916ce2d987f48b9b096c2e645c984b6172202cc0590fe9093612687f485830b043fa41e984b607a20f3c25b03cd0b5612d82d484ab096c12a427184e21fd202dc05b0fe9171e2e387f484df09bc3fa427584ea1fd22d6c5ad0fe916f62de87f48b87170c3fa41c7838e1fd20e6c1cd0fe9077e0ef87f483c7078c3fa42c5858a1fd20e9c1d30fe90b1e16387f48c431eec238461d946e1fd230bc469112d16de2db8ab68c2b2be455b406780ce05ec3d6424b84961fd2306c44310c2293c00441ed83da179a000c1b7038a0002136c26d0fe9181e32485f107ce15bc05b89150011178632c8a068b1f1fcc4518a3f0b1d172e0828087020d16e641b87f48b3b10cc2b886128b2318e448b882c8b1f03141f5895a8b0b1acc3aa42c987ce1f12145c5c70d2e0b2414587768ae702b42df45658546291a1adc59b06b5153e4c583ba8a8b0b8c36144ff886615ac42541d585ba07520f0c1e10fe913a60f285670d7112fe42a87f4893716e43fa43498c5618c43168348871f10cc1c744938c9a261407485f1006a1f74004448392ca01a2240c2d30c1911fe479881488cb0e2434944398866211a20ac63b0a32187a206c663155d10262f0840081a7146431c873b01a62a3a1f9c4af097e10021efc8a30fe624fc1ecc3eb06150f0642987f4874f1464004421591ca08521cfc37b157d0e3e0c68502870f0b8c1c4890a870b10d427f4371934a1fd21a8c8410fe90d164fa87f4863314442a74307894619ba17bc2c90fe906fe36781bf0d4d01f61fa840d07e601f431042f58d4e0e3a172c4a30ec21df442480990936187216fc37f07750b361de83c308e6056414180688597063c34c83bc855f135452842a786ca197454d836b11790a4e17e82818a5e1f42118c2fd045f2bac3e8422b874a0ee2100c025102107f631985170cfe272c2e441ed8ff20b320eec4d30709075e26980d906a507264c389668337080c4b34177894e22ca0b8c443103e269c053416d8d320e7a053c649014d055e0ab849282a3144429b85390aca172a037c5f700de17d20a6c2e51445048e34d83bd02460eea0a5c281077504de0a68068824705fc48940d18d361242053c443014d01be03782ae8193082c28c856b0aa902de2b788de814f0f9c39d886502b61392006c367150a1ed43e087bb0e0e1dfc006409f8092011c04bc2e30eb101fe3f58875114a1a84128830a807b0dfc1dc402f805e0cfc24084830b2100be390871d0c521ed423f86748057176412286d90e46242a012c7eb0b1e125404b8201004a00ac42b802f035e076c414807f007a0c1a03fc0250fd600bc0e987f5092a025c100802b10ae0bf41158781014d00f60e48614805f277c012402b804a0bf43f5858f07421f4401588150cba05c43b7816f02ee0e1c410837f094a1f44410847701da112c326864312fe2222015c02505d61fac24a8393070e23a2012c7eb0742163c1158495012e02dc3e88025005e15cc012882107ae00ac4c5803d086e0fda015c9d1005500be40188290bde20840fe8201074e0d440648831026e15dc01787db013e0de40b78a6f0f821c64376889f008601fc1dc802b006e0f642cf823b07ee25b4180801f00fa205416c8767068901fe4c583b5086e01fa017ca8b07720e6c4c5816d007a10dc017899d03d9032606f8446816f1fac1d0858f0456125404b8201019202dc41840c9905e200c3e880730191028e5588a84804b200c10087d1024620c4012882f0146032642b80d10772230c1bf8393102a0b740a280c90fe903461b180a787720e4c40a4025824620c43e88803026e1a6c012839b072620541b881af02d90096091883110060804012837901a100960918831026e1a6c25187d108ee200c0538201133e23f43e087bb035e00ac3768763004a034656687da804b128c23b80a7089e049c0b780d1006e009209bc1370775048e22788030fa202dc06f88ab01a2029c06f87f1102a048c3fa857711561f6c100819b054e0f0403e8069029a05440eb88290b6a1a1c40682f70295075e28481c10b7e1c442fc864d0a89066e06f81378c2e262a091c9630b7a27d44c5807500fa08ba05bc19b0fa1025e24a822b07421f443f58123012e1b5405b8136833720bc03988ce826f0e4c40a880310620d8c4c5806b0e8a25c401e855b0aea20bc1188b1b035e1aea04bc123012e200c1d081370fd608ac0cd858e83ab0d7c0e082ca8337095c56d82f3102a077401b8577105208c441781d5107e1fd204bc1230fd6125411583a10fa2025c41881d706320a4c43b82f705ea095c07787ed03360ee4264819309750a4e3e881d7007a08c436a863d05ee0bd412b829f003e118a0ebc831016f262c4678971014701cc41740978246200c3f584950456163c1d080970fea028c1bf898b0726205416e836305be) (ReplayFast.packedGroup 6 0x1fcc0f340f181e2047c219869b0fb6047434d83b10b3a068c00180b512260bdc08a805e823f03c4219869b11b2085c093811f0762167452485350f9a0bc448982bf1176134421c85010fa2056c0ae83230a4d047e219811d9032137428140f188661a6c0c7817f10ae1f44489859d0c2216a429e828f145e149a025c561105e002c40e804b0d3610cc32688110c4a244c2ce881909ba140c0c789ce80af1a6c4fc88910245012e3268561105e002c40e80d311b220c42ad862d0782194402088210c86204410f80570b1a16a440c830708f61ed43e0871b10e21c1c07883eb112620541718367071226cc19781a50ad2088c11280830542012a078c00701e2205408f815280af18b402b83c10c5618c446c883111920ec4078881504b6047420084810b120d54044830481e319441b387290f6a1c6c38e80f0823b096c20082530239068e21b886681e318bc31882e3071226cc197833f01b21f4408488a081a7034c401864d098d034e40180410ac220bc410800b103a156c07885c10346034c40a83a9098d031e07980c710b5034e251864312ba1f0438c84c7015e045c069818309361f6c0dc857283471a6c219818f0872140c24389930c4a244a078c8030c86085c41885b5098e034c057829281a718ec4f082568083002c2ad881d0692034c2af8561105220bc0d183d707ee06ac1eb821703c60c9402080f107a10c961eb801501e20dc20f1c1ab07ae246c03285ed0902126c078c803042e03c440c868d0b220a4a0d1c0d30abe20a42ad8561105e0d240d181ab948609440fd41a387ae246c2178401042e200c078849b06e21a340f1882d052503c622282170a5e1f442c881ab122e068c41a40d38016207410b80d301e21f441fa83a3086620bc2b18829064a14ba1fac85d095a20a42b1882f05131a6c14443a381a61db41fa80f10ab6085c417856310520f5c3a7885f064a0e8c1fb87a1002a0024020855100ca1ee21fac0f103cf149c3e840f181a61db43f0882f0ac620a42c7869e81a7029c2ad853301a603c20d1c1e70916068c31f435786ae2052069c3e70a7e034c3e584e30bca1ffc24140f18a660d242ad8217014e11141f3853f01a61f2c2aa84e30bca01a421b83f5006203c40038791041d03c61f380f101920022299c3490ab620bc2b1882907ae0f9c18c4349869218ac31786310c5a002c40e855b042e157c2b08829105e0f5c48288bf0b1a126c2da8819035e20c4299858f106a118c48b880303ce1234049875303422054263839306ad14ce3e8864d0a4f0cbc408450586ce2052208c411102a0bb4179869e88230dec150836d044a012e131826100962352164c6490591060617b84110302262a240c4370901082621984ff0d360f9c10483f50a0a010443987e2896f12dc3ed43178c2e0c5c23144b5888a19943ad43a7896a1f6a0efc8791075004e0ef87430026006431c82c1126e09b21a8c63b074e0c1400f830284cf0f6c1a8410f867a0cfc123810f04cd142e34d849486370c6c34a84af0866137e26e84fc84730cd426f41698ada10cc0b4803f0c22153411c431b8a16125209bc31b063a083409b418d831a1eb2290c18f0785142e34a840d153e216420044df804a2baa228c50b0b26149a1a0c33d153608fc1a0441f8cc219143fb40cb81961f6a0fdc443083d06661f6819907e9061632b87210f760cf419f8675047e043c085818481f707ec07d89f8874320bc1d087db06ea02b406f81c10016198440e88310d3619442d1889d0fd22bdc35e84df0f6a20542288521075221fc36143a1905e037c0e0800b103a20c434d81830ca2168c1bb84a3060e1f0438c83a1102221fc19383010fd6024c37c43a1874216c4249426787f21bfa11ac03f12ce08d41018533001102be14280ae84bb097426b8266861f0b041e1414995da16dc06b877b03f20c3c213842310e2296a037c14900dd02fe05f87da8b5b0f6c1d645858c920302299c8270b9512f625e87da8a3b0f8428044df86f212a405686b688e70a8c0dc87fa851313fc46e418983121f6a0fdc1fb0511117634d845d024509560f284de81cb0bb432683930a3a23843ca87f3041a082c072893103161cac12a86d6818302dc2f880088067030401981068717144423489df11ee1d6c04683ea86fb0df4392874a85f71a6c21c429d868a209c1cc82b70775031e1bb836300a31f4440a8183018e0a7440582fb0012016409c811b00a210042d6838a85f70bec08c83330272014c02d88b90d1e100214ec0c7101625cc14e435d87260d72144c5bd0cfe002c331881d051223aa0fbc1f70d99044e08986e30d9d0efe169818708e60efa0c2c6b30309117645c81910d61115e098806d085609ec2c243d189360dc429987ef003e223a109c2130d4a179a109c3bd0426179a0d8c2150471008e03183d10362008c568402188ba0084533409b887e026c22b45d188ee27dc2fd85d10bbe1e943ba861a862f077c0e683168be7198c2f94617839a0a7a141c3c308e60a0c16a428b8c2e1fd2144c28b0fe9096e12d82888f5723fc3fa41fd84b607f20a8c25b02a11ea64ff87f483f707ec3fa469d8d3a1fd203ac0750fe9103e20787f48e1f1c3c3fa434b86961fd23d0c25b116d03ee12d80fa846b08d43fa464f84b6193a2f9c5f30fe91cbe39787f48dd71bac3fa405180a2)) (q (ReplayFast.packedGroup 6 0x54a010c15d0b52073c2bb820f02a605f4010420f8aee10cc34d888a804300fc4d680210fb1054e0a987d082fb05f427d84f908d9073e0ae82170049057624a850b039e048e0c7812307860afc0ae8912839f1f440ccc7eb066e0cbc40e8057102105760ae838e81df141441840cf864e1faa041c303060a1e1400f80ce80470f9c32481cf0cca1a5c3408489090e066401182a501061f54077831512260eea041c6970ad6020c10742a58a32268a011c1990d2e09f42cc8203054a008c03442a5859e1a5c15282cf0d2e0eea0ccc1cf0d2e199433f827d0b3215ac2a9860103310a960a783c2839f1a5c0e7840d139610020e7c6970ad6198c200842f0b76073c441427d8d2e111a13cc2db06020d7c12d427383060f0a12dc697102a084c0abc1570fa10966029813c84a715ac304424d817e23c2037c5d30f6a1ef43c388710de21754393806f13a908e6126815b02360d52112c1190665088e01a80bb020d064e02d8274828b0e240a24127824e064a10fc1270999087609384ce819f049c06740d5824e035202ec12700b904860938120827304e43ed413d827a1f6a09dc13b0fb507ce26187da83d713043ed41e389621f6a0bcc1790fb5014e02987da80b301643ed40bb81761f6a0c3c1870fb5060e0c187da83af13243ed40b5816a1f6a05ec0bd0fb5016e02d87da8237046c3ed411982321f6a0e7c67f125a1a120d5c365068106161b38184812f0d9404b402385a2008a017c655005d027e1b2809e8057197c015400183820002089c4a5022502c63b680b0826f193409b41a586ea11ca0d1c56306b506762b18564830318c4466416b88ee186a0afc3b30a5103060e980c082b70be41a540d18a2213a203dc2cf01a101d603d8074823f12bc08f415785fa08e20aac64d08a9054e196881c829713143d4413f85d628bc0a5831c823f1a644e9411d904e02cc3d641158b1a168c33f8830822702840b7813081f700fc555898702f607ca078c2cf0d361482075c27b02260cfa072c1eb04da096413a40d385c6027c0b5882a81830b0413640af890a1b6c048880280fb02dc1f386490ade24fc01f83ad152201f406084f114e9017e0dd850d04820b9c0d9819d043a0982028c3e707dd012e09f87da8063131c3f5401d9146187a008c55b042e002c025881d1052157c01887d100220144401801d102a039402f40918e1e1fcc25f800880bf105432483e70a62224a00ec04b1052158c417800b103a007434b88310a16014440180110fb600c43e8855f12c21ed438d887102ca204410f80418ca6075c4d9401d809620a42af83e70016207402588290ac620bc01887d100a2200c10988150abe01042ad805f10220bac3ca8437031600ec16982e1003a0fc202fc0110fb60104410804b00162074414855f0ac620bc02f84a906d20e24048876f0376168c57887b50f821c74383809f044a098a048c04b00162074414855f0ac620bc01887d10ab6020c413405f8ab620c418d805f0d21020e15f83bb0bca0a342a9405f87ce21cc4c784cc80a300c43e8804b1052157c005881d098e198432680af0c7a1f4a008c0310fa2085c02588290ac620bc2af80411042002c40e855b002201440c0869f057228e42f880e080a30e8440182b9147210541f381650a61004602880310fa2002c40e8183009620a42b1882f07560efc408876f00220f0c0aa83bc8023060c1938803017a0b3409c801100bd014601887d10016207402588290ac620bc020882106720144139880307420eac26340318016012c4148563105e020c2ad855f0122149c401881d0c9a0e4c4708807041a082c1f382a5070210dc01881cf06b20fc2048c0831006085c02588290ac620bc2af80411042002c40e881501a6039c1978811012203ac076c7db0192271c47b40eb88ee19744b0894d142605bc1b480a10f6a1f0431386190a460f1c43e871d10e21bb43db84d708ad0246401883101221a5c07d40e7894a128c3ed8091812220c2069c04b1052158c417855f0082002c40e80b18d36218a048c697081a1a5c2658690810703cc4e4404b8122020c02582170ed50246041804b0a22147c2ad8217012217ac1f387cb0f2e0a3c3d1827d0802112439d80e70ffe1164034409183ce020e2ad804b0c9a14441f387cb068e020c00482570896263431f848f0b0e1f9416440838a221f2c1f383db06321ecc29b8601039d012e0058561103a01042ad882f01a62364418804b01e203ac2c6849b103202441f580b1008220842b0882f0016207446c88310ca20c1c3e087070f6a21c438e871b08f6190c4ef8811043e101c0d2832f07120b8c4d985690446020c208830281630d9c2034091889a0bc410b80910fa20cbc40880ed08aa277c3a3831e81230bc405880e31332055c04840eb8ac220bc005881d01a6156c020804b01e203ac41088d9106219441d88279022a0bc432187f30fa204741828087063a149a08ec47704f22364418865106fe1d74182809305320dec2a187730f8e186c34584210881045617884a312260edc1d982f70fe60c143e88299010e022423b816f06f61e4c0af40eb81a6156c1d88561105e002c40e88d91062010402580f11042190c0d18115023a244c15f817b01d6079a08ec16109461944309860b0b9e10843f987d108ee13d43b8887105be1a2a08ac3b113f2) (ReplayFast.packedGroup 6 0x168c23b80a1073e2a0c21d862309a628943ea822701b21b7a022c0770402011403f8820808b19144148097001e0dec46887bf0eea1eec3b187c10dda1ed443887bd094e00443e8816f0ca2168c23b80a1073e044c0b584990132050439a81f10c460124023842b0e821d443a686ab0d7e06d412181f6801f00443e88077001e011441080cb11ee149a022c00f00ee025c32888290b460c1c3dd877f07d215ac1f3804510220d1c14c88f6808b003c00889ce801f01dc005881d012e194441485a300221f443f5820100fe191441080e708ee0c1c3da87c10f761efc38e88710ec61dd40a08099001e2004017c299110e0812007c07f104208044148509001e00bc35080b511e500be176857703620c2c54686890532069c351400f8c8a194441485a30cda205407782e3071215a4017836b01d61aa40e183cb014a00a4022800e812f00443e8800b103a01dc418827d0d2e025c06e8217065e066c40840dd9062002c40e8697012e1fac01282cf07860eec10a814f074a019409340978d2206143318816802320bc005881d00ee20a40ae80dd106219441bd84a70022080440885b105d61e540c584928023057406e883106f620a425386510ce61eec3bf87c10e0e1ed438e85a30016207403b811503760044150852d12b211440918821018a11fc04b882882470dec41484a70ca219cc3dd877f0b4600440dd852d078a28b4283845112b21f0438382a10b621ed438e83c7024615ac3e583e7102a0fb43028212822b01dc005881d0fd60b3c2bb803f10262394350893f101d03760ae800b103a01dc34b80230592084c1d58815102203cc17e82b503ea0e2417183650cba190c4148509022a1dec38d871d0f0e0534188833f0c8e042c1f286dd01b9045632e882901e60bf415a855f0c8614240dd85db065611442d28115054e18dc39083050f1618a449f81971135057603b800b103a1e6400a40db8af60a9a03bc80304b2036c03b800b103a057419388110396208419a81df8fc21f420e5c3350fa2194441481d509260b640e5415d905e19444148375001620742d88497094e0cd417d87d080ef009411780771006096406d820105b6002c40e882f0fd603c4005881d105211c43e0871901032b84049815c80ef096406d82010fd620bc005881d035603c441485091006194416d81d510420b3c2d183750382198423884a700ee1ed43e087bb0f7e156c38d87870e321dfc3ba803f10462b84295863303de024c1e289150102040c1fb83e302c20364210854709e60c420eac5a3015a22744288ae081b7036c418800b0592207206dc83110060964005881d105e0c6c011827904b620a42af8509015a07042df81d50e221c541e383cb01b617e450a883d087e077a13cc829105e200c12c800b103a02b40e087eb0402009413c87110e3608bc2bb82cf0d2e07b401f882301f6205431981ef003e235a12cc2cd10060afc169825884e7062434d827285a7085c149882906ee234419388110f761dfc1f4800b103a0b4641080bf0306088c083803b11dd0b3640182bf04b20b44005881d064e2044166800b103a02c441742d180162074417880304b20afc1938811059a0ddc3288829042e16c424b82fb05250b361bb865110520cd425187d10b62060c24942c9905e09f441042bf857e2044005881d1062096410b8803105e1a5c1d58292857f209412c4273897a237212cc00b103a096441787eb04cb142c0c482cf07850966401825910620ddc10082db001620743f580251052070433088d1045e1f040c1871915c209940ba882084cb024c32888290b46128c229850902b90966005881d105e1fac16780250d2e09cc117424184ca207a0f4c30b10ea0382009c7eb03a61ddc449801310d503f62b78aaa80370b041394015830602f418288f306160bbc0f48015003603f40258139091a1c4a07cc16f094e028423b8abf11c62a0c22d843b0842134c1e283e70faa03e41f841b18c6e229414c830482bb00fc2b789ad1522261c0ae41ab804a08ba0c2c67f0d2212dc54f4175817e26b207cc0d901f1058e48381b0817702ec0ba413d83e6012c28e813c825724244e585c881eb014c12c83e1009502162d182e30cae028425481850cea1d8c3da87c10f7e1c7404286ed067a0cfc0b18241048a08fc42181ab0d9e04ac1e386a708b6070c07a86ae857b12e421842b981221f42152c433054a124215bc8490cee21243be8a7d0cde162c1e386550cae0df2152c01709f9094e219856b04a6005c426416782ce135c44442918b0215fc3e5428f85f208e20c9c5c7032509c640d860a847707cc34242158cce13ac3278908839f0d1444881ce81f3009c07c4187819623ca0bcc34502f2061c385854e839f0eec1de82b710ad066e175808282fb09c4137801b00b905a62d6858482bb066c413415383ae032c4784151870621cc05340978712025c1e481aa82470e240d540218d36048a00bc02102ba10642bf81530802122c2bf84010bfa180c18d817d04660a3c11d86010bda125442588010a9615242dc85cd02a2285c00b800882a7008430185ff0bfa073c0ae822f02a6234c1488823007e08540b44021839e0574010820f02a72044419881c8043142c18d841902ba00840be8153102610640ae802102a60af42008487071d05f60ed85cd03a5054e0e7815d041e))) (q (q (ReplayFast.packedGroup 6 0x11e0228041102a20c4414802b0376003c2cd82a305560054005881d065e1f4432482ed0cce10543f988930ffa18fc0d08449069e0d541cb8120808320a401581bb001e166c15182ab002a011410b804110220bac0b2808280831974414802b0376003c2cd82a30556208400a85630c8a0e2402080270fa101064fb85d7094a05bc23b888902ce13542e84027808a00ac20a865d001e20a42cd86450546158c1c489f70b9e06ec1f386490ab207bc02086f70ef61e6c114852d0346009c07f40418e3621c402040458056011440182170526003c151882902660c9c3f08810808b00544018375001e00ac1518829037620c4005881d0b36208405680470e06098411e8045064e20440288015015a20a4007859b03760dd415180470e06098c02482610542069439082dd0b7e08fc122882b0e221c5c1c6884f11021acc24e8769066a11e2028c8150cce1cb2022c00f00560a8c41481bb0b3600541ba80ad008e1c0c130823d0ac620c4005881d008a205419386670e5a2042023c8390a1d0116056866105ba16fc38887150e3a21c450a86f1028e28042fd402b805601fc0158831001620740b68803004a0804022804701e605c2023c7eb0402200c02286070fa101160078149105100ae01287eb10620054005881d001e17bc410804705fa1e6415a80510d3222c41bf8215102a00ac0fe856f0d3202c406b86350cfd00ae00a82010fd61e6401288290a120b8c1b2800f0b3600ac2ae80450ef62ae429281af03860f1c18182a703021c841f1878b128d011641485090ba60b8c32e86450e3a1e1c4388045067e251c349843d02160f9439e84da80a3028410086450fd6002c40e800f105212940b7847700a2192403988150cba0e241b281671112135403b86e70ebe1dc408981f102e6027c53c87090f8e0d0a03bc64502de197423b84a50712222426a816706ca1c74438809f068628042f081130bbe1ba43b9816a80e7229433388f311260bb423a8add0a2e02241894051894a003c10087eb1052166c02888150cce23cc44981af15ba0aac55c841b05360aa43bd878306fe21c442781f114b50146414800f0aba1424322859b0cba0e241718365005604d430a8889084e108c0fc89cc808f208401282010fd620c400a800b103a003c414880303820dd416d80ad06021c4438a871b107a2bb42b780470d3208bc0c7803f03da26b447d85cb102a035406c892114ed011e3f5800f1052200c00a837504020b6c0e08821015a0c0438a883d15da15bc0398046802b002c40e800f013a20a400a844f014a0054005881d004a0264026c0f300fe08ba00ac00b103a01dc0c4809d001e17bc4148821009a036c10b81d9001a205400a8811100e0e4c105820d07720a6416a8079061610d43c2829f00a10056410804d013a003c41480db001a158c15181d9042e002c40e86510b360f9c00a86490c8a0c3440a82ed08fe224c14c8a690a32067c0d086350ab20f541a740db904200bc02640d78ade0f9c40f8555061608b4209404d8016207403b8189001e027432888290b36200c0e083770dc21f043dd87bd0e321c1c3bf86f101ae0a8c2b18269036621e433e819d001a1c14130840b0bae01b402682490df61b1a06bc8030fd608040d582db055a26b203bc00f013a20a4005881d00ee113c06b80a583b2003440a80a5030e200a052c217014a0a4a06bc0770016207404c807f00e6003a061c6450f7a1bc43dd877f0f6a21c43c3800f0ca220a42cd85d30a12157455e87270baa17dc2fa82af04b900861f387eb035615bc010409d8016207404e818910621a640f9823b0d0213ac475842d083a04f2058c7cb0522276c2aa409d813a01dc0a98830813b20a44018077001e002c40e809d042e0764149844f014b0b44263409d80162074007807301331fac3e88097830605d203bc829001e002c40e8077012e166c017821703b20a8c00a87d1065e20444ef88f70c9a1e1414c8351041611841f388070ab20dfc40a85cf0cba06744fb86410f39025e2b1802f8fd622940174077801e01cc3e8809700ee1fac005881d0306200c24984c6812f01dc04ac56f008d01de414880303821984007859b01ae174c55c8133084e108c3bd829b0f0e21c44a382af07ca017e39c873f0e3e1acc32c84d70e4d011e1f387d10043002c40e80fb007e104a007c82f001e125434d80211042011c27f828904a60af42568408808f011c007849500422084139837b00ee017c3f5869b0ca220a42d883e9092e127c255877b11ba1e1c0bf8857122610cc27e844314ba1374061839d0a3615e42f1871f0c1e1ce42c183e50eb6191c4084021801e10cc24a869b008e194441485a300420dec2548675016218943da86430b62244c43887eb04020a9410784d308ba173c23288148043003c24a802104ca0662010c00f092a00843e8405f801e0c6c107807b002e0fec2bf839d14b9011e0078831063620ba008c3650021011632e854480230b8c1c4838701b60d0a007c82f00221f44005881d00ee20a404b8651001e0dec25380450b62011c41080991022017c40a880711e6082c128405f90520dec46887c10e0e168c0dd82a10f761dfc37687b510e21c74253816f00be0db404a84a1013a1a9c14b86ce813300443e8832f0089011e25388290ca20dec2d888d10f7e1dd43dd877f02de) (ReplayFast.packedGroup 6 0x1d1407888f906fe2c6c0208815015e1ed443889e3007e00a2020c18f0fd61d141608041072a02ec0c64075801a0244401800b103a0f4c2634073902a1944336800b103a0624006882905fa015c4178b1b0ac619bc15b87bb0f3a1dfc039879100df03844ef405b892e2054336800b103a06240068057105e2c6c037877b0f36016c039c8290ac6174c55e85f7052a08641dc837f0c2901be006800b103a015c4178497102a016c438878705d620a44f18ab706fe07bc36a405b85d60624028898b01ea0e1202cc18905da097c02c81eb03c6100411280e106150166025813b00b6016408c811b0802009c0044069801620741c982f309520034414869d11f2201c0f78ab500a1019e00687eb00ce1874401406786521f42030c8310d3217cc1f986e4807b002c40e800d105216342cb88f90079017e4148ab7043615f202ac05f001a0b1c1dc837f0bc225a40358a0106d219444148055021e136417481bf12b1017e1b484ab093e0156500800d00d60b1c1dc837f0bc221b43a5810b0e02091c19d40518eb2064409b404d87260ed402a403d83a60b043c080750785005624a803d07a600f400a800d0d3e03143f98317061500f6006804d008a00f4401404d802a003401e88030a4e0ae2022c8f7097e094201ec9c90029009e334815a800316fc0868000802b1fac01e804d092a00fc0068829031e025c00a89ad100601140598379004e1a1c0f780a2809b1f44012804c808b011441840478d320c3a022c69909761b92020c28f0d7619ac334805b080100f63f58495105e1a6c00682c500f60a9426e8756806f05544c6837f141d003e3f5800b103a003416080130ca219b400788291042080401287d1006e17bc2cb803d09ce0c1c32487b507ce21c411888030e86024c1e182df058616ac1c84037905e002c40e800d0aee010440181d30ce200dc43583028083003c0ab401390620034005881d001e1f4410080210652200c00983fd07fe198c2d9821f0d050086012802f045d003e3f5802100162084007881d001a0b042b787ab0b09003e100800f007b20a42848651001a165c2ae806f060d003e01f800d0122200c10082db094620741608829105e208c06385771026067c4cf87ab0b3e00243e085cb0e32003c0c140298306041c05d802783fe1a1a010c7eb1042008407980948043002c40e8029094a00340488803015a0b0401080271052080401e81af038a06dc15981ef156e1e243c6878b0ec21dd43e48951013605cc17a89d4804f208407987eb012a002c0068091100600a405684a5001620740148027001a008401e8731001a0b040488803105206bc15981ef050e2adc137826d0f1e1e1c2c680430dda1e6c48182ff09da04c201ec03f00162074014800d0042174c013809110061984015858d040220c401988150cce00f40338039020601a445c80e304960d34341848d024100f620782c104d6035420d83b50b9500ce2df87c3068500ae41485090ba62ae4155877b0efe1e1c438879f128e09dc157890307ca108c213805e80532074398800d0582060c00d8745007e041c0828159106202ec0e386870326057c0d488eb04720e92013c00d004220a42ad855d0fd60b043d58234804320bc3f58831004a0bdc2bb8697004600fc0b183ba802b063c46d400f815a0c02006c0151052003c2cd80270ca20dec37087c10f761ef4383877f0de20084227802903760a8c2b1800d0366067457f826110f214b420585d70092169a014c021089e009c00a837b005600a4328800f10521b843dd877f0b36174c284855d14560f74514852503860aa41e6402b840200840138651001e20a400a837b0dc2030c014c07f004e1fac10080250ca2003c414801506f61b843e0871900162074401822f05b60202010c0270ca2003c414801506f61b843de86f10f761dfc3e087070f6a166c410802103760a8c2b1800d12960a8413481b3033a098420584510bae092437e86ff0d561d2403083f90222050c2144021802a009c41084a90ca2003c414837b0dc21f0437687b510e2002c40e87eb0402009432280210056200c020856f00661f4405080b707ce06040148815008a0dfc01e898709c20d4c13f88690d720d3201ec00b103a0dfc4588649007a058442b84f7025e080c57e846b021208cc31a8312808b19444b4868b09a6173c13f4029814212a4328800f10520dec37087c10dda1ed438e87bb0712034c042809f03860f2c01486b4806715bc0c7803f0066172c0048add046d01063228651001e20a437087b510e2142451583dd13aa05340da81c305520bd2015c2db03a9008610087eb1042009c328800f105200541bd86e10f7e1dd43dd87630f821b042cd80c30ade03e4010807d0fa1009e005881d106200ac10b8045008205b402380271022277c3c28351096a029a013c047001620744188045008205b401388150cce0542013c30d008e002c40e8831008205b40b88027008f003c01581d910510106005881d106201140158217002a003c2f780410d32047c02388150cce0bb42758909025614ec1988063125204843c28308808f20c4005881d0082003c2f780450056005410b804710220ce44e78699031e0a0c165404785d60f4c041404180162074022800f00560a8c41481bb042e00542cd82ab008220541768047102223dc041835d127d)) (q (ReplayFast.packedGroup 6 0x5a4000401d803a000204cc2090001025e1338000812b290c000408f8c960002046c38b0001021e2d78000810b206400040838b860002040c1e1000101fe145800080fb0f7c000407b8eba000203cc0d1000101de406800080eb11a40004073918e0002038c87b000101be446800080d71664000406984aa0002033c41700010196288800080c71de400040618ace000202fc7af000101764eb800080b70ec400040598b8a000202bc3eb000101563f3800080a71d940004003800617aa028c8a30001013e1b98000809b1d9c000404b92860002023c537000101160f280008087074400040418ae2000201ec3db000100e600183ce805b14e4000402b8a260002014c5b50001009e0ed800080430f5c000401b8aea000200ac25111ed00360008803001a163c3e8401380021fcc1ec400f835a0002006c0f30017113c120800783f60002001c51f0003004c410800f0002000c418800700161f42003c00d092a004c164872f102a197400340038002003c00680451006009419a87d1002a000c23887c10e3220a40de84a70ca20de41d783c51052003424a8045100600940de800308860ea42318815012616fa007c00103be002e000800d008a200c19a80248003004c4108811001e200c193800b0fa2125400d800d0002004c16485d3001e200c3f582c105b620a4284841f000600fc01088150cba0d841c483430c2a1f3c3e381ef0e461df437782b30d0e0e1c21d81af016608f455c80390db216340be4021801e006c20f800d092a199c0a581ed00260b24160800300421dec01486f5096619ec127802702fa019408e40298886003424a803f058220a430685e908be23942c68736804320a42ae85d3002a125400682c10f0e21c44a38ab7055e0f940f78733056627f40d7802a8017003c0144001801e200c00188311052005423887c10e320ca43e887b510e21c743df82db094e107c328801b0a120de43d387eb0016004c0068021102a0e2413d83870686275419f865b0bb2043436886d300021b143868abb0d5a02a4094812d005a0ac42128070804300fc24a800d058200542f384e70aee208c3d5816311ca0a1c004834d011e225200dc811001e200c19383290fa2181c3f5400f801a0ae4293807e800f20a4221864d01d22a5c23783e309a6251c437872680071254010800f004a20440018007003601fc014c3291005006e0018007001f00340078803019607a2007c3350005001e009801510120cbc007400380521f4400d800d002a05e40c187310dae008405f84e711ee0bdc1dc839913160e6c029804b02720e9c0928003000e0392014c7d10042075c12640218026208200dc01b002a0264007401b801a0ae434f4019831622ba009c02100360054079800d089e002c40e80191062004c10b80291006277c47b80e1039a0234043832102aa0a34108839b0faa1394243804d0dc900a600a801b089e006419a80128043005422780190026149c00dc00d0572200c00d80ad002a113c00c801311961f44418800b103a20a4014872f053a205406f865d0b7e20bc38880e908fa1f5c0104029801a0ae44018015089e0064263801280371f44227800b103a003415c8803002a0064009801b098d008624987d08037060c1118257050a261200cc495003200542518651105200343e88477007a0284014801b0bde008433985430f821eec3b986ed0ec605ac089845b00da10ac3aa86cb0796013a010c00d004200f41bc8369100620541c9815500dd006e00c87d1002a00f405084a310520084326802908ee006c328866d105e139c58d83350ac60b0c17288030c3210f43b987c7028205cc09f8a7913d100f6006803d02f2008201ec00d002a00643e884770036085c25186510cda20a427382f70042010429788f701260a6401481cd008601ac02982750b1a0b943c487730f8e00f2021c64d05d6262c57a8207145d010600d88290abe010407688028083006c00c89c8807b17bc00a88290192142432181410a8217642ee84ee8053005432888290b420f1c50e40218036079c00cc01b0016006440e401b889e003c00a4019802a19b40068091100600641bc80c706c6060c27386eb1029006600680911006232c00a84a30ca219cc3e08719064e20441d480e9102a25b404980ad0306040200ac019002a208200cc00b103a0034030801b001620740068651005208043f58025058208bc01e874303a6024c0108067095220541b486750f6a1f0438e86ed070e08f4060826f0086107400c813100ba0584032806304550086014801b004100a6328866d00361f44414800b103a003410b832f0a5e204402b82eb039e20bc58d8563005212a405080690cde20543da87c10f760da4326871d0f0e21c437687630efe017c05581b3032a01444c583b500d60154364861901ee2532014c01b0fa20cbc40882170a5e002c40e800d00b2016c039401b80162074006818f0122200c00d88310d320d1402380308037003404888030016207403a82010fd6006c0568029102a0104078882e80830e241bc82db0cc220a42cb8a850ad21ed43e0871d10e21c641c3827b0bc20002014c00d0122200c00d8379015a002c40e80750fd60b0410082db0ca2063c41486eb0e8a23e41bf86e10f6a1f04438871913aa0c040d780fc8037003403a87eb0cda002c40e818f0036) (q (ReplayFast.packedGroup 5 0x2e4088011004d0026000869700d5001e000800b004201d42218053000e193425984c50012100431f8055003e095a005c7b10002021c37a8052800320c400980010016024400b800c800300040098803031e0f4c26380228027001400587d1001a005c040801313be00aa00bc00306f60b5c3f58201011e051440a40138102277c008c01b00950036000882f11f2010421986251226184c00b84df01090006418800100fa000c0058001001a2084253880306f202b400887eb064e204400e83a90c9a03a40c58815115e18ec12b803d006a040c00f802d008e16342ad804106de20bc1108a6c8023002c000800d1042200c0568379042e006c07d8201035e0b6c18088390c410036007846708861fac4018917098e007432680e904ae0062000c8310016001400680010fa20bac03d830d0402208400180a108ee0dec25382d714de150c3e087bb0ee61bb43b181770226116c202804900da004a000c0210886014c00380cd017200043ad848b043a094420c806900b90036017800d000a002c00d808f0fa22044410881506d2028423b8a0d1426150c3da87c1078a1dcc3e3871d0dda01340b5811308060124008400d800a110c00380cd01720004006802f8fa200ae4088027865e1faa006c02700e5002e005800d0016060c401801d098e060c011c7eb007e006c2e5807701f5007632680e9130a00ec08b88a8802b006c0e4400b800a1f440118811065e00ba002c005050100260158400800b085c0d54003800a00740468495003a001403080030bde00543c8805a8007007403c800500c2000c0128217013220ba001c831003a0014175807b00460dec03c800b104229bc3da87bb000621c43b1816507ce082c3e8800913ce186401b402393be23dc05a8056803b008c24a8005003a124a011c803000a2724012401d81d21f5a009c42b0aae00e2006c0bd0025001600e80050bde01c2002c495003a0034002882e803b013c04a87b0800b018402f80050131003624a800d003a013c0118070803b003424a8023002a018c117400d80de019c418807910d6003400e87d0801b0184328800b1042019402f800d00862ab42c6804701261652037c7b100cf002c41088310946019410b856f012a023c0138067005e011c40a806f0b1a0f1432b83690fa219d423b80a10f761d8c5814095813608ba038c0150019013e2b7804b809622943a182f1009e0022037c06f00e207fc03c800880cf009c03340638136003200ac06500c202c2006c64900ca01841f3853100c5002e00a87e100160c3400689c904010056005800d098e003c3f5400d801a200c00a80610129000628a80008137) (ReplayFast.packedGroup 3 0x92a001403e800300020094004882f0ac2200c00280071042002c0dc8003003a0ea4074864d0306209c0c58815115e02b4456863d0b7e07bc37981dd0e21002e000800d0009000640180311006000c002803f0036085c00585d31022003c410800100ea03ec01181af00ee060c413817b01c602b415d8015020600cc0b182870112022c1ab400b800a002c018400f800a003c067400d800201fc041801d01d2193433c863b012e095a005c82f0006010400080290d2e00fc16782711045001600287d1001601644ef8051008a015c00188050701))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h108 h122 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4030,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z948,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2888⟩,⟨Z387,(R u71 Z1161 71),(R u37 Z2285 37),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R Z595 u92 92) u108 108),(R Z1313 u58 58),Z2485,Z3525⟩,⟨Z795,(R u63 Z1557 63),(R u101 Z2732 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4137 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z981 28),Z2011,(R u57 Z2925 57)⟩,⟨Z453,Z1194,Z2340,(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z647 u69 69),(R Z1392 u92 92),Z2544,Z3593⟩,⟨(R u65 Z843 65),(R Z1603 u127 127),Z2770,Z3829⟩⟩,⟨⟨(R Z188 u67 67),Z1028,(R (R Z2086 u33 33) u43 43),Z2999⟩,⟨Z480,Z1219,Z2370,Z3339⟩,⟨(R u7 Z713 7),Z1471,Z2615,Z3661⟩,⟨Z882,(R Z1657 u92 92),Z2796,Z3879⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1098,(R (R Z2166 u108 108) u122 122),(R u57 Z3124 57)⟩,⟨Z522,(R u57 Z1245 57),(R u107 Z2415 107),Z3439⟩,⟨Z758,Z1506,Z2654,Z3708⟩,⟨Z908,(R Z1763 u97 97),Z2833,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4041,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z956,(R u37 Z1911 37),Z2906⟩,⟨(R u65 Z418 65),(R u71 Z1169 71),(R u101 Z2307 101),(R (R u63 Z3232 63) u64 64)⟩,⟨Z599,(R (R Z1339 u94 94) u122 122),(R u57 Z2490 57),Z3543⟩,⟨Z800,(R u63 Z1566 63),(R u101 Z2742 101),Z3786⟩⟩,⟨⟨⟨Z152,(R (R Z4155 u60 60) u124 124),Z152,Z152⟩,Z993,(R (R Z2033 u36 36) u39 39),(R (R u57 Z2929 57) u58 58)⟩,⟨Z457,Z1198,Z2348,Z3321⟩,⟨Z653,(R u28 Z1397 28),(R Z2565 u58 58),Z3614⟩,⟨(R u65 Z851 65),(R u28 Z1607 28),Z2780,Z3835⟩⟩,⟨⟨Z264,(R Z1049 u5 5),(R u121 (R u107 Z2102 107) 121),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z484,Z1223,Z2374,Z3375⟩,⟨(R u7 Z725 7),Z1490,Z2633,Z3668⟩,⟨Z892,Z1731,Z2802,Z3883⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1115,(R u107 Z2211 107),(R u121 Z3149 121)⟩,⟨(R u107 Z529 107),(R u57 Z1254 57),Z2437,Z3452⟩,⟨Z768,Z1510,Z2677,Z3732⟩,⟨Z913,(R u100 Z1848 100),(R (R Z2856 u103 103) u127 127),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4047 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z966 u67 67),(R u101 Z1934 101),Z2910⟩,⟨Z436,(R u71 Z1175 71),(R u101 Z2316 101),(R (R u63 Z3236 63) u64 64)⟩,⟨Z612,Z1367,(R u121 Z2516 121),Z3563⟩,⟨Z804,(R u63 Z1572 63),Z2758,Z3801⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4165 u60 60) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1017 u92 92),Z2051,(R u121 Z2938 121)⟩,⟨Z469,Z1204,Z2359,Z3327⟩,⟨Z678,(R u28 Z1405 28),Z2577,Z3619⟩,⟨Z865,(R Z1630 u64 64),Z2786,Z3866⟩⟩,⟨⟨Z285,Z1060,Z2119,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z489,Z1227,Z2380,Z3385⟩,⟨(R u71 Z740 71),(R Z1496 u94 94),Z2642,Z3691⟩,⟨Z899,(R u100 Z1749 100),(R u63 Z2808 63),(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨Z360,(R Z1126 u94 94),(R (R u107 Z2220 107) u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z540 u67 67),(R u121 Z1271 121),(R Z2458 u64 64),Z3483⟩,⟨Z772,Z1515,(R u100 Z2685 100),Z3758⟩,⟨Z921,(R u100 Z1867 100),Z2869,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨Z444,Z1184,Z2330,Z3306⟩,⟨Z631,(R Z1388 u92 92),(R u121 Z2529 121),Z3570⟩,⟨(R u1 Z814 1),Z1584,Z2765,Z3825⟩⟩,⟨⟨Z184,(R Z1021 u92 92),(R Z2061 u103 103),(R u121 Z2942 121)⟩,⟨Z476,Z1212,Z2366,Z3335⟩,⟨(R Z699 u94 94),Z1447,(R Z2592 u122 122),Z3644⟩,⟨Z875,(R (R Z1653 u92 92) u94 94),Z2792,Z3875⟩⟩,⟨⟨Z290,(R Z1075 u69 69),(R Z2142 u58 58),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z493,Z1235,(R u63 Z2398 63),Z3401⟩,⟨(R u71 Z748 71),Z1502,Z2646,Z3701⟩,⟨Z904,(R u100 Z1753 100),(R u63 Z2817 63),Z3964⟩⟩,⟨⟨(R u71 Z366 71),(R u7 Z1139 7),(R (R (R Z2248 u36 36) u43 43) u60 60),Z3186⟩,⟨Z568,(R u121 Z1279 121),Z2476,Z3510⟩,⟨Z787,Z1519,Z2700,Z3764⟩,⟨Z935,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2884 u64 64),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4031 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R u37 Z1906 37),Z2889⟩,⟨(R u1 Z398 1),(R u71 Z1163 71),(R u37 Z2294 37),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z596 u92 92) u108 108),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2486 u108 108),Z3530⟩,⟨Z796,(R u63 Z1560 63),(R u101 Z2734 101),Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4150 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z985 28),Z2025,(R u57 Z2926 57)⟩,⟨Z454,Z1195,Z2341,(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z649 u69 69),Z1393,Z2553,Z3596⟩,⟨(R u65 Z845 65),(R Z1604 u127 127),Z2771,Z3830⟩⟩,⟨⟨Z247,Z1030,(R u121 (R u107 Z2093 107) 121),(R u63 (R u57 Z3010 57) 63)⟩,⟨Z481,Z1220,Z2371,Z3351⟩,⟨(R u7 Z714 7),Z1472,Z2616,Z3663⟩,⟨Z883,(R (R Z1658 u92 92) u94 94),Z2797,Z3880⟩⟩,⟨⟨(R u71 Z320 71),Z1102,(R (R Z2167 u108 108) u122 122),(R u121 Z3136 121)⟩,⟨(R u107 Z523 107),(R u57 Z1248 57),(R u107 Z2421 107),Z3443⟩,⟨Z759,Z1507,Z2660,Z3710⟩,⟨Z909,Z1765,Z2836,Z3984⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,Z958,(R u37 Z1912 37),Z2907⟩,⟨(R u65 Z421 65),(R u71 Z1171 71),(R u101 Z2310 101),(R (R u63 Z3233 63) u64 64)⟩,⟨Z602,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2493 57),Z3545⟩,⟨Z801,(R u63 Z1568 63),Z2748,Z3787⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4158,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z997,(R (R Z2034 u36 36) u39 39),(R u121 Z2935 121)⟩,⟨Z458,Z1200,Z2349,Z3322⟩,⟨Z654,(R u28 Z1399 28),(R Z2566 u58 58),Z3615⟩,⟨(R u65 Z853 65),(R u28 Z1611 28),Z2781,Z3837⟩⟩,⟨⟨Z267,Z1051,(R u121 (R u107 Z2106 107) 121),(R u121 Z3040 121)⟩,⟨Z485,Z1224,Z2375,Z3380⟩,⟨(R u71 Z733 71),Z1493,Z2638,Z3670⟩,⟨Z894,Z1732,Z2803,Z3884⟩⟩,⟨⟨Z334,Z1121,(R (R u107 Z2217 107) u108 108),(R u121 Z3150 121)⟩,⟨Z531,(R u121 Z1265 121),Z2440,Z3454⟩,⟨Z769,Z1512,(R u100 Z2679 100),Z3733⟩,⟨Z914,(R u100 Z1854 100),(R (R Z2857 u103 103) u127 127),(R (R Z3996 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z968 u67 67),(R u101 Z1936 101),Z2911⟩,⟨Z440,Z1177,(R u101 Z2317 101),(R u63 Z3237 63)⟩,⟨(R Z621 u5 5),Z1381,(R u121 Z2519 121),Z3566⟩,⟨Z806,Z1580,Z2760,Z3809⟩⟩,⟨⟨Z181,(R Z1018 u92 92),(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨Z470,Z1205,Z2361,Z3328⟩,⟨Z679,(R u28 Z1406 28),(R Z2588 u122 122),Z3620⟩,⟨Z868,Z1641,Z2788,Z3868⟩⟩,⟨⟨Z287,Z1064,Z2126,(R u57 Z3110 57)⟩,⟨Z490,Z1228,Z2382,Z3388⟩,⟨(R u71 Z742 71),(R Z1497 u94 94),Z2643,Z3694⟩,⟨Z901,(R u100 Z1750 100),(R u63 Z2811 63),Z3960⟩⟩,⟨⟨(R u71 Z361 71),(R Z1127 u94 94),(R (R u107 Z2221 107) u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨Z546,(R u121 Z1274 121),(R Z2459 u64 64),Z3500⟩,⟨Z773,Z1516,Z2686,Z3759⟩,⟨Z924,(R (R u100 Z1868 100) u108 108),Z2875,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z975 28),(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨Z447,Z1186,Z2332,Z3310⟩,⟨Z635,(R Z1389 u92 92),(R u121 Z2532 121),Z3572⟩,⟨(R u1 Z823 1),Z1585,Z2766,Z3826⟩⟩,⟨⟨(R u100 Z185 100),(R Z1022 u92 92),Z2064,(R u121 Z2943 121)⟩,⟨Z477,Z1213,Z2367,Z3336⟩,⟨(R Z701 u94 94),Z1468,(R Z2593 u122 122),Z3645⟩,⟨Z877,(R (R Z1654 u92 92) u94 94),Z2793,Z3876⟩⟩,⟨⟨Z293,Z1076,(R Z2143 u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z496,(R u57 Z1239 57),(R (R Z2404 u39 39) u43 43),Z3424⟩,⟨(R u71 Z749 71),Z1503,Z2647,Z3703⟩,⟨Z905,(R u100 Z1754 100),(R u63 Z2821 63),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R u7 Z1145 7),Z2276,Z3198⟩,⟨Z573,(R u121 Z1280 121),Z2477,Z3517⟩,⟨Z790,Z1520,(R u37 Z2716 37),Z3775⟩,⟨(R Z938 u3 3),(R u101 Z1891 101),(R Z2885 u64 64),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R u37 Z1907 37),Z2893⟩,⟨Z410,(R u71 Z1165 71),Z2299,(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R Z597 u92 92) u108 108),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2487 u108 108),Z3531⟩,⟨Z797,(R u63 Z1562 63),(R u101 Z2736 101),Z3783⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,(R u28 Z988 28),Z2026,(R u57 Z2927 57)⟩,⟨Z455,Z1196,Z2342,Z3318⟩,⟨(R Z651 u69 69),(R u28 Z1395 28),(R Z2562 u58 58),Z3604⟩,⟨(R u65 Z847 65),(R Z1605 u127 127),Z2772,Z3831⟩⟩,⟨⟨Z259,Z1032,(R u121 Z2096 121),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z482,Z1221,Z2372,Z3352⟩,⟨(R u7 Z719 7),Z1487,Z2618,Z3665⟩,⟨Z884,Z1712,Z2798,Z3881⟩⟩,⟨⟨(R u71 Z321 71),Z1103,(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨Z525,(R u57 Z1251 57),(R (R Z2432 u103 103) u127 127),Z3445⟩,⟨Z761,Z1508,Z2674,Z3713⟩,⟨Z910,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z2839,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,Z961,(R u101 Z1932 101),Z2908⟩,⟨(R u65 Z422 65),(R u71 Z1172 71),(R u101 Z2311 101),(R (R u63 Z3234 63) u64 64)⟩,⟨Z605,Z1341,(R u57 Z2497 57),Z3546⟩,⟨Z802,(R u63 Z1569 63),Z2753,Z3791⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R (R Z4159 u60 60) u124 124),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,Z999,(R u100 Z2048 100),(R u121 Z2936 121)⟩,⟨Z459,Z1202,Z2356,Z3324⟩,⟨Z657,(R u28 Z1400 28),(R Z2567 u58 58),Z3616⟩,⟨Z859,(R u28 Z1612 28),Z2783,Z3854⟩⟩,⟨⟨(R Z269 u5 5),Z1054,(R u121 Z2109 121),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z486,Z1225,Z2377,Z3382⟩,⟨(R u71 Z736 71),(R Z1494 u94 94),Z2639,Z3689⟩,⟨Z895,(R (R Z1734 u33 33) u36 36),Z2804,Z3885⟩⟩,⟨⟨(R u7 Z338 7),(R Z1123 u94 94),(R (R u107 Z2218 107) u108 108),Z3158⟩,⟨(R u107 Z535 107),(R u121 Z1268 121),Z2453,Z3458⟩,⟨Z770,Z1513,Z2680,Z3754⟩,⟨Z915,(R (R u100 Z1865 100) u108 108),(R (R Z2858 u103 103) u127 127),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4062 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z969 u67 67),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨Z441,Z1182,Z2325,Z3304⟩,⟨Z626,Z1384,(R u121 Z2523 121),Z3568⟩,⟨Z808,Z1581,Z2762,Z3820⟩⟩,⟨⟨(R u100 Z182 100),Z1019,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨Z472,Z1209,Z2362,Z3332⟩,⟨Z682,(R u28 Z1408 28),(R Z2589 u122 122),Z3635⟩,⟨Z871,Z1642,Z2790,Z3873⟩⟩,⟨⟨Z288,(R Z1072 u69 69),(R Z2138 u58 58),(R u57 Z3111 57)⟩,⟨Z491,Z1231,(R u63 Z2385 63),Z3390⟩,⟨(R u71 Z745 71),(R Z1498 u94 94),Z2644,Z3696⟩,⟨Z902,(R u100 Z1751 100),Z2813,Z3961⟩⟩,⟨⟨(R u71 Z362 71),(R Z1128 u94 94),(R u107 Z2222 107),(R Z3183 u58 58)⟩,⟨Z564,(R u121 Z1276 121),(R Z2461 u64 64),Z3501⟩,⟨Z774,Z1517,(R u100 Z2689 100),Z3762⟩,⟨Z926,(R (R u100 Z1869 100) u108 108),(R Z2880 u64 64),(R (R Z4014 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z4076 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z977,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨Z451,Z1191,Z2336,(R (R Z3311 u124 124) u127 127)⟩,⟨Z637,(R Z1390 u92 92),(R Z2537 u97 97),Z3589⟩,⟨Z833,Z1590,Z2768,Z3827⟩⟩,⟨⟨(R u100 Z186 100),Z1023,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨Z478,Z1215,Z2368,Z3337⟩,⟨(R Z702 u94 94),Z1469,Z2594,Z3647⟩,⟨Z879,(R (R Z1655 u92 92) u94 94),Z2794,Z3877⟩⟩,⟨⟨(R Z295 u69 69),Z1077,Z2161,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z515 u3 3) u43 43),(R u57 Z1242 57),(R u107 Z2409 107),Z3427⟩,⟨(R u71 Z751 71),Z1504,Z2648,Z3706⟩,⟨Z906,Z1755,(R u63 Z2824 63),Z3980⟩⟩,⟨⟨(R u71 Z369 71),Z1151,(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨(R Z593 u92 92),Z1288,(R Z2482 u108 108),Z3521⟩,⟨Z791,Z1521,Z2722,Z3776⟩,⟨Z945,(R u101 Z1892 101),Z2886,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z954,(R u37 Z1908 37),Z2896⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),(R u101 Z2304 101),(R u63 Z3231 63)⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z1338 u92 92) u122 122),Z2488,Z3534⟩,⟨Z798,(R u63 Z1563 63),(R u101 Z2740 101),Z3784⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,(R u28 Z990 28),Z2031,(R u57 Z2928 57)⟩,⟨Z456,Z1197,Z2345,Z3319⟩,⟨Z652,(R u28 Z1396 28),(R Z2563 u58 58),Z3613⟩,⟨(R u65 Z849 65),Z1606,Z2773,Z3833⟩⟩,⟨⟨Z261,(R Z1046 u5 5),(R u121 Z2100 121),(R u57 Z3014 57)⟩,⟨Z483,Z1222,Z2373,Z3372⟩,⟨(R u7 Z720 7),Z1489,Z2620,Z3666⟩,⟨Z891,Z1729,Z2799,Z3882⟩⟩,⟨⟨(R u71 Z330 71),Z1109,(R (R Z2169 u108 108) u122 122),(R u121 Z3138 121)⟩,⟨(R u107 Z526 107),(R u57 Z1253 57),Z2435,Z3451⟩,⟨Z765,Z1509,(R u100 Z2676 100),Z3727⟩,⟨Z911,(R u107 (R u100 Z1799 100) 107),(R (R Z2853 u103 103) u127 127),Z3994⟩⟩⟩,⟨⟨⟨⟨Z61,Z4046,Z61,Z61⟩,(R Z964 u67 67),(R u101 Z1933 101),Z2909⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),(R u101 Z2313 101),(R (R u63 Z3235 63) u64 64)⟩,⟨Z609,(R u28 Z1346 28),(R u57 Z2503 57),Z3550⟩,⟨Z803,(R u63 Z1571 63),Z2754,Z3792⟩⟩,⟨⟨⟨Z179,(R (R Z4162 u60 60) u124 124),Z179,Z179⟩,Z1000,(R u100 Z2049 100),(R u121 Z2937 121)⟩,⟨Z467,Z1203,Z2358,Z3325⟩,⟨Z675,(R u28 Z1402 28),Z2574,Z3618⟩,⟨Z864,(R u28 Z1617 28),Z2784,Z3861⟩⟩,⟨⟨(R Z270 u5 5),Z1058,Z2117,Z3105⟩,⟨Z488,Z1226,Z2379,Z3384⟩,⟨(R u71 Z739 71),(R Z1495 u94 94),Z2641,Z3690⟩,⟨Z897,(R (R Z1735 u33 33) u36 36),Z2806,Z3886⟩⟩,⟨⟨(R u7 Z344 7),(R Z1124 u94 94),(R (R u107 Z2219 107) u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u107 Z538 107),(R u121 Z1270 121),(R Z2456 u64 64),Z3477⟩,⟨Z771,Z1514,(R u100 Z2683 100),Z3756⟩,⟨Z917,(R (R u100 Z1866 100) u108 108),Z2859,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1938 101),(R u57 Z2920 57)⟩,⟨Z443,Z1183,Z2329,Z3305⟩,⟨Z628,Z1385,(R u121 Z2525 121),Z3569⟩,⟨Z811,Z1582,Z2764,Z3823⟩⟩,⟨⟨(R u100 Z183 100),(R Z1020 u92 92),(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨Z473,Z1210,Z2365,Z3333⟩,⟨Z685,(R u28 Z1411 28),(R Z2591 u122 122),Z3641⟩,⟨Z873,Z1652,Z2791,Z3874⟩⟩,⟨⟨Z289,(R Z1074 u69 69),(R Z2140 u58 58),(R u57 Z3112 57)⟩,⟨Z492,Z1233,(R u63 Z2392 63),Z3397⟩,⟨(R u71 Z746 71),Z1499,Z2645,Z3699⟩,⟨Z903,(R u100 Z1752 100),(R u63 Z2815 63),Z3963⟩⟩,⟨⟨(R u71 Z365 71),(R u7 Z1135 7),Z2236,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u28 Z565 28),(R u121 Z1277 121),Z2471,Z3508⟩,⟨Z777,Z1518,(R u100 Z2692 100),Z3763⟩,⟨Z928,(R (R u100 Z1870 100) u108 108),(R Z2881 u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z979 28),Z1957,(R u57 Z2924 57)⟩,⟨Z452,Z1193,Z2339,(R (R Z3312 u124 124) u127 127)⟩,⟨Z644,(R Z1391 u92 92),Z2541,Z3591⟩,⟨(R u65 Z840 65),Z1591,Z2769,Z3828⟩⟩,⟨⟨(R u100 Z187 100),Z1025,(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z479,Z1217,Z2369,Z3338⟩,⟨(R Z704 u94 94),Z1470,Z2600,Z3651⟩,⟨Z880,(R Z1656 u94 94),Z2795,Z3878⟩⟩,⟨⟨(R Z296 u69 69),Z1079,(R (R Z2164 u108 108) u122 122),(R u57 Z3123 57)⟩,⟨Z520,(R u57 Z1244 57),Z2412,Z3437⟩,⟨Z754,Z1505,Z2651,Z3707⟩,⟨Z907,Z1758,(R Z2829 u39 39),Z3981⟩⟩,⟨⟨Z386,(R u71 Z1158 71),(R u37 Z2281 37),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z594 u108 108),(R u28 Z1299 28),(R Z2483 u108 108),Z3524⟩,⟨Z794,Z1553,(R u101 Z2729 101),Z3778⟩,⟨Z947,(R u101 Z1901 101),Z2887,Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
